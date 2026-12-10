module

public import CollisionNoncollision.OpenPenaltyRepresentation

/-! Exact finite-penalty mass representation and the open equilibrium identity. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

def openSoftHitLaplace (O : Set Configuration) (n : ℕ) (ω : Path) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * openSoftHit O n t ω

theorem measurable_openSoftHitLaplace {O : Set Configuration} (hO : MeasurableSet O) (n : ℕ) :
    Measurable (openSoftHitLaplace O n) :=
  ((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal.mul
    (measurable_openSoftHit_joint hO n)).lintegral_prod_left'

theorem openSoftHit_add_openSurvival (O : Set Configuration) (n : ℕ) (t : ℝ) (ω : Path) :
    openSoftHit O n t ω + openSurvival O ((n : ℝ) + 1) t ω = 1 := by
  have hb : Real.exp (-((n : ℝ) + 1) * openOccupation O t ω) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (openOccupation_nonneg O t ω))
  have heq : -(((n : ℝ) + 1) * openOccupation O t ω) = -((n : ℝ) + 1) * openOccupation O t ω := by ring
  rw [openSoftHit, openSurvival, heq, ← ENNReal.ofReal_add (sub_nonneg.mpr hb) (Real.exp_pos _).le]
  simp

theorem openSoftHitLaplace_add_survival {O : Set Configuration} (hO : MeasurableSet O)
    (n : ℕ) (ω : Path) :
    openSoftHitLaplace O n ω + openSurvivalLaplace O ((n : ℝ) + 1) ω = 1 := by
  have hZ : openSurvivalLaplace O ((n : ℝ) + 1) ω =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * openSurvival O ((n : ℝ) + 1) t ω := by
    rw [openSurvivalLaplace, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
  have hSoft : Measurable (fun t : ℝ => openSoftHit O n t ω) :=
    (measurable_openSoftHit_joint hO n).of_uncurry_right
  have hM : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * openSoftHit O n t ω) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal.mul hSoft
  rw [openSoftHitLaplace, hZ, ← lintegral_add_left hM]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      apply lintegral_congr
      intro t
      rw [← mul_add, openSoftHit_add_openSurvival, mul_one]
    _ = 1 := by
      rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
      simpa using lintegral_exp_neg_mul_Ici (a := 1) zero_lt_one

theorem mixed_openSoftHit_eq_lintegral_path {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : MeasurableSet O) (n : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
      (∫⁻ ω, openSoftHit O n t ω ∂((μ : Measure Configuration).bind X.laws))) =
      ∫⁻ ω, openSoftHitLaplace O n ω ∂((μ : Measure Configuration).bind X.laws) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  let : IsProbabilityMeasure P := isProbabilityMeasure_bind X.laws.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  have hm := (Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal.mul
    (measurable_openSoftHit_joint hO n)
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (Real.exp (-t)) * openSoftHit O n t ω ∂P := by
      apply lintegral_congr
      intro t
      exact (lintegral_const_mul _ ((measurable_openSoftHit_joint hO n).comp
        (measurable_const.prodMk measurable_id))).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- Exact finite-penalty Feynman--Kac mass, in the original reference `L²`. -/
theorem openPenalty_mass_eq_mixed_openSoftHit {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} (hO : MeasurableSet O) (n : ℕ) :
    ENNReal.ofReal (∫ θ, (openPenalty μ hO (by positivity : 0 < (n : ℝ) + 1) : Configuration → ℝ) θ
      ∂(μ : Measure Configuration)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        (∫⁻ ω, openSoftHit O n t ω ∂((μ : Measure Configuration).bind X.laws)) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  let : IsProbabilityMeasure P := isProbabilityMeasure_bind X.laws.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  let a := (n : ℝ) + 1
  have ha : 0 < a := by positivity
  let W := openSurvivalResponse X O a
  let C : ℝ≥0∞ := ∫⁻ ω, openSurvivalLaplace O a ω ∂P
  have hCfinite : C ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : Path, (1 : ℝ≥0∞) ∂P := lintegral_mono (fun ω => openSurvivalLaplace_le_one O ha.le ω)
      _ = 1 := by simp
  have hCeq : C = ∫⁻ θ, ENNReal.ofReal (W θ) ∂(μ : Measure Configuration) := by
    dsimp only [C]
    rw [Measure.lintegral_bind X.laws.aemeasurable (measurable_openSurvivalLaplace hO a).aemeasurable]
    exact lintegral_congr fun θ => (ofReal_openSurvivalResponse X hO ha.le θ).symm
  have hRep := ae_openPenalty_eq_one_sub_openSurvivalResponse hcl X hO ha
  let u := openPenalty μ hO ha
  have huNonneg : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ (u : Configuration → ℝ) θ :=
    hRep.mono fun θ hθ => by rw [hθ]; exact sub_nonneg.mpr (openSurvivalResponse_mem_Icc X hO ha.le θ).2
  have huInt : Integrable (u : Configuration → ℝ) (μ : Measure Configuration) :=
    MemLp.integrable (by norm_num) (Lp.memLp u)
  have hAeq : ENNReal.ofReal (∫ θ, (u : Configuration → ℝ) θ ∂(μ : Measure Configuration)) =
      ∫⁻ θ, ENNReal.ofReal (1 - W θ) ∂(μ : Measure Configuration) := by
    rw [ofReal_integral_eq_lintegral_ofReal huInt huNonneg]
    exact lintegral_congr_ae (hRep.mono fun θ hθ => congrArg ENNReal.ofReal hθ)
  have hA : ENNReal.ofReal (∫ θ, (u : Configuration → ℝ) θ ∂(μ : Measure Configuration)) + C = 1 := by
    have hMA : Measurable (fun θ => ENNReal.ofReal (1 - W θ)) :=
      (measurable_const.sub (measurable_openSurvivalResponse X hO a)).ennreal_ofReal
    rw [hAeq, hCeq, ← lintegral_add_left hMA]
    calc
      _ = ∫⁻ _ : Configuration, (1 : ℝ≥0∞) ∂(μ : Measure Configuration) := by
        apply lintegral_congr
        intro θ
        have hW := openSurvivalResponse_mem_Icc X hO ha.le θ
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hW.2) hW.1]
        simp
      _ = 1 := by simp
  have hB : (∫⁻ ω, openSoftHitLaplace O n ω ∂P) + C = 1 := by
    dsimp only [C]
    rw [← lintegral_add_left (measurable_openSoftHitLaplace hO n)]
    simp only [a, openSoftHitLaplace_add_survival hO n, lintegral_const, measure_univ, mul_one]
  rw [mixed_openSoftHit_eq_lintegral_path X hO n]
  apply (ENNReal.add_right_inj hCfinite).mp
  calc
    C + ENNReal.ofReal (∫ θ, (u : Configuration → ℝ) θ ∂(μ : Measure Configuration)) = 1 := by rwa [add_comm]
    _ = C + ∫⁻ ω, openSoftHitLaplace O n ω ∂P := by rw [add_comm]; exact hB.symm

                                                                          
                                                               
theorem openEquilibriumIdentity_of_properAssociation {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) : OpenEquilibriumIdentity X := by
  intro O hO
  have hA := tendsto_openPenalty_mass hcl hO.measurableSet
  have hB := tendsto_mixed_openSoftHit X hO
  have heq : (fun n => ENNReal.ofReal (∫ θ, (openPenaltyGraphSeq μ hO.measurableSet n).1 θ
      ∂(μ : Measure Configuration))) =
      (fun n => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        (∫⁻ ω, openSoftHit O n t ω ∂((μ : Measure Configuration).bind X.laws))) := by
    funext n
    exact openPenalty_mass_eq_mixed_openSoftHit hcl X hO.measurableSet n
  rw [heq] at hA
  rw [← openCapacity_eq_capacity_of_isOpen μ hO]
  exact tendsto_nhds_unique hA hB

end
end CollisionNoncollision
