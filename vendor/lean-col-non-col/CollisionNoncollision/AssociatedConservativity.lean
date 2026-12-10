module

public import CollisionNoncollision.CoreEnergyHilbert
public import CollisionNoncollision.CapacityBasics
public import CollisionNoncollision.HittingMeasurable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Conservativity under the initial law from the exact variational
association. The all-times conclusion uses monotonicity of survival;
no joint time/configuration measurability premise is introduced. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- Constants have zero pairing with every element of the actual closed domain. -/
theorem energyBilinear_const_right {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) (c : ℝ) :
    energyBilinear μ f (fun _ => c) = 0 := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph he.1).mp he
  let k : EnergyCore μ := EnergyCore.ofCore ⟨fun _ => c, isCore_const μ c⟩
  have hk : (coreToL2 μ k, coreToEnergyHilbert μ k) ∈ closedEnergyHilbertGraph μ :=
    (coreEnergyHilbertGraph μ).le_topologicalClosure ⟨k, rfl⟩
  have hz : coreToEnergyHilbert μ k = 0 := by
    apply norm_eq_zero.mp
    have hh := norm_coreToEnergyHilbert_sq μ k
    change ‖coreToEnergyHilbert μ k‖ ^ 2 = (preEnergy μ (fun _ => c)).toReal at hh
    rw [preEnergy_const, ENNReal.toReal_zero] at hh
    exact (sq_eq_zero_iff).mp hh
  have hpair := energyBilinear_eq_energyHilbert_inner hcl he.1 (isCore_const μ c).2.1 hv hk
  rw [hz, inner_zero_right] at hpair
  exact hpair

private theorem measurable_survivalIntegrand (t : Time) :
    Measurable (fun ω : Path => onState (fun _ : Configuration => (1 : ℝ)) (ω.val t)) :=
  (measurable_fun_sum measurable_const measurable_const).comp (measurable_pathEval t)

private theorem survivalIntegrand_mem_Icc (t : Time) (ω : Path) :
    onState (fun _ : Configuration => (1 : ℝ)) (ω.val t) ∈ Icc (0 : ℝ) 1 := by
  cases ω.val t <;> simp [onState]

private theorem integrable_survivalIntegrand (P : PathKernel) [IsMarkovKernel P]
    (t : Time) (θ : Configuration) :
    Integrable (fun ω : Path => onState (fun _ : Configuration => (1 : ℝ)) (ω.val t)) (P θ) := by
  apply Integrable.of_bound (measurable_survivalIntegrand t).aestronglyMeasurable 1
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (survivalIntegrand_mem_Icc t ω).1]
    exact (survivalIntegrand_mem_Icc t ω).2

/-- Survival is between zero and one for every initial configuration. -/
theorem transition_one_mem_Icc (P : PathKernel) [IsMarkovKernel P]
    (t : Time) (θ : Configuration) :
    transition P t (fun _ => 1) θ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => (survivalIntegrand_mem_Icc t ω).1, ?_⟩
  have h := integral_mono (integrable_survivalIntegrand P t θ)
    (integrable_const (1 : ℝ)) (fun ω => (survivalIntegrand_mem_Icc t ω).2)
  simpa [transition] using h

/-- Absorption at the cemetery makes survival decreasing at each start. -/
theorem antitone_transition_one (P : PathKernel) [IsMarkovKernel P] (θ : Configuration) :
    Antitone (fun t => transition P t (fun _ => 1) θ) := by
  intro s t hst
  apply integral_mono (integrable_survivalIntegrand P t θ) (integrable_survivalIntegrand P s θ)
  intro ω
  by_cases hs : ω.val s = cemetery
  · have ht := ω.property.2.2 s t hst hs
    simp [hs, ht, onState, cemetery]
  · cases he : ω.val s with
    | inl x => simpa [onState, he] using (survivalIntegrand_mem_Icc t ω).2
    | inr u => cases u; exact (hs he).elim

private theorem integrable_exp_survival (P : PathKernel) [IsMarkovKernel P]
    (θ : Configuration) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * transition P t.toNNReal (fun _ => 1) θ) (Ici 0) := by
  have hm : Measurable (fun t : ℝ => transition P t.toNNReal (fun _ => 1) θ) :=
    ((antitone_transition_one P θ).comp_monotone Real.toNNReal_monotone).measurable
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)
  apply hi.mono' ((Real.continuous_exp.comp continuous_neg).measurable.mul hm).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change |Real.exp (-t) * transition P t.toNNReal (fun _ => 1) θ| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (transition_one_mem_Icc P _ θ).1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (transition_one_mem_Icc P _ θ).2

/-- The unit-rate Laplace transform of survival is at most one, pointwise. -/
theorem laplace_transition_one_le_one (P : PathKernel) [IsMarkovKernel P]
    (θ : Configuration) :
    (∫ t in Ici (0 : ℝ), Real.exp (-t) * transition P t.toNNReal (fun _ => 1) θ) ≤ 1 := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)
  have hb := integral_mono (integrable_exp_survival P θ) hi
    (fun t => mul_le_of_le_one_right (Real.exp_pos _).le (transition_one_mem_Icc P _ θ).2)
  simpa only [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero] using hb

/-- If the unit-rate survival Laplace transform is one, absorption forces
survival to be one at every time, including zero. -/
theorem transition_one_eq_one_of_laplace (P : PathKernel) [IsMarkovKernel P]
    (θ : Configuration)
    (hLap : (∫ t in Ici (0 : ℝ), Real.exp (-t) *
      transition P t.toNNReal (fun _ => 1) θ) = 1) :
    ∀ T : Time, transition P T (fun _ => 1) θ = 1 := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)
  have heq : (fun t : ℝ => Real.exp (-t) * transition P t.toNNReal (fun _ => 1) θ) =ᵐ[
      volume.restrict (Ici 0)] (fun t => Real.exp (-t)) := by
    apply (integral_eq_iff_of_ae_le (integrable_exp_survival P θ) hi
      (ae_of_all _ fun t => mul_le_of_le_one_right (Real.exp_pos _).le
        (transition_one_mem_Icc P _ θ).2)).mp
    simpa only [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero] using hLap
  have hs : ∀ᵐ t : ℝ ∂volume.restrict (Ici 0), transition P t.toNNReal (fun _ => 1) θ = 1 :=
    heq.mono fun t ht => mul_left_cancel₀ (Real.exp_ne_zero (-t)) (by simpa only [mul_one] using ht)
  have hs' := (ae_restrict_iff' measurableSet_Ici).mp hs
  intro T
  have hv : volume (Ioc (T : ℝ) (T + 1)) ≠ 0 := by simp
  have hsI : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (T : ℝ) (T + 1)),
      transition P t.toNNReal (fun _ => 1) θ = 1 := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact hs'.mono fun t ht hmem => ht (T.property.trans hmem.1.le)
  obtain ⟨t, ht, hsurv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv hsI
  have hT : T ≤ t.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (T.property.trans ht.1.le)]
    exact ht.1.le
  apply le_antisymm (transition_one_mem_Icc P T θ).2
  calc
    1 = transition P t.toNNReal (fun _ => 1) θ := hsurv.symm
    _ ≤ transition P T (fun _ => 1) θ := antitone_transition_one P θ hT

/-- The exact variational association and the zero-energy constant force
conservativity on one common set of full initial-law measure, for all times. -/
theorem ProperlyAssociatedDiffusion.ae_forall_transition_one_eq_one {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ t : Time,
      transition X.laws t (fun _ => 1) θ = 1 := by
  have : IsMarkovKernel X.laws := X.markov
  let u := fun θ => ∫ t in Ici (0 : ℝ), Real.exp (-t) *
    transition X.laws t.toNNReal (fun _ => 1) θ
  have hr := X.realizesForm 1 zero_lt_one (fun _ => 1) measurable_const (memLp_const (1 : ℝ))
  have hdom : ClosedDomain μ u := by
    simpa only [u, neg_mul, one_mul] using hr.1
  have heq := hr.2 (fun _ => 1) (closedDomain_const μ 1)
  have hzero := energyBilinear_const_right hcl hdom 1
  have hInt : (∫ θ, u θ ∂(μ : Measure Configuration)) = 1 := by
    have hh : energyBilinear μ u (fun _ => 1) + (∫ θ, u θ ∂(μ : Measure Configuration)) = 1 := by
      simpa [u, neg_mul] using heq
    rwa [hzero, zero_add] at hh
  have huInt : Integrable u (μ : Measure Configuration) :=
    hdom.choose_spec.1.integrable (by norm_num)
  have hu : u =ᵐ[(μ : Measure Configuration)] (fun _ => (1 : ℝ)) := by
    apply (integral_eq_iff_of_ae_le huInt (integrable_const (1 : ℝ))
      (ae_of_all _ (laplace_transition_one_le_one X.laws))).mp
    simpa using hInt
  exact hu.mono fun θ hθ => transition_one_eq_one_of_laplace X.laws θ hθ

/-- Symmetry and initial-law conservativity imply stationarity for every
bounded measurable real test. -/
theorem ProperlyAssociatedDiffusion.integral_transition_eq {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time)
    {f : Configuration → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (range f)) :
    (∫ θ, transition X.laws t f θ ∂(μ : Measure Configuration)) =
      ∫ θ, f θ ∂(μ : Measure Configuration) := by
  have hh := X.symmetric t (fun _ => 1) f measurable_const hf
    (by simp) hb
  simp only [one_mul] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [X.ae_forall_transition_one_eq_one hcl] with θ hθ
  rw [hθ t, mul_one]

/-- Absorption reduces survival for all real times to countably many integers. -/
theorem path_forall_ne_cemetery_iff_nat (ω : Path) :
    (∀ t : Time, ω.val t ≠ cemetery) ↔ ∀ n : ℕ, ω.val (n : Time) ≠ cemetery := by
  refine ⟨fun h n => h n, ?_⟩
  intro h t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h n (ω.property.2.2 t n hn ht)

                                                                          
                                                                   
theorem measurableSet_path_forall_ne_cemetery :
    MeasurableSet {ω : Path | ∀ t : Time, ω.val t ≠ cemetery} := by
  have hset : {ω : Path | ∀ t : Time, ω.val t ≠ cemetery} =
      ⋂ n : ℕ, {ω : Path | ω.val (n : Time) ≠ cemetery} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, path_forall_ne_cemetery_iff_nat]
  rw [hset]
  have hc : MeasurableSet ({cemetery} : Set State) := by
    convert (measurableSet_range_inr (α := Configuration) (β := Unit)) using 1
    ext s
    cases s <;> simp [cemetery]
  exact MeasurableSet.iInter fun n => ((measurable_pathEval (n : Time)) hc).compl

/-- All-time survival at a start gives almost-sure conservative paths from
that start, using only a countable intersection of coordinate events. -/
theorem ae_path_forall_ne_cemetery_of_transition_one (P : PathKernel) [IsMarkovKernel P]
    (θ : Configuration) (hθ : ∀ t : Time, transition P t (fun _ => 1) θ = 1) :
    ∀ᵐ ω ∂P θ, ∀ t : Time, ω.val t ≠ cemetery := by
  have hnat (n : ℕ) : ∀ᵐ ω ∂P θ, ω.val (n : Time) ≠ cemetery := by
    have he : (fun ω : Path => onState (fun _ : Configuration => (1 : ℝ)) (ω.val n)) =ᵐ[P θ]
        (fun _ => (1 : ℝ)) := by
      apply (integral_eq_iff_of_ae_le (integrable_survivalIntegrand P n θ)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun ω => (survivalIntegrand_mem_Icc n ω).2)).mp
      simpa [transition] using hθ n
    filter_upwards [he] with ω hω
    intro hc
    simp [hc, cemetery, onState] at hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  exact (path_forall_ne_cemetery_iff_nat ω).mpr hω

/-- The stationary mixture of the associated path laws never reaches the
cemetery, almost surely. This is a statement under μ; it does not assert capacity-q.e. validity. -/
theorem ProperlyAssociatedDiffusion.ae_mixed_path_forall_ne_cemetery {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) :
    ∀ᵐ ω ∂((μ : Measure Configuration).bind X.laws), ∀ t : Time, ω.val t ≠ cemetery := by
  have : IsMarkovKernel X.laws := X.markov
  apply Measure.ae_comp_of_ae_ae measurableSet_path_forall_ne_cemetery
  filter_upwards [X.ae_forall_transition_one_eq_one hcl] with θ hθ
  exact ae_path_forall_ne_cemetery_of_transition_one X.laws θ hθ

end
end CollisionNoncollision
