module

public import CollisionNoncollision.SectorGraph
public import CollisionNoncollision.CoreEnergyAlgebra
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! L² completion of the actual sector coordinate derivatives of an
energy-Cauchy sequence in the smooth core. No closability or external closed
form statement is assumed. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) :
    (eLpNorm f 2 ν) ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf
  convert h using 1 <;> norm_num

/-- Every coordinate derivative of a core function belongs to the actual
sector `L²` space, by domination by the global pre-energy. -/
theorem memLp_sectorPartial {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    {f : Configuration → ℝ} (hf : IsCore μ f) :
    MemLp (sectorPartial r f i) 2 (sectorMeasure μ r (p r n)) := by
  have hm : AEStronglyMeasurable (sectorPartial r f i) (sectorMeasure μ r (p r n)) :=
    (measurable_sectorPartial hf.1 hr i).aestronglyMeasurable
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hm).mpr
  have hi := (lintegral_sectorPartial_sq_le hr hreg i hf.1).trans_lt
    (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hf.2.2)
  convert hi using 1
  norm_num

/-- An energy-Cauchy core sequence gives a Cauchy sequence of each actual
sector derivative in the complete `L²` quotient. -/
theorem cauchySeq_sectorPartial_toLp {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    (u : ℕ → Core μ) (hu : EnergyCauchy μ u) :
    CauchySeq (fun j => (memLp_sectorPartial hr hreg i (u j).property).toLp
      (sectorPartial r (u j).val i)) := by
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  have hδ : 0 < ε ^ (2 : ℕ) / 2 := ENNReal.div_pos_iff.mpr
    ⟨ENNReal.pow_ne_zero hε.ne' 2, by norm_num⟩
  obtain ⟨N, hN⟩ := hu (ε ^ (2 : ℕ) / 2) hδ
  refine ⟨N, fun j hj k hk => ?_⟩
  have hb := lintegral_sectorPartial_sq_le hr hreg i ((u j).property.1.sub (u k).property.1)
  have heq : sectorPartial r ((u j).val - (u k).val) i =
      sectorPartial r (u j).val i - sectorPartial r (u k).val i := by
    funext x
    exact sectorPartial_sub (u j).property.1 (u k).property.1 hr i x
  rw [heq] at hb
  have ht : 2 * preEnergy μ ((u j).val - (u k).val) < ε ^ (2 : ℕ) := by
    have hh := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) (hN j k hj hk)
    calc
      _ = preEnergy μ ((u j).val - (u k).val) * 2 := mul_comm _ _
      _ < (ε ^ (2 : ℕ) / 2) * 2 := hh
      _ = ε ^ (2 : ℕ) := by rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hsq : (edist
      ((memLp_sectorPartial hr hreg i (u j).property).toLp (sectorPartial r (u j).val i))
      ((memLp_sectorPartial hr hreg i (u k).property).toLp (sectorPartial r (u k).val i))) ^ (2 : ℕ) <
        ε ^ (2 : ℕ) := by
    rw [Lp.edist_toLp_toLp, eLpNorm_two_sq
      ((memLp_sectorPartial hr hreg i (u j).property).aestronglyMeasurable.sub
        (memLp_sectorPartial hr hreg i (u k).property).aestronglyMeasurable)]
    exact hb.trans_lt ht
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  simpa only [ENNReal.rpow_two] using hsq

/-- Each actual sector coordinate derivative has a measurable `L²` limit,
with convergence in the squared-difference integral used by the slicing proof. -/
theorem exists_sectorPartial_L2_limit {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    (u : ℕ → Core μ) (hu : EnergyCauchy μ u) :
    ∃ d : Configuration × Tuple n → ℝ, Measurable d ∧
      MemLp d 2 (sectorMeasure μ r (p r n)) ∧
      Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d x‖ₑ ^ (2 : ℕ)
        ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  let ν := sectorMeasure μ r (p r n)
  let v := fun j => (memLp_sectorPartial hr hreg i (u j).property).toLp
    (sectorPartial r (u j).val i)
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_sectorPartial_toLp hr hreg i u hu)
  refine ⟨(d : Configuration × Tuple n → ℝ), (Lp.stronglyMeasurable d).measurable, Lp.memLp d, ?_⟩
  have hedist := tendsto_iff_edist_tendsto_0.mp hd
  have hpow : Tendsto (fun j => (edist (v j) d) ^ (2 : ℕ)) atTop (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hedist
    simpa [v, Function.comp_def] using hh
  apply hpow.congr'
  apply Eventually.of_forall
  intro j
  change (edist (v j) d) ^ (2 : ℕ) =
    ∫⁻ x, ‖(sectorPartial r (u j).val i - (d : Configuration × Tuple n → ℝ)) x‖ₑ ^ (2 : ℕ) ∂ν
  rw [← eLpNorm_two_sq
    ((memLp_sectorPartial hr hreg i (u j).property).aestronglyMeasurable.sub (Lp.aestronglyMeasurable d))]
  congr 1
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae
    ((memLp_sectorPartial hr hreg i (u j).property).coeFn_toLp.sub EventuallyEq.rfl)

/-- Choose the sector derivative limits simultaneously for all labels. -/
theorem exists_sectorGradient_L2_limit {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) (hu : EnergyCauchy μ u) :
    ∃ d : Fin n → Configuration × Tuple n → ℝ, ∀ i,
      Measurable (d i) ∧ MemLp (d i) 2 (sectorMeasure μ r (p r n)) ∧
      Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d i x‖ₑ ^ (2 : ℕ)
        ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  choose d hd using (fun i : Fin n => exists_sectorPartial_L2_limit hr hreg i u hu)
  exact ⟨d, hd⟩

/-- The labelled-sector pullback of a global squared `L²` difference is
bounded by that difference under the actual configuration law. -/
theorem lintegral_sectorGlue_difference_sq_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    {f g : Configuration → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ‖f (sectorGlue x) - g (sectorGlue x)‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) ≤ l2DistanceSq μ f g := by
  have hF : Measurable (fun θ => ‖f θ - g θ‖ₑ ^ (2 : ℕ)) := (hf.sub hg).enorm.pow_const 2
  rw [l2DistanceSq, eLpNorm_two_sq (f := fun θ => f θ - g θ)
    (show AEStronglyMeasurable (fun θ => f θ - g θ) (μ : Measure Configuration) from
      (hf.sub hg).aestronglyMeasurable)]
  rw [← lintegral_map hF (measurable_sectorGlue n)]
  exact lintegral_mono' (map_sectorMeasure_le hreg n) le_rfl

/-- Global `L²` approximation pulls back to the value component of every
labelled-sector graph norm. -/
theorem sectorGlue_L2_tendsto_zero {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) {f : Configuration → ℝ} (hf : Measurable f)
    (hu : ApproximatesL2 μ u f) :
    Tendsto (fun j => ∫⁻ x, ‖(u j).val (sectorGlue x) - f (sectorGlue x)‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall fun j => lintegral_sectorGlue_difference_sq_le hreg n
      (measurable_of_isLocal (u j).property.1.1) hf

/-- Value convergence and all derivative limits on a sector, ready for the
weighted-slicing and weak-derivative identification arguments. -/
theorem exists_sectorGraph_L2_limit {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) (hu : EnergyCauchy μ u) {f : Configuration → ℝ}
    (hf : Measurable f) (huf : ApproximatesL2 μ u f) :
    ∃ d : Fin n → Configuration × Tuple n → ℝ,
      Tendsto (fun j => ∫⁻ x, ‖(u j).val (sectorGlue x) - f (sectorGlue x)‖ₑ ^ (2 : ℕ)
        ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) ∧
      ∀ i, Measurable (d i) ∧ MemLp (d i) 2 (sectorMeasure μ r (p r n)) ∧
        Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d i x‖ₑ ^ (2 : ℕ)
          ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := exists_sectorGradient_L2_limit hr hreg n u hu
  exact ⟨d, sectorGlue_L2_tendsto_zero hreg n u hf huf, hd⟩

end
end CollisionNoncollision
