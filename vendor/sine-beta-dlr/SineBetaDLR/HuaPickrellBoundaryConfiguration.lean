module

public import SineBetaDLR.ConfigurationLaws
public import SineBetaDLR.DilationStatement
public import SineBetaDLR.HuaPickrellLocalLimitTests
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

private def reciprocalAtom (u : ℝ) : Measure ℝ :=
  if u = 0 then 0 else Measure.dirac ((Real.pi * u)⁻¹)

private def reciprocalMeasure (a : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun i => reciprocalAtom (a i)

private theorem reciprocalAtom_apply (u : ℝ) (s : Set ℝ) :
    reciprocalAtom u s = (↑(if u ≠ 0 ∧ (Real.pi * u)⁻¹ ∈ s then (1 : ℕ) else 0) : ℝ≥0∞) := by
  classical
  by_cases hu : u = 0
  · simp [reciprocalAtom, hu]
  · simp [reciprocalAtom, hu, Measure.dirac_apply, indicator_apply]

private theorem tendsto_abs_of_sq_summable {a : ℕ → ℝ}
    (ha : Summable fun i => (a i) ^ 2) : Tendsto (fun i => |a i|) atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ha.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h

private theorem reciprocalAtom_eventually_zero {a : ℕ → ℝ}
    (ha : Summable fun i => (a i) ^ 2) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    ∀ᶠ i in atTop, reciprocalAtom (a i) s = 0 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  let ε := (Real.pi * (|R| + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [(tendsto_abs_of_sq_summable ha).eventually_lt_const hε] with i hi
  by_cases h : a i = 0
  · simp [reciprocalAtom, h]
  have hlarge : R < |(Real.pi * a i)⁻¹| := by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    have heq : (Real.pi * ε)⁻¹ = |R| + 1 := by
      dsimp [ε]
      field_simp [Real.pi_ne_zero]
    calc
      R < |R| + 1 := by linarith [le_abs_self R]
      _ = (Real.pi * ε)⁻¹ := heq.symm
      _ ≤ (Real.pi * |a i|)⁻¹ := inv_anti₀ (mul_pos Real.pi_pos (abs_pos.mpr h))
        (mul_le_mul_of_nonneg_left hi.le Real.pi_pos.le)
  have hnot : (Real.pi * a i)⁻¹ ∉ s := fun hs =>
    hlarge.not_ge (by simpa only [Real.norm_eq_abs] using hR _ hs)
  rw [reciprocalAtom_apply, ite_eq_right (fun hh => hnot hh.2)]
  norm_num

private def reciprocalConfiguration (a : ℕ → ℝ) (ha : Summable fun i => (a i) ^ 2) :
    Configuration where
  measure := reciprocalMeasure a
  naturalMass s hs hb := by
    classical
    obtain ⟨N, hN⟩ := eventually_atTop.mp (reciprocalAtom_eventually_zero ha hb)
    refine ⟨∑ i ∈ Finset.range N, if a i ≠ 0 ∧ (Real.pi * a i)⁻¹ ∈ s then 1 else 0, ?_⟩
    rw [reciprocalMeasure, Measure.sum_apply _ hs, tsum_eq_sum (s := Finset.range N)
      (fun i hi => hN i (Nat.le_of_not_lt (fun h => hi (Finset.mem_range.mpr h))))]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one] using reciprocalAtom_apply (a i) s

private theorem measurableSet_sq_summable :
    MeasurableSet {a : ℕ → ℝ | Summable fun i => (a i) ^ 2} := by
  have heq : {a : ℕ → ℝ | Summable fun i => (a i) ^ 2} =
      ⋃ B : ℕ, ⋂ n : ℕ, {a : ℕ → ℝ | (∑ i ∈ Finset.range n, (a i) ^ 2) ≤ (B : ℝ)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨B, hB⟩ := exists_nat_gt (∑' i, (a i) ^ 2)
      exact ⟨B, fun n => (h.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)).trans hB.le⟩
    · rintro ⟨B, hB⟩
      exact summable_of_sum_range_le (fun _ => sq_nonneg _) hB
  rw [heq]
  apply MeasurableSet.iUnion
  intro B
  apply MeasurableSet.iInter
  intro n
  apply measurableSet_le _ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

private theorem measurable_reciprocalMeasure : Measurable reciprocalMeasure := by
  have hAtom : Measurable reciprocalAtom := by
    unfold reciprocalAtom
    refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
    exact Measure.measurable_dirac.comp ((measurable_const.mul measurable_id).inv)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [reciprocalMeasure, Measure.sum_apply _ hs]
  exact Measurable.tsum fun i =>
    (Measure.measurable_coe hs).comp (hAtom.comp (measurable_pi_apply i))

/-- The locally finite counting measure of the nonzero reciprocal O–V
coordinates. Each positive sequence entry contributes `(π * a i)⁻¹`, and
negative-sequence magnitudes contribute `(-π * b i)⁻¹`. Outside the Borel
square-summable domain the map gives the empty configuration. -/
@[no_expose] def huaPickrellBoundaryConfiguration (a b : ℕ → ℝ) : Configuration :=
  if h : (Summable fun i => (a i) ^ 2) ∧ (Summable fun i => (b i) ^ 2) then
    (reciprocalConfiguration a h.1).add
      (reciprocalConfiguration (fun i => -b i) (by simpa using h.2))
  else Configuration.empty

theorem measurable_huaPickrellBoundaryConfiguration :
    Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => huaPickrellBoundaryConfiguration p.1 p.2) := by
  apply Configuration.measurable_of_measure
  let s : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Prod.fst ⁻¹' {a | Summable fun i => (a i) ^ 2}) ∩
      (Prod.snd ⁻¹' {b | Summable fun i => (b i) ^ 2})
  have hs : MeasurableSet s := (measurableSet_sq_summable.preimage measurable_fst).inter
    (measurableSet_sq_summable.preimage measurable_snd)
  have hneg : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fun i => -p.2 i) :=
    Measurable.of_eval (fun i => ((measurable_pi_apply i).comp measurable_snd).neg)
  have hM := (measurable_reciprocalMeasure.comp measurable_fst).add
    (measurable_reciprocalMeasure.comp hneg)
  have hM' : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => if p ∈ s then
      reciprocalMeasure p.1 + reciprocalMeasure (fun i => -p.2 i) else Configuration.empty.measure) :=
    hM.ite hs measurable_const
  convert hM' using 1
  funext p
  by_cases h : (Summable fun i => (p.1 i) ^ 2) ∧ (Summable fun i => (p.2 i) ^ 2)
  · rw [huaPickrellBoundaryConfiguration, dite_eq_left h, ite_eq_left (show p ∈ s from h)]
    rfl
  · rw [huaPickrellBoundaryConfiguration, dite_eq_right h, ite_eq_right (show p ∉ s from h)]

private theorem integral_reciprocalConfiguration {a : ℕ → ℝ}
    (ha : Summable fun i => (a i) ^ 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x, f x ∂(reciprocalConfiguration a ha).measure) =
      ∑' i, huaPickrellReciprocalTest f (a i) := by
  have hi : Integrable f (reciprocalConfiguration a ha).measure :=
    hf.integrable_of_hasCompactSupport hs
  change Integrable f (Measure.sum fun i => reciprocalAtom (a i)) at hi
  change (∫ x, f x ∂Measure.sum (fun i => reciprocalAtom (a i))) = _
  rw [integral_sum_measure hi]
  congr 1
  funext i
  by_cases h : a i = 0
  · simp [reciprocalAtom, huaPickrellReciprocalTest, h]
  · simp [reciprocalAtom, huaPickrellReciprocalTest, h]

/-- Compact-test pairing with the boundary agrees with the two signed O–V
point-test series, including multiplicity. -/
theorem integral_huaPickrellBoundaryConfiguration {a b : ℕ → ℝ}
    (ha : Summable fun i => (a i) ^ 2) (hb : Summable fun i => (b i) ^ 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x, f x ∂(huaPickrellBoundaryConfiguration a b).measure) =
      (∑' i, huaPickrellReciprocalTest f (a i)) + ∑' i, huaPickrellReciprocalTest f (-b i) := by
  have hn : Summable fun i => (-b i) ^ 2 := by simpa using hb
  rw [huaPickrellBoundaryConfiguration, dite_eq_left ⟨ha, hb⟩, Configuration.add]
  rw [integral_add_measure (hf.integrable_of_hasCompactSupport hs)
    (hf.integrable_of_hasCompactSupport hs), integral_reciprocalConfiguration ha hf hs,
    integral_reciprocalConfiguration hn hf hs]

end
end SineBetaDLR
