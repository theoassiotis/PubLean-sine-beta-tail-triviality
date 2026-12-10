module

public import SineBetaMom.JacobiIntervalCountCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace SineBetaMom

/-- For simple rows the set count is the numerical sum over the labels. -/
theorem finiteScaledIntervalCount_toReal_eq_sum {N : ℕ} {θ : Angles N}
    (hN : 0 < N) (hθ : Function.Injective θ) (a b : ℝ) :
    (finiteScaledIntervalCount a b θ).toReal =
      ∑ i, (Ioc a b).indicator (fun _ => (1 : ℝ)) ((N : ℝ) * θ i) := by
  classical
  let x (i : Fin N) := (N : ℝ) * θ i
  let labels := Finset.univ.filter (fun i => x i ∈ Ioc a b)
  have hInjective : Function.Injective x := fun _ _ h =>
    hθ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') h)
  have hImage : x '' (labels : Set (Fin N)) = Set.range x ∩ Ioc a b := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Set.mem_range_self i, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  change (Set.range x ∩ Ioc a b).encard.toENNReal.toReal = _
  rw [← hImage, hInjective.encard_image, Set.encard_coe_eq_coe_finsetCard]
  simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast, Set.indicator, ← Finset.natCast_card_filter,
    labels, x]

/-- Bounded continuous tests of the numerical half-open count converge from
the retained-rank `Nθ` circular Jacobi law to the phase count. -/
theorem tendsto_integral_jacobiNumericalIntervalCount {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {P : PhaseModel} (hP : IsPhaseModel P β δ) (a b : ℝ) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ θ, F (∑ i, (Ioc a b).indicator (fun _ => (1 : ℝ))
      ((N : ℝ) * θ i)) ∂jacobiLaw β δ N) atTop
      (𝓝 (∫ ω, F ((pointCount P (Ioc a b) ω).toReal) ∂P.law)) := by
  obtain ⟨C⟩ := exists_jacobiIntervalCountCoupling hβ hδ hP
  let : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff C.phaseLaw.measurable.aemeasurable).mp
      (C.phaseLaw.map_eq.symm ▸ hP.1)
  let finite (N : ℕ) (θ : Angles N) := F ((finiteScaledIntervalCount a b θ).toReal)
  let bulk (ω : P.Sample) := F ((pointCount P (Ioc a b) ω).toReal)
  have hFinM (N : ℕ) : Measurable (finite N) :=
    F.continuous.measurable.comp (measurable_finiteScaledIntervalCount N a b).ennreal_toReal
  have hBulkM : Measurable bulk :=
    F.continuous.measurable.comp (hP.2.2.2.2.2.2.1 _ measurableSet_Ioc).ennreal_toReal
  have hAngleM (N : ℕ) : Measurable (C.angles N) := by
    cases N with
    | zero =>
      exact measurable_of_subsingleton_codomain _
    | succ n => exact (C.finiteLaw (n+1) n.succ_pos).measurable
  have hCoupled : Tendsto (fun N : ℕ => ∫ w, finite N (C.angles N w) ∂C.law) atTop
      (𝓝 (∫ w, bulk (C.phaseSample w) ∂C.law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · exact fun N => ((hFinM N).comp (hAngleM N)).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      exact Eventually.of_forall fun w => F.norm_coe_le_norm _
    · filter_upwards [C.intervalExact a b] with w hw
      exact tendsto_const_nhds.congr' (hw.mono fun N hN => congrArg (fun x : ℝ≥0∞ => F x.toReal) hN.symm)
  have hBulkEq : (∫ w, bulk (C.phaseSample w) ∂C.law) = ∫ w, bulk w ∂P.law :=
    C.phaseLaw.hasLaw.integral_comp hBulkM.aestronglyMeasurable
  rw [hBulkEq] at hCoupled
  apply hCoupled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hFiniteEq : (∫ w, finite N (C.angles N w) ∂C.law) = ∫ θ, finite N θ ∂jacobiLaw β δ N :=
    (C.finiteLaw N hN).hasLaw.integral_comp (hFinM N).aestronglyMeasurable
  rw [hFiniteEq]
  apply integral_congr_ae
  filter_upwards [(jacobiLaw_ac β δ N).ae_le (ae_anglesVolume_distinct N)] with θ hθ
  exact congrArg (fun x : ℝ => F x) (finiteScaledIntervalCount_toReal_eq_sum hN hθ a b)

end SineBetaMom

end
