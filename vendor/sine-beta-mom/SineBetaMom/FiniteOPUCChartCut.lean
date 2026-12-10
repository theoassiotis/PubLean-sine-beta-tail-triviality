module

public import SineBetaMom.FiniteOPUCChart
import SineBetaMom.KNChartVolume
import SineBetaMom.SpectralWeightLaw
import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

private theorem unitPoint_sum_eq_prod {ι : Type*} (s : Finset ι) (θ : ι → ℝ) :
    unitPoint (∑ i ∈ s, θ i) = ∏ i ∈ s, unitPoint (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitPoint]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, unitPoint_add, ih]

private theorem unitPoint_eq_one_iff_int (t : ℝ) :
    unitPoint t = 1 ↔ ∃ k : ℤ, t = 2 * Real.pi * (k : ℝ) := by
  rw [unitPoint, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re]
    ring

/-- The terminal unit coefficient lies on the argument cut exactly when the
sum of the lifted angles meets one of these affine levels. -/
theorem knChartVerblunsky_terminal_eq_neg_one_iff {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) :
    knChartVerblunsky x n = -1 ↔
      ∃ k : ℤ, (∑ i, knChartAngle x i) = -(↑(n + 1) : ℝ) * Real.pi + 2 * Real.pi * (k : ℝ) := by
  have hπ : unitPoint Real.pi = -1 := by rw [unitPoint, mul_comm, Complex.exp_pi_mul_I]
  have hP := star_finiteVerblunsky_terminal_eq_prod (Nat.succ_pos n) (knChartNode_norm x)
    (knSortedSpectralChart_node_injective hx) hx.1
  rw [show n + 1 - 1 = n by omega] at hP
  change star (knChartVerblunsky x n) = -∏ i, -(unitPoint (knChartAngle x i)) at hP
  have hNeg (i : Fin (n + 1)) : -(unitPoint (knChartAngle x i)) = unitPoint (Real.pi + knChartAngle x i) := by
    rw [unitPoint_add, hπ, neg_one_mul]
  simp_rw [hNeg] at hP
  rw [← unitPoint_sum_eq_prod, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hP
  have hStar : knChartVerblunsky x n = -1 ↔ star (knChartVerblunsky x n) = -1 := by
    simpa only [star_neg, star_one] using
      (star_injective.eq_iff (a := knChartVerblunsky x n) (b := (-1 : ℂ))).symm
  rw [hStar, hP, neg_inj, unitPoint_eq_one_iff_int]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

private theorem volume_knAngleSum_level_eq_zero (n : ℕ) (c : ℝ) :
    volume {x : KNChart n | (∑ i, knChartAngle x i) = c} = 0 := by
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i
  have hL (θ : Fin (n + 1) → ℝ) : L θ = ∑ i, θ i := by simp [L]
  have hNonzero : L ≠ 0 := by
    intro h
    have hEval := LinearMap.congr_fun h (fun _ => (1 : ℝ))
    rw [hL] at hEval
    simp at hEval
    exact (show 0 < (n : ℝ) + 1 by positivity).ne' hEval
  let E : Set (Angles (n + 1)) := {θ | L θ = c}
  have hE : MeasurableSet E := measurableSet_eq_fun L.continuous_of_finiteDimensional.measurable measurable_const
  have hCut : {x : KNChart n | (∑ i, knChartAngle x i) = c} =
      (knPhysicalCoordinateEquiv n) ⁻¹' (E ×ˢ (univ : Set (Fin (n+1) → ℝ))) := by
    ext x
    simp [knPhysicalCoordinateEquiv_apply, E, hL]
  rw [hCut, (volume_preserving_knPhysicalCoordinateEquiv n).measure_preimage
    (hE.prod MeasurableSet.univ).nullMeasurableSet]
  change Measure.prod (volume : Measure (Angles (n + 1))) (volume : Measure (Fin (n+1) → ℝ))
    (E ×ˢ univ) = 0
  rw [Measure.prod_prod, volume_spectralCoordinate_linearLevel_eq_zero L hNonzero c, zero_mul]

/-- Terminal argument cuts remove no Lebesgue mass from the sorted chart. -/
theorem volume_knSortedSpectralChart_terminal_cut_zero (n : ℕ) :
    volume (knSortedSpectralChart n \ knSortedSpectralChartSlit n) = 0 := by
  let E (k : ℤ) := {x : KNChart n | (∑ i, knChartAngle x i) =
    -(↑(n + 1) : ℝ) * Real.pi + 2 * Real.pi * (k : ℝ)}
  refine measure_mono_null (t := ⋃ k : ℤ, E k) ?_ (measure_iUnion_null_iff.mpr fun k =>
    volume_knAngleSum_level_eq_zero n _)
  rintro x ⟨hx, hNot⟩
  have hA : knChartVerblunsky x n = -1 := Classical.not_not.mp (fun h => hNot ⟨hx, h⟩)
  obtain ⟨k, hk⟩ := (knChartVerblunsky_terminal_eq_neg_one_iff hx).mp hA
  exact mem_iUnion.mpr ⟨k, hk⟩

theorem ae_knSortedSpectralChartSlit (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure (KNChart n)).restrict (knSortedSpectralChart n),
      x ∈ knSortedSpectralChartSlit n := by
  rw [ae_iff]
  change (volume : Measure (KNChart n)).restrict (knSortedSpectralChart n)
    (knSortedSpectralChartSlit n)ᶜ = 0
  rw [Measure.restrict_apply (isOpen_knSortedSpectralChartSlit n).measurableSet.compl,
    ← sdiff_eq_compl_inter]
  exact volume_knSortedSpectralChart_terminal_cut_zero n

end SineBetaMom

end
