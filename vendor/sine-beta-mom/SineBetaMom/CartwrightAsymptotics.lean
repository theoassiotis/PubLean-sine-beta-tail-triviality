module

public import SineBetaMom.CartwrightDisk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Weight a zero by the side of the real line on which it lies. -/
noncomputable def signedZeroWeight (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem signedZeroWeight_mul_abs (x : ℝ) : signedZeroWeight x * |x| = x := by
  rcases le_or_gt 0 x with hx | hx
  · simp [signedZeroWeight, hx, abs_of_nonneg hx]
  · simp [signedZeroWeight, hx.not_ge, abs_of_neg hx]

/-- The number of nonnegative real zeros minus the number of negative ones
in the strict symmetric window. -/
noncomputable def symmetricSignedZeroCount (points : Set ℝ) (R : ℝ) : ℝ :=
  ∑ x ∈ symmetricTruncation points R, signedZeroWeight x

theorem symmetricSignedZeroCount_eq_card_difference (points : Set ℝ) (R : ℝ) :
    symmetricSignedZeroCount points R =
      ((symmetricTruncation points R).filter (0 ≤ ·)).card -
      (((symmetricTruncation points R).filter (· < 0)).card : ℝ) := by
  classical
  rw [symmetricSignedZeroCount, ← Finset.sum_filter_add_sum_filter_not (symmetricTruncation points R) (0 ≤ ·)]
  have hPos : ∑ x ∈ (symmetricTruncation points R).filter (0 ≤ ·), signedZeroWeight x =
      ((symmetricTruncation points R).filter (0 ≤ ·)).card := by
    calc
      _ = ∑ _x ∈ (symmetricTruncation points R).filter (0 ≤ ·), (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  have hNeg : ∑ x ∈ (symmetricTruncation points R).filter (fun x => ¬ 0 ≤ x), signedZeroWeight x =
      -(((symmetricTruncation points R).filter (· < 0)).card : ℝ) := by
    simp_rw [not_le]
    rw [show (∑ x ∈ (symmetricTruncation points R).filter (· < 0), signedZeroWeight x) =
      ∑ _x ∈ (symmetricTruncation points R).filter (· < 0), (-1 : ℝ) from
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2.not_ge]
    simp
  rw [hPos, hNeg, sub_eq_add_neg]

private theorem symmetricSignedZeroCount_eq_sum_on_window {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {R t : ℝ} (ht : t ≤ R) :
    symmetricSignedZeroCount points t = ∑ x ∈ symmetricTruncation points R,
      (Ioi |x|).indicator (fun _ => signedZeroWeight x) t := by
  classical
  rw [symmetricSignedZeroCount]
  have hEq : symmetricTruncation points t =
      (symmetricTruncation points R).filter (fun x => |x| < t) := by
    ext x
    rw [Finset.mem_filter, mem_symmetricTruncation_of_finite (hLocal t),
      mem_symmetricTruncation_of_finite (hLocal R)]
    exact ⟨fun hx => ⟨⟨hx.1, hx.2.trans_le ht⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [hEq, Finset.sum_filter]
  simp only [Set.indicator, mem_Ioi]

private theorem intervalIntegrable_signedZeroStep (x a b : ℝ) :
    IntervalIntegrable ((Ioi |x|).indicator (fun _ => signedZeroWeight x)) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ioi)

theorem intervalIntegrable_symmetricSignedZeroCount {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (a b : ℝ) :
    IntervalIntegrable (symmetricSignedZeroCount points) volume a b := by
  let R := max a b
  have hSum : IntervalIntegrable (fun t => ∑ x ∈ symmetricTruncation points R,
      (Ioi |x|).indicator (fun _ => signedZeroWeight x) t) volume a b := by
    simp_rw [← Finset.sum_apply]
    exact IntervalIntegrable.sum _ fun x _ => intervalIntegrable_signedZeroStep x a b
  refine hSum.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun t ht => ?_)
  exact (symmetricSignedZeroCount_eq_sum_on_window hLocal ht.2).symm

private theorem integral_signedZeroStep {R x : ℝ} (hx : |x| < R) :
    (∫ t in (0 : ℝ)..R, (Ioi |x|).indicator (fun _ => signedZeroWeight x) t) =
      (R - |x|) * signedZeroWeight x := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx.le
  rw [intervalIntegral.integral_of_le hR, MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hI : Ioi |x| ∩ Ioc (0 : ℝ) R = Ioc |x| R := by
    ext t
    constructor
    · rintro ⟨ht, _, hR⟩
      exact ⟨ht, hR⟩
    · rintro ⟨ht, hR⟩
      exact ⟨ht, (abs_nonneg x).trans_lt ht, hR⟩
  rw [hI, ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const, smul_eq_mul]

/-- Summation by parts on the strict symmetric windows, for the signed
first moment in Levin's differentiated Jensen formula. -/
theorem symmetricZeroSum_eq_signedCount_integral {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {R : ℝ} (hR : 0 ≤ R) :
    (∑ x ∈ symmetricTruncation points R, x) = R * symmetricSignedZeroCount points R -
      ∫ t in (0 : ℝ)..R, symmetricSignedZeroCount points t := by
  have hEq : (uIcc (0 : ℝ) R).EqOn (symmetricSignedZeroCount points) (fun t =>
      ∑ x ∈ symmetricTruncation points R, (Ioi |x|).indicator (fun _ => signedZeroWeight x) t) := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    exact symmetricSignedZeroCount_eq_sum_on_window hLocal ht.2
  rw [intervalIntegral.integral_congr hEq]
  rw [intervalIntegral.integral_finsetSum (fun x _ => intervalIntegrable_signedZeroStep x 0 R),
    symmetricSignedZeroCount, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_signedZeroStep ((mem_symmetricTruncation_of_finite (hLocal R)).mp hx).2]
  calc
    x = signedZeroWeight x * |x| := (signedZeroWeight_mul_abs x).symm
    _ = _ := by ring

private theorem tendsto_normalized_intervalIntegral_of_sublinear {A : ℝ → ℝ}
    (hI : ∀ a b, IntervalIntegrable A volume a b)
    (hA : Tendsto (fun t => A t / t) atTop (𝓝 0)) :
    Tendsto (fun R => (∫ t in (0 : ℝ)..R, A t) / R ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hA ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hA (ε / 2) (half_pos hε))
  let a := max 1 M
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have hTail (t : ℝ) (ht : a ≤ t) : |A t| ≤ ε / 2 * t := by
    have h := hM t ((le_max_right ..).trans ht)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha.trans_le ht)] at h
    exact (div_lt_iff₀ (ha.trans_le ht)).mp h |>.le
  have hConst : Tendsto (fun R : ℝ => |∫ t in (0 : ℝ)..a, A t| / R ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow two_ne_zero, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.const_mul |∫ t in (0 : ℝ)..a, A t|
  filter_upwards [eventually_ge_atTop a, (Metric.tendsto_nhds.mp hConst) (ε / 2) (half_pos hε)]
    with R hR hC
  have hR₀ : 0 < R := ha.trans_le hR
  have hInt : |∫ t in a..R, A t| ≤ ε / 2 * R ^ 2 := by
    have hK : |∫ t in a..R, A t| ≤ (ε / 2 * R) * |R - a| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hR] at ht
      rw [Real.norm_eq_abs]
      exact (hTail t ht.1.le).trans (mul_le_mul_of_nonneg_left ht.2 (half_pos hε).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hR)] at hK
    refine hK.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) (by positivity)
  change dist ((∫ t in (0 : ℝ)..R, A t) / R ^ 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hR₀),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a R)]
  have hQ : |∫ t in a..R, A t| / R ^ 2 ≤ ε / 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hR₀)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hC
  refine (div_le_div_of_nonneg_right (abs_add_le ..) (sq_nonneg R)).trans_lt ?_
  rw [add_div]
  linarith

/-- Equal asymptotic positive and negative zero counts make the normalized
signed first moment tend to zero. -/
theorem tendsto_symmetricZeroSum_div_sq_of_balanced_counts {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hCount : Tendsto (fun R => symmetricSignedZeroCount points R / R) atTop (𝓝 0)) :
    Tendsto (fun R => (∑ x ∈ symmetricTruncation points R, x) / R ^ 2) atTop (𝓝 0) := by
  have hInt := tendsto_normalized_intervalIntegral_of_sublinear
    (intervalIntegrable_symmetricSignedZeroCount hLocal) hCount
  refine (by simpa only [sub_zero] using hCount.sub hInt :
    Tendsto (fun R => symmetricSignedZeroCount points R / R -
      (∫ t in (0 : ℝ)..R, symmetricSignedZeroCount points t) / R ^ 2) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [symmetricZeroSum_eq_signedCount_integral hLocal hR.le, sub_div]
  congr 1
  field_simp [hR.ne']

/-- Positive radii for which the circle has no real zero on its boundary. -/
def regularZeroRadii (points : Set ℝ) : Set ℝ :=
  {R | 0 < R ∧ ∀ x ∈ points, |x| ≠ R}

private theorem exists_regular_radius_with_same_truncation {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {R L : ℝ} (hL : L < R) (hL₀ : 0 ≤ L) :
    ∃ r > L, r ∈ regularZeroRadii points ∧ symmetricTruncation points r = symmetricTruncation points R := by
  classical
  let s := insert L ((symmetricTruncation points R).image abs)
  have hs : s.Nonempty := ⟨L, Finset.mem_insert_self ..⟩
  let b := s.max' hs
  have hLb : L ≤ b := Finset.le_max' s L (Finset.mem_insert_self ..)
  have hb : b < R := by
    apply (Finset.max'_lt_iff _ hs).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ((mem_symmetricTruncation_of_finite (hLocal R)).mp hx).2
  let r := (b + R) / 2
  have hbr : b < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hsmall (x : ℝ) (hx : x ∈ symmetricTruncation points R) : |x| < r :=
    (Finset.le_max' s |x| (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).trans_lt hbr
  refine ⟨r, hLb.trans_lt hbr, ⟨hL₀.trans_lt (hLb.trans_lt hbr), ?_⟩, ?_⟩
  · intro x hx he
    have h := hsmall x ((mem_symmetricTruncation_of_finite (hLocal R)).mpr ⟨hx, he ▸ hrR⟩)
    exact h.ne he
  · ext x
    rw [mem_symmetricTruncation_of_finite (hLocal r)]
    exact ⟨fun hx => (mem_symmetricTruncation_of_finite (hLocal R)).mpr ⟨hx.1, hx.2.trans hrR⟩,
      fun hx => ⟨((mem_symmetricTruncation_of_finite (hLocal R)).mp hx).1, hsmall x hx⟩⟩

theorem neBot_atTop_regularZeroRadii {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) :
    (atTop ⊓ 𝓟 (regularZeroRadii points)).NeBot := by
  rw [inf_principal_neBot_iff]
  intro U hU
  obtain ⟨L, hL⟩ := eventually_atTop.mp hU
  obtain ⟨R, hR⟩ := exists_gt (max L 0)
  obtain ⟨r, hrL, hr, _⟩ := exists_regular_radius_with_same_truncation hLocal hR (le_max_right L 0)
  exact ⟨r, hL r ((le_max_left ..).trans hrL.le), hr⟩

theorem tendsto_symmetricReciprocalSum_along_regular_radii {f : ℂ → ℂ} {points : Set ℝ} {l : Filter ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0)
    (hl : l ≤ atTop) (hRegular : ∀ᶠ R in l, R ∈ regularZeroRadii points)
    (hBoundary : Tendsto (cartwrightBoundaryCoefficient f) l (𝓝 0))
    (hBalance : Tendsto (fun R => symmetricSignedZeroCount points R / R) atTop (𝓝 0)) :
    Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) l (𝓝 (-(deriv f 0 / f 0).re)) := by
  have hZeroSum := (tendsto_symmetricZeroSum_div_sq_of_balanced_counts hLocal hBalance).mono_left hl
  have h := (hBoundary.add hZeroSum).sub_const (deriv f 0 / f 0).re
  rw [add_zero, zero_sub] at h
  apply h.congr'
  filter_upwards [hRegular] with R hR
  have hId := cartwright_logDeriv_eq_boundaryCoefficient hf hf₀ hR.1 (hLocal R) hZeros hSimple hR.2
  linarith

/-- Levin's finite-radius logarithmic derivative formula gives the exact
reciprocal principal value once its two asymptotic error terms vanish.
Strict truncations allow transfer from regular radii to every radius. -/
theorem tendsto_symmetricReciprocalSum_of_cartwright_asymptotics {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0)
    (hBoundary : Tendsto (cartwrightBoundaryCoefficient f) (atTop ⊓ 𝓟 (regularZeroRadii points)) (𝓝 0))
    (hBalance : Tendsto (fun R => symmetricSignedZeroCount points R / R) atTop (𝓝 0)) :
    Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop (𝓝 (-(deriv f 0 / f 0).re)) := by
  have hLim := tendsto_symmetricReciprocalSum_along_regular_radii hf hf₀ hLocal hZeros hSimple
    inf_le_left (eventually_inf_principal.mpr (Eventually.of_forall fun _ hR => hR)) hBoundary hBalance
  rw [Metric.tendsto_nhds] at hLim ⊢
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_inf_principal.mp (hLim ε hε))
  filter_upwards [eventually_gt_atTop (max L 0)] with R hR
  obtain ⟨r, hrL, hr, he⟩ := exists_regular_radius_with_same_truncation hLocal hR (le_max_right L 0)
  rw [← he]
  exact hL r ((le_max_left L 0).trans hrL.le) hr

end SineBetaMom

end
