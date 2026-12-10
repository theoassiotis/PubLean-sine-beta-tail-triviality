module

public import SineBetaMom.CartwrightJensenCount
import Mathlib.Data.Finset.CastCard

@[expose] public section

open Complex Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The logarithmic derivative weights from the differentiated Jensen formula. -/
noncomputable def cartwrightDampedReciprocalSum (points : Set ℝ) (R : ℝ) : ℝ :=
  ∑ x ∈ symmetricTruncation points R, (x⁻¹ - x / R ^ 2)

/-- The signed first zero moment in the differentiated Jensen formula. -/
noncomputable def cartwrightNormalizedZeroSum (points : Set ℝ) (R : ℝ) : ℝ :=
  (∑ x ∈ symmetricTruncation points R, x) / R ^ 2

private theorem cartwrightDampedReciprocalSum_eq_sub (points : Set ℝ) (R : ℝ) :
    cartwrightDampedReciprocalSum points R =
      (∑ x ∈ symmetricTruncation points R, x⁻¹) - cartwrightNormalizedZeroSum points R := by
  rw [cartwrightDampedReciprocalSum, cartwrightNormalizedZeroSum, Finset.sum_sub_distrib, Finset.sum_div]

private theorem calc_cartwrightDampedReciprocalSum_sub {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    cartwrightDampedReciprocalSum points R - cartwrightDampedReciprocalSum points r =
      (1 - (r / R) ^ 2) * cartwrightNormalizedZeroSum points r +
        (∑ x ∈ (symmetricTruncation points R) \ (symmetricTruncation points r), (x⁻¹ - x / R ^ 2)) := by
  classical
  have hR := hr.trans_le hrR
  let s := symmetricTruncation points r
  let S := symmetricTruncation points R
  have hSub : s ⊆ S := symmetricTruncation_mono hLocal hrR
  have hBig := Finset.sum_sdiff (f := fun x : ℝ => x⁻¹ - x / R ^ 2) hSub
  change _ + _ = cartwrightDampedReciprocalSum points R at hBig
  have hOld : (∑ x ∈ s, (x⁻¹ - x / R ^ 2)) - cartwrightDampedReciprocalSum points r =
      (1 - (r / R) ^ 2) * cartwrightNormalizedZeroSum points r := by
    simp only [cartwrightDampedReciprocalSum, cartwrightNormalizedZeroSum, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    change ((∑ x ∈ s, x⁻¹) - (∑ x ∈ s, x) / R ^ 2) -
      ((∑ x ∈ s, x⁻¹) - (∑ x ∈ s, x) / r ^ 2) =
      (1 - (r / R) ^ 2) * ((∑ x ∈ s, x) / r ^ 2)
    field_simp
    ring
  linarith

private theorem abs_dampedReciprocal_le {R r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) (hxR : |x| ≤ R) :
    |x⁻¹ - x / R ^ 2| ≤ (1 - (r / R) ^ 2) / r := by
  have hxP : 0 < |x| := hr.trans_le hx
  have hxne : x ≠ 0 := abs_pos.mp hxP
  have hRP : 0 < R := hxP.trans_le hxR
  have hE : x⁻¹ - x / R ^ 2 = x⁻¹ * (1 - (|x| / R) ^ 2) := by
    rw [div_pow, sq_abs]
    field_simp
  have hNonneg : 0 ≤ 1 - (|x| / R) ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (div_nonneg hxP.le hRP.le) ((div_le_one hRP).mpr hxR))
  rw [hE, abs_mul, abs_inv, abs_of_nonneg hNonneg, div_eq_inv_mul (1 - (r / R) ^ 2) r]
  apply mul_le_mul
  · exact inv_anti₀ hr hx
  · exact sub_le_sub_left
      (pow_le_pow_left₀ (div_nonneg hr.le hRP.le) (div_le_div_of_nonneg_right hx hRP.le) _) _
  · exact hNonneg
  · exact inv_nonneg.mpr hr.le

private theorem abs_cartwrightNormalizedZeroSum_le {points : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hLocal : (points ∩ Icc (-r) r).Finite) :
    |cartwrightNormalizedZeroSum points r| ≤ ((symmetricTruncation points r).card : ℝ) / r := by
  rw [cartwrightNormalizedZeroSum, abs_div, abs_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ (∑ x ∈ symmetricTruncation points r, |x|) / r ^ 2 :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (sq_nonneg r)
    _ ≤ (∑ _x ∈ symmetricTruncation points r, r) / r ^ 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ hx =>
        ((mem_symmetricTruncation_of_finite hLocal).mp hx).2.le)) (sq_nonneg r)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

private theorem abs_cartwrightDampedReciprocalSum_shell_le {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    |(∑ x ∈ (symmetricTruncation points R) \ (symmetricTruncation points r), (x⁻¹ - x / R ^ 2))| ≤
      ((((symmetricTruncation points R).card : ℝ) - ((symmetricTruncation points r).card : ℝ)) / r) *
        (1 - (r / R) ^ 2) := by
  classical
  let S := symmetricTruncation points R
  let s := symmetricTruncation points r
  have hs : s ⊆ S := symmetricTruncation_mono hLocal hrR
  calc
    _ ≤ ∑ x ∈ S \ s, |x⁻¹ - x / R ^ 2| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ S \ s, (1 - (r / R) ^ 2) / r := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxS, hxs⟩ := Finset.mem_sdiff.mp hx
      have hxZ := (mem_symmetricTruncation_of_finite (hLocal R)).mp hxS
      have hxR : r ≤ |x| := not_lt.mp fun h =>
        hxs ((mem_symmetricTruncation_of_finite (hLocal r)).mpr ⟨hxZ.1, h⟩)
      exact abs_dampedReciprocal_le hr hxR hxZ.2.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_sdiff hs]; ring

private theorem abs_cartwrightDampedReciprocalSum_sub_le {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    |cartwrightDampedReciprocalSum points R - cartwrightDampedReciprocalSum points r| ≤
      (((symmetricTruncation points R).card : ℝ) / r) * (1 - (r / R) ^ 2) := by
  have hR := hr.trans_le hrR
  have hC : 0 ≤ 1 - (r / R) ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (div_nonneg hr.le hR.le) ((div_le_one hR).mpr hrR))
  rw [calc_cartwrightDampedReciprocalSum_sub hLocal hr hrR]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hC]
  calc
    _ ≤ (1 - (r / R) ^ 2) * (((symmetricTruncation points r).card : ℝ) / r) +
        ((((symmetricTruncation points R).card : ℝ) - ((symmetricTruncation points r).card : ℝ)) / r) *
          (1 - (r / R) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_cartwrightNormalizedZeroSum_le hr (hLocal r)) hC)
        (abs_cartwrightDampedReciprocalSum_shell_le hLocal hr hrR)
    _ = _ := by ring

private theorem tendsto_cartwrightDampedReciprocalSum_of_nearby {points : Set ℝ} {good : Set ℝ} {a d : ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hNear : hasNearbyGoodZeroRadii good)
    (hCount : Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop (𝓝 d))
    (hT : Tendsto (cartwrightDampedReciprocalSum points) (atTop ⊓ 𝓟 good) (𝓝 a)) :
    Tendsto (cartwrightDampedReciprocalSum points) atTop (𝓝 a) := by
  have hd : 0 ≤ d := ge_of_tendsto hCount ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by positivity)
  let N := fun R => ((symmetricTruncation points R).card : ℝ)
  have hCnt : ∀ᶠ R in atTop, N R / R ≤ d + 1 := Metric.tendsto_nhds.mp hCount 1 zero_lt_one |>.mono
    fun R h => by rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  rw [Metric.tendsto_nhds] at hT ⊢
  intro ε hε
  let η := min 1 (ε / (16 * (d + 1)))
  have hd₁ : 0 < d + 1 := by linarith
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hd₁))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hεη : 4 * η * (d + 1) ≤ ε / 4 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) hd₁)).mp (min_le_right 1 (ε / (16 * (d + 1))))
    change η * (16 * (d + 1)) ≤ ε at h
    linarith
  have hηP : 0 < 1 + η := by positivity
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_inf_principal.mp (hT (ε / 2) (half_pos hε)))
  let M := max 1 L
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [hNear η hη, eventually_ge_atTop ((1 + η) * M), hCnt] with R hRnear hlarge hRcnt
  obtain ⟨r, hrG, hrlo, hrhi⟩ := hRnear
  have hMr : M ≤ r := ((le_div_iff₀ hηP).mpr (by linarith)).trans hrlo
  have hr₀ : 0 < r := hM.trans_le hMr
  have hR₀ : 0 < R := hr₀.trans_le hrhi
  have hGood := hL r ((le_max_right 1 L).trans hMr) hrG
  have hDamp : 1 - (r / R) ^ 2 ≤ 2 * η := by
    apply (sub_le_iff_le_add').mpr
    have hstep : 1 - r / R ≤ η := by
      rw [← div_self hR₀.ne', ← sub_div]
      apply (div_le_iff₀ hR₀).mpr
      have h := (div_le_iff₀ hηP).mp hrlo
      nlinarith [mul_le_mul_of_nonneg_left hrhi hη.le]
    nlinarith [sq_nonneg (1 - r / R)]
  have hRat : R / r ≤ 1 + η := (div_le_iff₀ hr₀).mpr (by
    have h := (div_le_iff₀ hηP).mp hrlo
    linarith)
  have hCnt' : N R / r ≤ 2 * (d + 1) := by
    rw [show N R / r = (N R / R) * (R / r) by field_simp]
    have hTwo : R / r ≤ 2 := hRat.trans (by linarith)
    exact (mul_le_mul hRcnt hTwo (by positivity) hd₁.le).trans_eq (mul_comm _ _)
  have hGap : |cartwrightDampedReciprocalSum points R - cartwrightDampedReciprocalSum points r| ≤ ε / 4 := by
    refine (abs_cartwrightDampedReciprocalSum_sub_le hLocal hr₀ hrhi).trans ?_
    change (N R / r) * (1 - (r / R) ^ 2) ≤ ε / 4
    have hNN : 0 ≤ 1 - (r / R) ^ 2 :=
      sub_nonneg.mpr (pow_le_one₀ (div_nonneg hr₀.le hR₀.le) ((div_le_one hR₀).mpr hrhi))
    exact (mul_le_mul hCnt' hDamp hNN (by linarith)).trans (by linarith [hεη])
  exact (dist_triangle _ (cartwrightDampedReciprocalSum points r) _).trans_lt (by
    simp only [Real.dist_eq] at hGood ⊢
    linarith)

private theorem tendsto_cartwrightNormalizedZeroSum_of_damped {points : Set ℝ} {a d : ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hCount : Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop (𝓝 d))
    (hT : Tendsto (cartwrightDampedReciprocalSum points) atTop (𝓝 a)) :
    Tendsto (cartwrightNormalizedZeroSum points) atTop (𝓝 0) := by
  have hd : 0 ≤ d := ge_of_tendsto hCount ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by positivity)
  let N := fun R => ((symmetricTruncation points R).card : ℝ)
  let A := cartwrightDampedReciprocalSum points
  let B := cartwrightNormalizedZeroSum points
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (d + 1))
  let k := 1 + δ
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hk : 1 < k := by dsimp [k]; linarith
  have hkP : 0 < k := zero_lt_one.trans hk
  let c := 1 - k⁻¹ ^ 2
  have hc : 0 < c := sub_pos.mpr (pow_lt_one₀ (inv_nonneg.mpr hkP.le) (inv_lt_one_of_one_lt₀ hk) (by decide))
  have hkε : (k - 1) * d ≤ ε / 4 := by
    have hE : δ * (4 * (d + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    change (1 + δ - 1) * d ≤ ε / 4
    nlinarith [mul_nonneg hδ.le hd]
  have hDil : Tendsto (fun R : ℝ => k * R) atTop atTop := tendsto_id.const_mul_atTop hkP
  have hDiff := (hT.comp hDil).sub hT
  rw [sub_self] at hDiff
  have hDiff' : Tendsto (fun R => |A (k * R) - A R| / c) atTop (𝓝 0) := by
    have hC := (hDiff.abs).div_const c
    rw [abs_zero, zero_div] at hC
    exact hC
  have hN' : Tendsto (fun R => (N (k * R) - N R) / R) atTop (𝓝 ((k - 1) * d)) := by
    have hC := ((hCount.comp hDil).const_mul k).sub hCount
    rw [sub_mul, one_mul]
    refine hC.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change k * (N (k * R) / (k * R)) - N R / R = (N (k * R) - N R) / R
    field_simp [hkP.ne', hR.ne']
  have h := hDiff'.add hN'
  rw [zero_add] at h
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)] with R hR hL
  have hRR : R ≤ k * R := le_mul_of_one_le_left hR.le hk.le
  have hRatio : R / (k * R) = k⁻¹ := by
    field_simp [hkP.ne', hR.ne']
  have hE := calc_cartwrightDampedReciprocalSum_sub hLocal hR hRR
  have hS := abs_cartwrightDampedReciprocalSum_shell_le hLocal hR hRR
  rw [hRatio] at hE hS
  let S := ∑ x ∈ (symmetricTruncation points (k * R)) \ (symmetricTruncation points R), (x⁻¹ - x / (k * R) ^ 2)
  change A (k * R) - A R = c * B R + S at hE
  change |S| ≤ ((N (k * R) - N R) / R) * c at hS
  have hBd : |B R| ≤ |A (k * R) - A R| / c + (N (k * R) - N R) / R := by
    apply (le_div_iff₀ hc).mpr _ |>.trans_eq ?_
    · exact |A (k * R) - A R| + ((N (k * R) - N R) / R) * c
    · have hE' : B R * c = (A (k * R) - A R) - S := by linarith
      calc
        |B R| * c = |B R * c| := by rw [abs_mul, abs_of_nonneg hc.le]
        _ = |(A (k * R) - A R) - S| := by rw [hE']
        _ ≤ |A (k * R) - A R| + |S| := abs_sub _ _
        _ ≤ _ := add_le_add_right hS _
    · rw [add_div, mul_div_cancel_right₀ _ hc.ne']
  rw [Real.dist_eq, sub_zero]
  exact hBd.trans_lt (by
    rw [Real.dist_eq] at hL
    linarith [(abs_lt.mp hL).2, hkε])

/-- Jensen's logarithmic difference quotient supplies the absolute count,
and the damped reciprocal sum supplies the signed correction. Thus the
real-zero symmetric reciprocal sum only needs the L¹ indicator input. -/
theorem tendsto_symmetricReciprocalSum_of_indicator {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (h₀ : f 0 ≠ 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) {σ : ℝ} {good : Set ℝ}
    (hReg : good ⊆ regularZeroRadii points) (hNear : hasNearbyGoodZeroRadii good)
    (hInd : Tendsto (fun R => Real.circleAverage
      (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R) (atTop ⊓ 𝓟 good) (𝓝 0)) :
    Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop
      (𝓝 (-(deriv f 0 / f 0).re)) := by
  have hCnt := tendsto_absoluteZeroCount_of_indicator hf h₀ hLocal hZeros hSimple hReg hNear hInd
  have hEvents : ∀ᶠ R in atTop ⊓ 𝓟 good, R ∈ regularZeroRadii points :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => hReg h)
  have hBC := tendsto_cartwrightBoundaryCoefficient_of_indicator_error hf σ
    (hEvents.mono fun _ h => h.1) hInd
  have hA : Tendsto (cartwrightDampedReciprocalSum points) (atTop ⊓ 𝓟 good)
      (𝓝 (-(deriv f 0 / f 0).re)) := by
    have hC := hBC.sub (tendsto_const_nhds (x := (deriv f 0 / f 0).re))
    rw [zero_sub] at hC
    refine hC.congr' ?_
    filter_upwards [hEvents] with R hR
    have h₁ := cartwright_logDeriv_eq_boundaryCoefficient hf h₀ hR.1 (hLocal R) hZeros hSimple hR.2
    rw [cartwrightDampedReciprocalSum_eq_sub, cartwrightNormalizedZeroSum]
    linarith
  have hFull := tendsto_cartwrightDampedReciprocalSum_of_nearby hLocal hNear hCnt hA
  have hB := tendsto_cartwrightNormalizedZeroSum_of_damped hLocal hCnt hFull
  have h := hFull.add hB
  rw [add_zero] at h
  exact h.congr fun R => by rw [cartwrightDampedReciprocalSum_eq_sub, sub_add_cancel]

/-- The exact real-zero Cartwright product in Proposition 2.8 follows
from the L¹ circle form of Levin's indicator asymptotic alone. -/
theorem realZeroCartwrightFactorization_of_indicator
    (hIndicator : RealZeroCartwrightIndicatorAsymptotics) : RealZeroCartwrightFactorization := by
  intro f points hf h₀ hReal hLocal hZeros hSimple
  obtain ⟨σ, good, hReg, hNear, hInd⟩ := hIndicator f points hf h₀ hReal hLocal hZeros hSimple
  exact symmetric_product_identity_of_reciprocal_sum hf h₀ hReal hLocal hZeros hSimple
    (tendsto_symmetricReciprocalSum_of_indicator hf.1 h₀ hLocal hZeros hSimple hReg hNear hInd)

end SineBetaMom

end
