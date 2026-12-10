module

public import SineBetaMom.CartwrightIndicator
import Mathlib.Data.Finset.CastCard

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- A good radius can be found just below every sufficiently large radius,
with any fixed relative tolerance. -/
def hasNearbyGoodZeroRadii (good : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, ∃ r ∈ good, R / (1 + η) ≤ r ∧ r ≤ R

private theorem reciprocalSum_sub_le_count_gap {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    |(∑ x ∈ symmetricTruncation points R, x⁻¹) - (∑ x ∈ symmetricTruncation points r, x⁻¹)| ≤
      ((symmetricTruncation points R).card : ℝ) / r - ((symmetricTruncation points r).card : ℝ) / r := by
  classical
  let s := symmetricTruncation points r
  let S := symmetricTruncation points R
  have hs : s ⊆ S := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := (mem_symmetricTruncation_of_finite (hLocal r)).mp hx
    exact (mem_symmetricTruncation_of_finite (hLocal R)).mpr ⟨hxS, hxA.trans_le hR⟩
  have hEq : (∑ x ∈ S \ s, x⁻¹) = (∑ x ∈ S, x⁻¹) - ∑ x ∈ s, x⁻¹ :=
    eq_sub_of_add_eq (Finset.sum_sdiff hs)
  change |(∑ x ∈ S, x⁻¹) - (∑ x ∈ s, x⁻¹)| ≤ (S.card : ℝ) / r - (s.card : ℝ) / r
  rw [← hEq, ← sub_div, ← Finset.cast_card_sdiff hs]
  calc
    _ ≤ ∑ x ∈ S \ s, |x⁻¹| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _x ∈ S \ s, r⁻¹ := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxS, hxs⟩ := Finset.mem_sdiff.mp hx
      have hX := (mem_symmetricTruncation_of_finite (hLocal R)).mp hxS
      have hxB : r ≤ |x| := not_lt.mp (fun h => hxs ((mem_symmetricTruncation_of_finite (hLocal r)).mpr ⟨hX.1, h⟩))
      rw [abs_inv]
      exact (inv_le_inv₀ (hr.trans_le hxB) hr).mpr hxB
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The absolute zero count controls the reciprocal terms between a good
radius and the full cutoff. A limiting linear absolute count makes the gap
vanish as the relative tolerance tends to zero. -/
theorem tendsto_symmetricReciprocalSum_of_nearby_good_radii {points : Set ℝ} {good : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {D a : ℝ}
    (hNearby : hasNearbyGoodZeroRadii good)
    (hCount : Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop (𝓝 D))
    (hLimit : Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) (atTop ⊓ 𝓟 good) (𝓝 a)) :
    Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop (𝓝 a) := by
  have hD : 0 ≤ D := ge_of_tendsto hCount ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by positivity)
  rw [Metric.tendsto_nhds] at hLimit hCount ⊢
  intro ε hε
  let η := min 1 (ε / (4 * (D + 3)))
  have hSum : 0 < D + 3 := by linarith
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hSum))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hηD : η * (D + 3) ≤ ε / 4 := by
    have hηε : η ≤ ε / (4 * (D + 3)) := min_le_right ..
    have h := (le_div_iff₀ (mul_pos (by norm_num) hSum)).mp hηε
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hCount η hη)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_inf_principal.mp (hLimit (ε / 2) (half_pos hε)))
  let T := max 1 (max M L)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  have hT_M : M ≤ T := (le_max_left M L).trans (le_max_right ..)
  have hT_L : L ≤ T := (le_max_right M L).trans (le_max_right ..)
  have hηPos : 0 < 1 + η := by positivity
  filter_upwards [hNearby η hη, eventually_ge_atTop ((1 + η) * T)] with R hRnear hRlarge
  obtain ⟨r, hrG, hrlo, hrhi⟩ := hRnear
  have hrt : T ≤ r := ((le_div_iff₀ hηPos).mpr (by linarith [hRlarge])).trans hrlo
  have hr₀ : 0 < r := hT.trans_le hrt
  have hR₀ : 0 < R := hr₀.trans_le hrhi
  have hRcnt := hM R (hT_M.trans (hrt.trans hrhi))
  have hrcnt := hM r (hT_M.trans hrt)
  rw [Real.dist_eq] at hRcnt hrcnt
  have hUp : ((symmetricTruncation points R).card : ℝ) ≤ (D + η) * R :=
    (div_le_iff₀ hR₀).mp (by linarith [(abs_lt.mp hRcnt).2])
  have hLo : (D - η) * r ≤ ((symmetricTruncation points r).card : ℝ) :=
    (le_div_iff₀ hr₀).mp (by linarith [(abs_lt.mp hrcnt).1])
  have hRatio : R / r ≤ 1 + η := (div_le_iff₀ hr₀).mpr (by
    have h := (div_le_iff₀ hηPos).mp hrlo
    linarith)
  have hC₁ : ((symmetricTruncation points R).card : ℝ) / r ≤ (D + η) * (1 + η) := by
    calc
      _ ≤ (D + η) * R / r := div_le_div_of_nonneg_right hUp hr₀.le
      _ = (D + η) * (R / r) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hC₂ : D - η ≤ ((symmetricTruncation points r).card : ℝ) / r := (le_div_iff₀ hr₀).mpr hLo
  have hGap : |(∑ x ∈ symmetricTruncation points R, x⁻¹) - (∑ x ∈ symmetricTruncation points r, x⁻¹)| ≤ ε / 4 := by
    refine (reciprocalSum_sub_le_count_gap hLocal hr₀ hrhi).trans ((sub_le_sub hC₁ hC₂).trans ?_)
    have hcalc : (D + η) * (1 + η) - (D - η) ≤ η * (D + 3) := by
      nlinarith [mul_le_mul_of_nonneg_left hη₁ hη.le]
    exact hcalc.trans hηD
  have hGood := hL r (hT_L.trans hrt) hrG
  exact (dist_triangle _ (∑ x ∈ symmetricTruncation points r, x⁻¹) _).trans_lt (by
    simp only [Real.dist_eq] at hGood ⊢
    linarith)

end SineBetaMom

end
