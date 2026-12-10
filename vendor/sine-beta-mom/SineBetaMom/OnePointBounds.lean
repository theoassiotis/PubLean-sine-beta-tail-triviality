module

public import SineBetaMom.MomentIdentity
import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Lemma 2.6 bounds the anchored one-point moment uniformly from below at
positive ranks, using the positive finite normalizers to include the initial ranks. -/
theorem exists_onePointMoment_lower_bound (hOnePoint : lemma2_6) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      c * (N : ℝ) ^ (2 * δ ^ (2 : ℕ) / β) ≤ onePointMoment β δ N := by
  let a (N : ℕ) : ℝ := onePointMoment β δ N / (N : ℝ) ^ (2 * δ ^ (2 : ℕ) / β)
  have hlimit : 0 < onePointConstant β δ := Real.exp_pos _
  have ht : Tendsto a atTop (𝓝 (onePointConstant β δ)) := hOnePoint β δ hβ hδ
  obtain ⟨A, hA⟩ := (ht.inv₀ hlimit.ne').bddAbove_range
  let B := max 1 A
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro N hN
  have hp : 0 < (N : ℝ) ^ (2 * δ ^ (2 : ℕ) / β) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hm : 0 < onePointMoment β δ N := by
    rw [onePointMoment_eq_normalizerRatio hβ.le]
    exact div_pos (jacobiZ_pos hβ.le hδ N) (circularZ_pos hβ.le N)
  have ha : 0 < a N := div_pos hm hp
  have hinv : (a N)⁻¹ ≤ B :=
    (hA (mem_range_self N)).trans (le_max_right _ _)
  have hc : B⁻¹ ≤ a N := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) hinv
  exact (le_div_iff₀ hp).mp hc

end SineBetaMom

end
