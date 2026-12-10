module

public import CollisionNoncollision.Statements

/-! The pointwise Vandermonde bounds in §4. The factorial-density and
unit-scale identification remain separate from this algebraic step. -/

@[expose] public section

namespace CollisionNoncollision

theorem pair_vandermonde_le_linear {β x y : ℝ} (hβ : 1 ≤ β) (hxy : |x - y| ≤ 1) :
    |x - y| ^ β ≤ |x - y| := by
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy zero_le_one hβ)

theorem triple_vandermonde_le_diameter {β x y z : ℝ} (hβ : 0 < β) :
    |x - y| ^ β * |x - z| ^ β * |y - z| ^ β ≤ diameter3 x y z ^ (3 * β) := by
  let d := diameter3 x y z
  have hxy : |x - y| ≤ d := le_max_left _ _
  have hxz : |x - z| ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hyz : |y - z| ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0 ≤ d := (abs_nonneg _).trans hxy
  have hp (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ d) : t ^ β ≤ d ^ β :=
    Real.rpow_le_rpow ht hle hβ.le
  have hnonneg : 0 ≤ d ^ β := Real.rpow_nonneg hd _
  have hprod : |x - y| ^ β * |x - z| ^ β * |y - z| ^ β ≤ d ^ β * d ^ β * d ^ β := by
    exact mul_le_mul
      (mul_le_mul (hp _ (abs_nonneg _) hxy) (hp _ (abs_nonneg _) hxz)
        (Real.rpow_nonneg (abs_nonneg _) _) hnonneg)
      (hp _ (abs_nonneg _) hyz) (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg hnonneg hnonneg)
  apply hprod.trans_eq
  by_cases h0 : d = 0
  · change d ^ β * d ^ β * d ^ β = d ^ (3 * β)
    rw [h0, Real.zero_rpow hβ.ne', Real.zero_rpow (by positivity : (3 * β : ℝ) ≠ 0)]
    simp
  have hd' := lt_of_le_of_ne hd (Ne.symm h0)
  change d ^ β * d ^ β * d ^ β = d ^ (3 * β)
  rw [← Real.rpow_add hd', ← Real.rpow_add hd']
  congr 1
  ring

end CollisionNoncollision

end
