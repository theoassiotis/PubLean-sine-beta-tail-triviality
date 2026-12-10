module

public import SineBetaMom.CJHorizontalPathAbel
public import SineBetaMom.CJHorizontalPathPowerSum
public import SineBetaMom.CJVerticalPathProposition34

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

noncomputable def cjHorizontalMeshBase {N : ℕ} (j : Fin N) : ℝ :=
  ((N - j.val : ℕ) : ℝ) / (N : ℝ)

theorem cjHorizontalMeshBase_pos {N : ℕ} (hN : 0 < N) (j : Fin N) :
    0 < cjHorizontalMeshBase j :=
  div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)) (Nat.cast_pos.mpr hN)

theorem cjHorizontalMeshBase_le_one {N : ℕ} (hN : 0 < N) (j : Fin N) :
    cjHorizontalMeshBase j ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr hN)).mpr
  exact_mod_cast Nat.sub_le N j.val

theorem cjHorizontalMeshBase_eq_source {n : ℕ} (j : Fin (n + 1)) :
    cjHorizontalMeshBase j = cjVerticalSourceBase n j.val := by
  unfold cjHorizontalMeshBase cjVerticalSourceBase
  rw [Nat.cast_sub j.isLt.le]
  field_simp

/-- A global weighted-variance estimate. The only exponent gap needed is
positive: p may be chosen below min(1,2(q−t)). -/
theorem cjHorizontal_weighted_variance_le {N : ℕ} (hN : 0 < N)
    {p q t K C : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hGap : p ≤ 2 * (q - t))
    (hC : 0 ≤ C) (c v : Fin N → ℝ)
    (hv₀ : ∀ j, 0 ≤ v j)
    (hv : ∀ j, v j ≤ C / ((N - j.val : ℕ) : ℝ))
    (hc : ∀ j, c j ^ (2 : ℕ) ≤ 4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * q)) :
    (∑ j, (c j / cjHorizontalMeshBase j ^ t) ^ (2 : ℕ) * v j) ≤
      4 * K ^ (2 : ℕ) * C / p := by
  have hTerm (j : Fin N) : (c j / cjHorizontalMeshBase j ^ t) ^ (2 : ℕ) * v j ≤
      (4 * K ^ (2 : ℕ) * C) *
        (cjHorizontalMeshBase j ^ p / ((N - j.val : ℕ) : ℝ)) := by
    let b := cjHorizontalMeshBase j
    have hb : 0 < b := cjHorizontalMeshBase_pos hN j
    have hb₁ : b ≤ 1 := cjHorizontalMeshBase_le_one hN j
    have hPow : (b ^ t) ^ (2 : ℕ) = b ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      congr 1
      ring
    have hRatio : b ^ (2 * q) / b ^ (2 * t) = b ^ (2 * (q - t)) := by
      rw [← Real.rpow_sub hb]
      congr 1
      ring
    have hScaled : (c j / b ^ t) ^ (2 : ℕ) ≤ 4 * K ^ (2 : ℕ) * b ^ p := by
      rw [div_pow, hPow]
      calc
        _ ≤ (4 * K ^ (2 : ℕ) * b ^ (2 * q)) / b ^ (2 * t) :=
          div_le_div_of_nonneg_right (hc j) (Real.rpow_nonneg hb.le _)
        _ = 4 * K ^ (2 : ℕ) * b ^ (2 * (q - t)) := by rw [mul_div_assoc, hRatio]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hb hb₁ hGap) (by positivity)
    calc
      _ ≤ (4 * K ^ (2 : ℕ) * b ^ p) * (C / ((N - j.val : ℕ) : ℝ)) :=
        mul_le_mul hScaled (hv j) (hv₀ j) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j, (4 * K ^ (2 : ℕ) * C) *
        (cjHorizontalMeshBase j ^ p / ((N - j.val : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun j _ => hTerm j
    _ = (4 * K ^ (2 : ℕ) * C) *
        ∑ j, cjHorizontalMeshBase j ^ p / ((N - j.val : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (4 * K ^ (2 : ℕ) * C) * (1 / p) :=
      mul_le_mul_of_nonneg_left (cjHorizontal_mesh_power_harmonic_le hp hp₁ hN) (by positivity)
    _ = _ := by ring

end SineBetaMom

end
