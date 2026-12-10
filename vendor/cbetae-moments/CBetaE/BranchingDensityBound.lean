/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingParameterComparison
public import CBetaE.ContinuousCoefficient

/-! # The bounded-density conclusion of Lemma 3.2 on weak interlacing rows -/

@[expose] public section

open scoped ENNReal

namespace CBetaE

theorem strictly_interlacing_lower_strictAnti {n : ℕ}
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) : StrictAnti y := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact (hi i.succ).2.trans (hi i.castSucc).1

namespace Continuous

                                                                            
                                                         
theorem branchingDensity_parameter_comparison_strict_ennreal {n : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    ENNReal.ofReal (Real.Gamma delta ^ n) * branchingDensity delta hd y z ≤
      ENNReal.ofReal (Real.Gamma delta' ^ n) * branchingDensity delta' hd' y z := by
  have hy := strictly_interlacing_lower_strictAnti hi
  have h := branchingDensity_parameter_comparison_strict hd hd' hdd hy hi hy1 hz0
  rw [branchingDensity_toReal_eq_limit hd hy hi, branchingDensity_toReal_eq_limit hd' hy hi] at h
  rw [branchingDensity_eq_ofReal_limit hd hy hi, branchingDensity_eq_ofReal_limit hd' hy hi,
    ← ENNReal.ofReal_mul (pow_pos (Real.Gamma_pos_of_pos hd) n).le,
    ← ENNReal.ofReal_mul (pow_pos (Real.Gamma_pos_of_pos hd') n).le]
  exact ENNReal.ofReal_le_ofReal h

theorem branchingDensity_eq_zero_of_cross_eq {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (hd1 : 1 < delta) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (j : Fin n) (hij : z i = y j) : branchingDensity delta hd y z = 0 := by
  have hc : (∏ a : Fin (n + 1), ∏ b : Fin n,
      (ENNReal.ofReal |z a - y b|) ^ (delta - 1)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hij, sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by linarith)]
  simp only [branchingDensity, hc, mul_zero, zero_mul]

                                                                           
                                                                              
theorem branchingDensity_le_gamma_inv {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (hd1 : 1 ≤ delta) {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : Interlaces y z) (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    branchingDensity delta hd y z ≤ ENNReal.ofReal ((Real.Gamma delta ^ n)⁻¹) := by
  classical
  rcases hd1.eq_or_lt with he | he
  · subst delta
    simp only [branchingDensity_one, Real.Gamma_one, one_pow, inv_one, ENNReal.ofReal_one, le_refl]
  · by_cases hs : ∀ i, z i.succ < y i ∧ y i < z i.castSucc
    · have hy := strictly_interlacing_lower_strictAnti hs
      have hc := branchingDensity_parameter_comparison_strict hd (by norm_num) hd1 hy hs hy1 hz0
      simp only [branchingDensity_one, Real.Gamma_one, one_pow, ENNReal.toReal_one, one_mul] at hc
      rw [branchingDensity_eq_ofReal_limit hd hy hs]
      apply ENNReal.ofReal_le_ofReal
      have hG : 0 < Real.Gamma delta ^ n := pow_pos (Real.Gamma_pos_of_pos hd) n
      rw [branchingDensity_toReal_eq_limit hd hy hs] at hc
      have hc' : branchingLimitProduct delta y z * Real.Gamma delta ^ n ≤ 1 := by
        simpa only [mul_comm] using hc
      simpa only [one_div] using (le_div_iff₀ hG).mpr hc'
    · push Not at hs
      obtain ⟨j, hj⟩ := hs
      have heq : z j.succ = y j ∨ z j.castSucc = y j := by
        by_cases h : z j.succ < y j
        · exact Or.inr (le_antisymm (hj h) (hi j).2)
        · exact Or.inl (le_antisymm (hi j).1 (not_lt.mp h))
      rcases heq with hl | hr
      · rw [branchingDensity_eq_zero_of_cross_eq hd he y z j.succ j hl]
        exact bot_le
      · rw [branchingDensity_eq_zero_of_cross_eq hd he y z j.castSucc j hr]
        exact bot_le

end Continuous
end CBetaE

end
