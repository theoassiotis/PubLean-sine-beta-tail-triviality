/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingDensityLimit

/-! # The unnormalised continuous branching base lies in (0,1] -/

@[expose] public section

namespace CBetaE

/-- Shift the upper-row product by one index, retaining its final gap. -/
theorem interlacing_gap_product_shift {n : ℕ} (y : Fin n → ℝ)
    (z : Fin (n + 1) → ℝ) (i : Fin n) :
    (∏ j : Fin n, if i ≤ j then y i - z j.succ else 1) =
      (∏ j : Fin n, if i < j then y i - z j.castSucc else 1) * (y i - z (Fin.last n)) := by
  let f : Fin (n + 1) → ℝ := fun j => if i.castSucc < j then y i - z j else 1
  have hs := Fin.prod_univ_succ f
  have hl := Fin.prod_univ_castSucc f
  simp only [f, not_lt_zero, ite_false, one_mul, Fin.castSucc_lt_succ_iff] at hs
  simp only [f, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true] at hl
  exact hs.symm.trans hl

/-- The first row of numerator gaps is bounded by the corresponding lower-row
Vandermonde factors; all coordinates lie in the unit interval. -/
theorem interlacing_gap_product_le {n : ℕ} {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) (i : Fin n) :
    (∏ j : Fin n, if i ≤ j then y i - z j.succ else 1) ≤
      ∏ j : Fin n, if i < j then y i - y j else 1 := by
  have hz := strictly_interlacing_upper_strictAnti hi
  have hgap (j : Fin n) (hij : i < j) : 0 ≤ y i - z j.castSucc := by
    have hle : i.succ ≤ j.castSucc := by simpa using hij
    exact sub_nonneg.mpr ((hz.antitone hle).trans (hi i).1.le)
  have hprod : (∏ j : Fin n, if i < j then y i - z j.castSucc else 1) ≤
      ∏ j : Fin n, if i < j then y i - y j else 1 := by
    apply Finset.prod_le_prod₀
    · intro j _; split_ifs with h; exact hgap j h; exact zero_le_one
    · intro j _; split_ifs with h
      · exact sub_le_sub_left (hi j).2.le _
      · exact le_refl _
  rw [interlacing_gap_product_shift]
  have ha : 0 ≤ ∏ j : Fin n, if i < j then y i - z j.castSucc else 1 := by
    apply Finset.prod_nonneg
    intro j _; split_ifs with h; exact hgap j h; exact zero_le_one
  have hlast : y i - z (Fin.last n) ≤ 1 := by linarith [hy1 i, hz0 (Fin.last n)]
  exact (mul_le_of_le_one_right ha hlast).trans hprod

/-- The base whose (delta-1)-st power occurs in Lemma 3.2 is at most one.
The strict domain avoids undefined collision quotients in the printed formula. -/
theorem branchingLimitProduct_two_le_one {n : ℕ} {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ}
    (hy : StrictAnti y) (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hy1 : ∀ i, y i ≤ 1) (hz0 : ∀ i, 0 ≤ z i) :
    branchingLimitProduct 2 y z ≤ 1 := by
  let A (i j : Fin n) := if i ≤ j then y i - z j.succ else 1
  let D (i j : Fin n) := if i < j then y i - y j else 1
  let R (i j : Fin n) := if i ≤ j then (z i.castSucc - y j) / (z i.castSucc - z j.succ) else 1
  have hfactor (i j : Fin n) : branchingLimitFactor 2 y z i j = A i j / D i j * R i j := by
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j; norm_num [branchingLimitFactor, A, D, R, Real.Gamma_two]
      · have hlt : i < j := lt_of_le_of_ne hij he
        norm_num [branchingLimitFactor, A, D, R, hij, he, hlt]
    · have hlt : ¬ i < j := fun h => hij h.le
      simp [branchingLimitFactor, A, D, R, hij, hlt]
  have hD (i j : Fin n) : 0 < D i j := by
    dsimp [D]; split_ifs with h; exact sub_pos.mpr (hy h); exact zero_lt_one
  have hA (i j : Fin n) : 0 ≤ A i j := by
    dsimp [A]; split_ifs with h
    · exact sub_nonneg.mpr ((hi j).1.le.trans (hy.antitone h))
    · exact zero_le_one
  have hAD : (∏ i : Fin n, ∏ j : Fin n, A i j) / (∏ i : Fin n, ∏ j : Fin n, D i j) ≤ 1 := by
    apply (div_le_one (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hD i j)).mpr
    apply Finset.prod_le_prod₀
    · intro i _; exact Finset.prod_nonneg fun j _ => hA i j
    · intro i _; exact interlacing_gap_product_le hi hy1 hz0 i
  have hR (i j : Fin n) : 0 ≤ R i j ∧ R i j ≤ 1 := by
    dsimp [R]; split_ifs with h
    · have hnum : 0 ≤ z i.castSucc - y j := sub_nonneg.mpr ((hy.antitone h).trans (hi i).2.le)
      have hden : 0 < z i.castSucc - z j.succ :=
        sub_pos.mpr (((hi j).1.trans_le (hy.antitone h)).trans (hi i).2)
      exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (sub_le_sub_left (hi j).1.le _)⟩
    · exact ⟨zero_le_one, le_refl _⟩
  have hRp : 0 ≤ ∏ i : Fin n, ∏ j : Fin n, R i j :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (hR i j).1
  have hR1 : (∏ i : Fin n, ∏ j : Fin n, R i j) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun j _ => (hR i j).1)
      (fun i _ => Finset.prod_le_one₀ (fun j _ => (hR i j).1) (fun j _ => (hR i j).2))
  simp only [branchingLimitProduct, hfactor, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  exact (mul_le_mul_of_nonneg_right hAD hRp).trans (by simpa using hR1)

end CBetaE

end
