/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Signatures
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The Jack branching weights

Equation (11) of arXiv:2011.10323v3, with `delta = 2 / beta`. Rising factorials
use Mathlib's Pochhammer polynomial. A square product with unit factors below
the diagonal is used to represent the source's triangular product.
-/

@[expose] public section

namespace CBetaE

/-- The rising factorial `(x)_n`. -/
noncomputable def rising (x : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval x

@[simp]
theorem rising_zero (x : ℝ) : rising x 0 = 1 := by
  simp only [rising, ascPochhammer_zero, Polynomial.eval_one]

theorem rising_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rising x n :=
  ascPochhammer_pos n x hx

/-- Agreement with the finite product used to define the source Pochhammer symbol. -/
theorem rising_eq_prod (x : ℝ) (n : ℕ) :
    rising x n = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp only [rising_zero, Finset.range_zero, Finset.prod_empty]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [rising, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

/-- One `(i,j)` factor: `a=lam_i`, `b=mu_i`, `c=mu_j`, `d=lam_(j+1)`, `s=j-i`. -/
noncomputable def branchFactor (delta : ℝ) (a b c d s : ℕ) : ℝ :=
  (rising ((b : ℝ) - c + delta * s + delta) (c - d) *
    rising ((a : ℝ) - c + delta * s + 1) (c - d)) /
  (rising ((b : ℝ) - c + delta * s + 1) (c - d) *
    rising ((a : ℝ) - c + delta * s + delta) (c - d))

theorem branchFactor_pos {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) : 0 < branchFactor delta a b c d s := by
  have ha' : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hb' : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  exact div_pos
    (mul_pos (rising_pos (add_pos_of_nonneg_of_pos (add_nonneg hb' hs) hd) _)
      (rising_pos (add_pos_of_nonneg_of_pos (add_nonneg ha' hs) zero_lt_one) _))
    (mul_pos (rising_pos (add_pos_of_nonneg_of_pos (add_nonneg hb' hs) zero_lt_one) _)
      (rising_pos (add_pos_of_nonneg_of_pos (add_nonneg ha' hs) hd) _))

/-- A fixed zero-length Pochhammer factor contributes one. -/
theorem branchFactor_eq_one_of_bottom_eq (delta : ℝ) (a b c s : ℕ) :
    branchFactor delta a b c c s = 1 := by
  simp only [branchFactor, Nat.sub_self, rising_zero, mul_one, div_self (one_ne_zero)]

/-- A fixed upper/lower entry pair contributes one; positivity justifies cancellation. -/
theorem branchFactor_eq_one_of_top_eq {delta : ℝ} (hd : 0 < delta)
    (b c d s : ℕ) (hc : c ≤ b) : branchFactor delta b b c d s = 1 := by
  have hb : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hc)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have h₁ := rising_pos (add_pos_of_nonneg_of_pos (add_nonneg hb hs) hd) (c - d)
  have h₂ := rising_pos (add_pos_of_nonneg_of_pos (add_nonneg hb hs) zero_lt_one) (c - d)
  unfold branchFactor
  rw [mul_comm (rising ((b : ℝ) - c + delta * s + delta) (c - d))]
  exact div_self (ne_of_gt (mul_pos h₂ h₁))

/-- The algebraic product in equation (11), with unit factors below the diagonal.
On interlacing signatures this is the Jack branching weight; the unrestricted
formula is also used in the padding lemmas. -/
noncomputable def branchingProduct {n : ℕ} (delta : ℝ)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i ≤ j then branchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
      (j.val - i.val) else 1

/-- The source branching weight on its domain of interlacing non-negative signatures. -/
noncomputable def branchingWeight {n : ℕ} (delta : ℝ) (_hd : 0 < delta)
    (mu : Signature n) (lam : Signature (n + 1)) (_hi : Interlaces mu.val lam.val) : ℝ :=
  branchingProduct delta mu.val lam.val

theorem branchingProduct_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {mu : Fin n → ℕ} {lam : Fin (n + 1) → ℕ}
    (hmu : Antitone mu) (hi : Interlaces mu lam) :
    0 < branchingProduct delta mu lam := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · exact branchFactor_pos hd ((hmu hij).trans (hi i).2) (hmu hij)
  · exact zero_lt_one

theorem branchingWeight_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (lam : Signature (n + 1)) (hi : Interlaces mu.val lam.val) :
    0 < branchingWeight delta hd mu lam hi :=
  branchingProduct_pos hd mu.property hi

/-- At Jack parameter one every valid factor equals one. -/
theorem branchFactor_one {a b c d s : ℕ} (ha : c ≤ a) (hb : c ≤ b) :
    branchFactor 1 a b c d s = 1 := by
  have ha' : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hb' : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have h₁ : 0 < rising ((b : ℝ) - c + s + 1) (c - d) :=
    rising_pos (add_pos_of_nonneg_of_pos (add_nonneg hb' (Nat.cast_nonneg s)) zero_lt_one) _
  have h₂ : 0 < rising ((a : ℝ) - c + s + 1) (c - d) :=
    rising_pos (add_pos_of_nonneg_of_pos (add_nonneg ha' (Nat.cast_nonneg s)) zero_lt_one) _
  simp only [branchFactor, one_mul]
  exact div_self (ne_of_gt (mul_pos h₁ h₂))

/-- The Schur specialisation has unit weight, as stated after equation (11). -/
theorem branchingProduct_one {n : ℕ} {mu : Fin n → ℕ} {lam : Fin (n + 1) → ℕ}
    (hmu : Antitone mu) (hi : Interlaces mu lam) : branchingProduct 1 mu lam = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  split_ifs with hij
  · exact branchFactor_one ((hmu hij).trans (hi i).2) (hmu hij)
  · rfl

/-- Adding a common leading fixed entry does not change the weight. -/
theorem branchingProduct_cons {n N : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hmu : ∀ i, mu i ≤ N) :
    branchingProduct delta (Fin.cons N mu : Fin (n + 1) → ℕ) (Fin.cons N lam : Fin (n + 2) → ℕ) = branchingProduct delta mu lam := by
  unfold branchingProduct
  rw [Fin.prod_univ_succ]
  have hfirst : (∏ j : Fin (n + 1),
      if (0 : Fin (n + 1)) ≤ j then
        branchFactor delta ((Fin.cons N lam : Fin (n + 2) → ℕ) (0 : Fin (n + 1)).castSucc)
          ((Fin.cons N mu : Fin (n + 1) → ℕ) 0) ((Fin.cons N mu : Fin (n + 1) → ℕ) j) ((Fin.cons N lam : Fin (n + 2) → ℕ) j.succ)
          (j.val - (0 : Fin (n + 1)).val) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp only [Fin.zero_le, ite_true, Fin.castSucc_zero, Fin.cons_zero]
    apply branchFactor_eq_one_of_top_eq hd
    refine Fin.cases (le_refl N) (fun i => hmu i) j
  rw [hfirst, one_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp only [(not_le_of_gt (Fin.succ_pos i)), ite_false, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.succ_le_succ_iff, Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ,
    Nat.add_sub_add_right]

/-- Adding a common trailing zero does not change the weight. -/
theorem branchingProduct_snoc {n : ℕ} (delta : ℝ)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) :
    branchingProduct delta (Fin.snoc mu 0 : Fin (n + 1) → ℕ) (Fin.snoc lam 0 : Fin (n + 2) → ℕ) = branchingProduct delta mu lam := by
  unfold branchingProduct
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1),
      if Fin.last n ≤ j then
        branchFactor delta ((Fin.snoc lam 0 : Fin (n + 2) → ℕ) (Fin.last n).castSucc)
          ((Fin.snoc mu 0 : Fin (n + 1) → ℕ) (Fin.last n)) ((Fin.snoc mu 0 : Fin (n + 1) → ℕ) j)
          ((Fin.snoc lam 0 : Fin (n + 2) → ℕ) j.succ) (j.val - (Fin.last n).val) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    split_ifs with hj
    · have he : j = Fin.last n := Fin.last_le_iff.mp hj
      subst j
      simp only [Fin.snoc_last, Fin.succ_last, branchFactor_eq_one_of_bottom_eq]
    · rfl
  rw [hlast, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.succ_last, branchFactor_eq_one_of_bottom_eq,
    ite_self, mul_one]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.castSucc_le_castSucc_iff, Fin.snoc_castSucc,
    Fin.succ_castSucc, Fin.val_castSucc]

end CBetaE

end
