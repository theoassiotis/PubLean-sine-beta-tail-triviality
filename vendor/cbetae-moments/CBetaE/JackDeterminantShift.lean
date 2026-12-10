/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackZeroStability

/-! # Adding a full-height rectangle to the source Jack polynomial -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

/-- Add c complete columns to a signature. -/
def addConst {n : ℕ} (mu : Signature n) (c : ℕ) : Signature n :=
  ⟨fun i => mu.val i + c, fun _ _ h => Nat.add_le_add_right (mu.property h) c⟩

end Signature

namespace GTPattern

def addConst {n : ℕ} (a : GTPattern n) (c : ℕ) : GTPattern n where
  row r hr i := a.row r hr i + c
  interlaces r hr i := ⟨Nat.add_le_add_right (a.interlaces r hr i).1 c,
    Nat.add_le_add_right (a.interlaces r hr i).2 c⟩

def subConst {n : ℕ} (a : GTPattern n) (c : ℕ) : GTPattern n where
  row r hr i := a.row r hr i - c
  interlaces r hr i := ⟨Nat.sub_le_sub_right (a.interlaces r hr i).1 c,
    Nat.sub_le_sub_right (a.interlaces r hr i).2 c⟩

theorem rowSum_addConst {n : ℕ} (a : GTPattern n) (c r : ℕ) (hr : r ≤ n) :
    rowSum ((a.addConst c).row r hr) = rowSum (a.row r hr) + r * c := by
  simp only [rowSum, addConst, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem rowIncrement_addConst {n : ℕ} (a : GTPattern n) (c : ℕ) (i : Fin n) :
    (a.addConst c).rowIncrement i = a.rowIncrement i + c := by
  unfold rowIncrement
  rw [rowSum_addConst, rowSum_addConst]
  rw [Nat.add_mul, Nat.one_mul]
  have h := a.rowSum_le_succ i.val i.isLt
  omega

end GTPattern

namespace FixedTopPattern

def addConst {n : ℕ} {top : Signature n} (a : FixedTopPattern top) (c : ℕ) :
    FixedTopPattern (top.addConst c) where
  toGTPattern := a.toGTPattern.addConst c
  top_eq := by funext i; exact congrArg (fun x => x + c) (congrFun a.top_eq i)

/-- Interlacing with a shifted top bounds every lower entry below by c. -/
theorem le_row_of_shifted_top {n : ℕ} {top : Signature n} (c : ℕ)
    (a : FixedTopPattern (top.addConst c)) (r : ℕ) (hr : r ≤ n) (i : Fin r) : c ≤ a.row r hr i := by
  have h := a.top_tail_le_entry r hr i
  change top.val ⟨i.val + (n - r), by omega⟩ + c ≤ a.row r hr i at h
  omega

def subShift {n : ℕ} {top : Signature n} (c : ℕ) (a : FixedTopPattern (top.addConst c)) :
    FixedTopPattern top where
  toGTPattern := a.toGTPattern.subConst c
  top_eq := by
    funext i
    change a.row n le_rfl i - c = top.val i
    rw [a.top_eq]
    exact Nat.add_sub_cancel _ _

end FixedTopPattern

/-- All shifted-top patterns, including all lower rows, are obtained by this translation. -/
def fixedTopAddConstEquiv {n : ℕ} (top : Signature n) (c : ℕ) :
    FixedTopPattern top ≃ FixedTopPattern (top.addConst c) where
  toFun a := a.addConst c
  invFun := FixedTopPattern.subShift c
  left_inv a := by
    apply FixedTopPattern.ext
    intro r hr i
    exact Nat.add_sub_cancel _ _
  right_inv a := by
    apply FixedTopPattern.ext
    intro r hr i
    exact Nat.sub_add_cancel (a.le_row_of_shifted_top c r hr i)

/-- Every Pochhammer factor is unchanged by a common translation. -/
theorem branchFactor_addConst (delta : ℝ) (a b c d s t : ℕ) :
    branchFactor delta (a + t) (b + t) (c + t) (d + t) s = branchFactor delta a b c d s := by
  unfold branchFactor
  simp only [Nat.cast_add, add_sub_add_right_eq_sub, Nat.add_sub_add_right]

theorem branchingProduct_addConst {n : ℕ} (delta : ℝ) (mu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) (c : ℕ) :
    branchingProduct delta (fun i => mu i + c) (fun i => lam i + c) = branchingProduct delta mu lam := by
  unfold branchingProduct
  simp only [branchFactor_addConst]

theorem GTPattern.weight_addConst {n : ℕ} (a : GTPattern n) (delta : ℝ) (c : ℕ) :
    (a.addConst c).weight delta = a.weight delta := by
  unfold GTPattern.weight GTPattern.edgeWeight GTPattern.addConst
  simp only [branchingProduct_addConst]

theorem jackPolynomialTerm_addConst {n : ℕ} (a : GTPattern n) (delta : ℝ) (c : ℕ) :
    jackPolynomialTerm (a.addConst c) delta =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) ^ c * jackPolynomialTerm a delta := by
  unfold jackPolynomialTerm
  simp only [GTPattern.weight_addConst, GTPattern.rowIncrement_addConst, pow_add,
    Finset.prod_mul_distrib, Finset.prod_pow]
  ring

/-- The determinant-shift identity, for every rank and positive Jack parameter. -/
theorem jackPolynomial_addConst {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) (c : ℕ) :
    jackPolynomial delta hd (top.addConst c) =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) ^ c * jackPolynomial delta hd top := by
  unfold jackPolynomial
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (fixedTopAddConstEquiv top c)
  intro a
  exact (jackPolynomialTerm_addConst a.toGTPattern delta c).symm

/-- The full-height case of elementary Pieri, with coefficient one. -/
theorem jackPolynomial_pieri_fullHeight {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) * jackPolynomial delta hd top =
      jackPolynomial delta hd (top.addConst 1) := by
  rw [jackPolynomial_addConst, pow_one]

end CBetaE

end
