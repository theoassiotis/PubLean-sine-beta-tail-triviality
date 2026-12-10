/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedElementaryDeterminant

/-! # Signature-grid support of the shifted determinant coefficients

An invalid simultaneous decrement produces either a zero last row or two
proportional adjacent rows in the actual evaluated determinant. This is
the cutoff mechanism of Knop--Sahi, q-alg/9610017v1, Lemma 4.3.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

def CanLowerSet {n : ℕ} (top : Signature n) (s : Finset (Fin n)) : Prop :=
  (∀ i ∈ s, 0 < top.val i) ∧ Antitone (fun i => top.val i - if i ∈ s then 1 else 0)

def lowerSet {n : ℕ} (top : Signature n) (s : Finset (Fin n)) (hs : top.CanLowerSet s) : Signature n :=
  ⟨fun i => top.val i - if i ∈ s then 1 else 0, hs.2⟩

theorem canLowerSet_of_local {n : ℕ} (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hlast : Fin.last n ∈ s → 0 < top.val (Fin.last n))
    (hadj : ∀ i : Fin n, i.castSucc ∈ s → i.succ ∉ s → top.val i.succ < top.val i.castSucc) :
    top.CanLowerSet s := by
  let f : Fin (n + 1) → ℤ := fun i => (top.val i : ℤ) - if i ∈ s then 1 else 0
  have ha : Antitone f := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have ho := top.property (Fin.castSucc_le_succ i)
    change (top.val i.succ : ℤ) - (if i.succ ∈ s then 1 else 0) ≤
      (top.val i.castSucc : ℤ) - (if i.castSucc ∈ s then 1 else 0)
    by_cases hi : i.castSucc ∈ s
    · by_cases hj : i.succ ∈ s
      · simp only [hi, hj, ite_true]
        omega
      · have hg := hadj i hi hj
        simp only [hi, hj, ite_true, ite_false]
        omega
    · by_cases hj : i.succ ∈ s <;> simp only [hi, hj, ite_true, ite_false] <;> omega
  have hlastf : 0 ≤ f (Fin.last n) := by
    dsimp only [f]
    by_cases h : Fin.last n ∈ s
    · have := hlast h
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h, sub_zero]
      exact Nat.cast_nonneg _
  have hpos (i : Fin (n + 1)) (hi : i ∈ s) : 0 < top.val i := by
    have hn := hlastf.trans (ha (Fin.le_last i))
    change 0 ≤ (top.val i : ℤ) - (if i ∈ s then 1 else 0) at hn
    rw [ite_eq_left hi] at hn
    omega
  refine ⟨hpos, ?_⟩
  have he (i : Fin (n + 1)) : ((top.val i - if i ∈ s then 1 else 0 : ℕ) : ℤ) = f i := by
    by_cases hi : i ∈ s
    · have hp := hpos i hi
      simp only [hi, ite_true, Nat.cast_sub (by omega : 1 ≤ top.val i), Nat.cast_one, f]
    · simp only [hi, ite_false, Nat.sub_zero, sub_zero, f]
  intro i j hij
  have h := ha hij
  rw [← he, ← he] at h
  exact_mod_cast h

theorem lowerSet_obstruction {n : ℕ} (top : Signature (n + 1)) (s : Finset (Fin (n + 1)))
    (hs : ¬ top.CanLowerSet s) :
    (Fin.last n ∈ s ∧ top.val (Fin.last n) = 0) ∨
      ∃ i : Fin n, i.castSucc ∈ s ∧ i.succ ∉ s ∧ top.val i.castSucc = top.val i.succ := by
  by_cases hlast : Fin.last n ∈ s ∧ top.val (Fin.last n) = 0
  · exact Or.inl hlast
  · right
    by_contra hn
    apply hs
    apply canLowerSet_of_local top s
    · intro hi
      by_contra hp
      exact hlast ⟨hi, by omega⟩
    · intro i hi hj
      have ho := top.property (Fin.castSucc_le_succ i)
      by_contra hg
      exact hn ⟨i, hi, hj, by omega⟩

end Signature

theorem eval_shiftedRowKernel {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) (x : Fin n → ℝ) (i j : Fin n) :
    MvPolynomial.eval x (shiftedRowKernel delta s i j) =
      if i ∈ s then x i ^ (n - 1 - j.val + 1) else (x i + delta) ^ (n - 1 - j.val) := by
  by_cases hi : i ∈ s <;>
    simp only [shiftedRowKernel, Matrix.of_apply, hi, ite_true, ite_false, map_pow, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Unsupported decrements vanish as literal determinants, with no positivity
or genericity assumption on the real parameter. -/
theorem shiftedCoefficientPolynomial_eq_zero_of_not_canLowerSet {n : ℕ} (delta : ℝ)
    (top : Signature n) (s : Finset (Fin n)) (hs : ¬ top.CanLowerSet s) :
    MvPolynomial.eval (signatureSpectralNode delta top) (shiftedCoefficientPolynomial delta s) = 0 := by
  cases n with
  | zero =>
    exact False.elim (hs ⟨fun i _ => Fin.elim0 i, fun i => Fin.elim0 i⟩)
  | succ n =>
    let x := signatureSpectralNode delta top
    let M := (shiftedRowKernel delta s).map (MvPolynomial.eval x)
    have hm (i j : Fin (n + 1)) : M i j =
        if i ∈ s then x i ^ (n + 1 - 1 - j.val + 1) else (x i + delta) ^ (n + 1 - 1 - j.val) :=
      eval_shiftedRowKernel delta s x i j
    rw [shiftedCoefficientPolynomial, RingHom.map_det]
    change M.det = 0
    rcases top.lowerSet_obstruction s hs with hlast | ⟨i, hi, hj, he⟩
    · apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
      intro j
      have hx : x (Fin.last n) = 0 := by
        simp only [x, signatureSpectralNode, Fin.val_last, hlast.2, Nat.cast_zero, Nat.add_sub_cancel,
          Nat.sub_self, mul_zero, add_zero]
      rw [hm, ite_eq_left hlast.1, hx, pow_succ, mul_zero]
    · have hx : x i.castSucc = x i.succ + delta := by
        dsimp only [x]
        rw [signatureSpectralNode_affine, signatureSpectralNode_affine, he]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      have hrow : M i.castSucc = x i.castSucc • M i.succ := by
        funext j
        change M i.castSucc j = x i.castSucc * M i.succ j
        rw [hm, hm, ite_eq_left hi, ite_eq_right hj]
        rw [← hx, pow_succ]
        ring
      have hupdate : M = M.updateRow i.castSucc (x i.castSucc • M i.succ) := by
        rw [← hrow, Matrix.updateRow_eq_self]
      calc
        M.det = (M.updateRow i.castSucc (x i.castSucc • M i.succ)).det := congrArg Matrix.det hupdate
        _ = 0 := by
          rw [Matrix.det_updateRow_smul,
            Matrix.det_updateRow_eq_zero (ne_of_gt (show i.castSucc < i.succ from Fin.castSucc_lt_succ)), mul_zero]

end CBetaE

end
