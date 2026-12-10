/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerRaiseFactors
public import CBetaE.PieriLowerRaiseProducts

/-! # The exact source ratio for an arbitrary lower-row increment -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The literal spectral product for raising one lower part. -/
noncomputable def branchingLowerRaiseNodeRatio {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) : ℝ :=
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  ∏ j : Fin n, if j < k then
    ((y j - y k + delta - 1) * (x j.castSucc - y k - delta)) /
      ((y j - y k) * (x j.castSucc - y k - 1))
  else if k < j then
    ((y k - x j.succ + delta) * (y k - y j + 1)) /
      ((y k - y j + delta) * (y k - x j.succ + 1))
  else ((y k - x k.succ + delta) * (x k.castSucc - y k - delta)) /
    ((y k - x k.succ + 1) * (x k.castSucc - y k - 1))

theorem branchingProduct_raise_lower_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin n) (hk : mu.CanRaise k)
    (hi : Interlaces mu.val top.val) (hi' : Interlaces (mu.raise k hk).val top.val) :
    branchingProduct delta (mu.raise k hk).val top.val =
      branchingProduct delta mu.val top.val * branchingLowerRaiseNodeRatio delta mu top k := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  let b : Fin n → ℝ := fun j =>
    ((y k - x j.succ + delta) * (y k - y j + 1)) /
      ((y k - y j + delta) * (y k - x j.succ + 1))
  let c : Fin n → ℝ := fun i =>
    ((y i - y k + delta - 1) * (x i.castSucc - y k - delta)) /
      ((y i - y k) * (x i.castSucc - y k - 1))
  let d : ℝ := ((y k - x k.succ + delta) * (x k.castSucc - y k - delta)) /
    ((y k - x k.succ + 1) * (x k.castSucc - y k - 1))
  have htop : mu.val k < top.val k.castSucc := by
    have h : mu.val k + 1 ≤ top.val k.castSucc := by
      simpa only [Signature.raise_val, ite_true] using (hi' k).2
    omega
  have hf (i j : Fin n) :
      (if i ≤ j then branchFactor delta (top.val i.castSucc) ((mu.raise k hk).val i)
        ((mu.raise k hk).val j) (top.val j.succ) (j.val - i.val) else 1) =
      (if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i)
        (mu.val j) (top.val j.succ) (j.val - i.val) else 1) *
      (if i = k then (if k < j then b j else 1) else 1) *
      (if j = k then (if i < k then c i else 1) else 1) *
      (if i = k then (if j = k then d else 1) else 1) := by
    by_cases hik : i = k
    · subst i
      by_cases hjk : j = k
      · subst j
        simp only [le_refl, ite_true, lt_self_iff_false, ite_false, Signature.raise_val,
          Nat.sub_self, mul_one]
        simpa only [d, x, y] using branchFactor_raise_diagonal_spectral hd mu top hi k htop
      · by_cases hkj : k < j
        · have hle := hkj.le
          simp only [hle, hkj, hjk, ite_true, ite_false, Signature.raise_val, Nat.add_zero, mul_one]
          simpa only [b, x, y] using branchFactor_raise_b_spectral hd mu top hi k j hle
        · have hle : ¬ k ≤ j := by
            intro h
            exact hjk (le_antisymm (le_of_not_gt hkj) h)
          simp only [hle, hkj, hjk, ite_false, lt_self_iff_false, ite_self, mul_one]
    · by_cases hjk : j = k
      · subst j
        by_cases hiklt : i < k
        · have hle := hiklt.le
          simp only [hle, hiklt, hik, ite_true, ite_false, Signature.raise_val, Nat.add_zero,
            mul_one]
          simpa only [c, x, y] using branchFactor_raise_c_spectral hd mu top hi i k hiklt
            (hk i hiklt) (lt_of_lt_of_le (hk i hiklt) (hi i).2)
        · have hle : ¬ i ≤ k := by
            intro h
            exact hik (le_antisymm h (le_of_not_gt hiklt))
          simp only [hle, hiklt, hik, ite_true, ite_false, mul_one]
      · simp only [hik, hjk, ite_false, Signature.raise_val, Nat.add_zero, mul_one]
  calc
    _ = branchingProduct delta mu.val top.val *
        ((∏ i : Fin n, ∏ j : Fin n, if i = k then (if j = k then d else 1) else 1) *
          (∏ i : Fin n, ∏ j : Fin n, if i = k then (if k < j then b j else 1) else 1) *
          (∏ i : Fin n, ∏ j : Fin n, if j = k then (if i < k then c i else 1) else 1)) := by
      unfold branchingProduct
      simp_rw [hf, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [prod_lowerRaise_diagonal, prod_lowerRaise_row, prod_lowerRaise_column,
        prod_lowerRaise_combined]
      rfl

end CBetaE

end
