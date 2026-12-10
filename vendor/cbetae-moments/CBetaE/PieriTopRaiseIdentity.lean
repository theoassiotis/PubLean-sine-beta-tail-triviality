/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopRaiseFactors
public import CBetaE.PieriTopRaiseProducts

/-! # The exact spectral ratio for an arbitrary top-row increment

This matches the full source branching product, at every valid addable index,
to an explicit spectral-node expression. Both source rows may have collisions.
The theorem does not assume Jack symmetry or a multiplication rule.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The spectral product for raising a top part. All factors are explicit. -/
noncomputable def branchingTopRaiseNodeRatio {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1)) : ℝ :=
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  ∏ j : Fin n, ((x k - y j) / (x k - y j + 1 - delta)) *
    if k ≤ j.castSucc then (x k - x j.succ + 1 - delta) / (x k - x j.succ)
    else (x k - x j.castSucc + 1) / (x k - x j.castSucc + delta)

/-- Raising any admissible top entry in the literal source product gives the
spectral product above. Interlacing of both endpoints is the exact domain. -/
theorem branchingProduct_raise_top_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1))
    (hk : top.CanRaise k) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces mu.val (top.raise k hk).val) :
    branchingProduct delta mu.val (top.raise k hk).val =
      branchingProduct delta mu.val top.val * branchingTopRaiseNodeRatio delta mu top k := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  let a : Fin n → ℝ := fun j =>
    ((x k - x j.succ + 1 - delta) * (x k - y j)) /
      ((x k - y j + 1 - delta) * (x k - x j.succ))
  let d : Fin n → ℝ := fun i =>
    ((y i - x k) * (x i.castSucc - x k - 1)) /
      ((y i - x k + delta - 1) * (x i.castSucc - x k - delta))
  have hf (i j : Fin n) :
      (if i ≤ j then branchFactor delta ((top.raise k hk).val i.castSucc) (mu.val i)
        (mu.val j) ((top.raise k hk).val j.succ) (j.val - i.val) else 1) =
      (if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i)
        (mu.val j) (top.val j.succ) (j.val - i.val) else 1) *
      (if i ≤ j then (if i.castSucc = k then a j else 1) *
        (if j.succ = k then d i else 1) else 1) := by
    by_cases hij : i ≤ j
    · simp only [hij, ite_true]
      by_cases hia : i.castSucc = k
      · have hjd : j.succ ≠ k := by
          intro he
          have heval := congrArg Fin.val (hia.trans he.symm)
          simp only [Fin.val_castSucc, Fin.val_succ] at heval
          have hval : i.val ≤ j.val := hij
          omega
        simp only [Signature.raise_val, hia, hjd, ite_true, ite_false, Nat.add_zero, mul_one]
        simpa only [a, x, y, ← hia] using branchFactor_raise_a_spectral hd mu top hi i j hij
      · by_cases hjd : j.succ = k
        · have hdc : top.val j.succ < mu.val j := by
            have h : top.val k + 1 ≤ mu.val j := by
              simpa only [Signature.raise_val, hjd, ite_true] using (hi' j).1
            rw [hjd]
            omega
          simp only [Signature.raise_val, hia, hjd, ite_true, ite_false, Nat.add_zero, one_mul]
          simpa only [d, x, y, ← hjd] using branchFactor_raise_d_spectral hd mu top hi i j hij hdc
        · simp only [Signature.raise_val, hia, hjd, ite_false, Nat.add_zero, mul_one]
    · simp only [hij, ite_false, mul_one]
  have hp :
      (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
        (if i.castSucc = k then a j else 1) * (if j.succ = k then d i else 1) else 1) =
      branchingTopRaiseNodeRatio delta mu top k := by
    rw [prod_topRaise_row_column]
    unfold branchingTopRaiseNodeRatio
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : k ≤ j.castSucc
    · simp only [hj, ite_true]
      dsimp only [a, x, y]
      rw [div_mul_div_comm]
      congr 1
      ring
    · simp only [hj, ite_false]
      dsimp only [d, x, y]
      rw [div_mul_div_comm]
      congr 1 <;> ring
  calc
    _ = ∏ i : Fin n, ∏ j : Fin n,
        (if i ≤ j then branchFactor delta (top.val i.castSucc) (mu.val i)
          (mu.val j) (top.val j.succ) (j.val - i.val) else 1) *
        (if i ≤ j then (if i.castSucc = k then a j else 1) *
          (if j.succ = k then d i else 1) else 1) := by
      unfold branchingProduct
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      exact hf i j
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib]
      rw [hp]
      rfl

/-- The same identity for the actual source branching weight, in ratio form. -/
theorem branchingWeight_raise_top_ratio {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1))
    (hk : top.CanRaise k) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces mu.val (top.raise k hk).val) :
    branchingWeight delta hd mu (top.raise k hk) hi' / branchingWeight delta hd mu top hi =
      branchingTopRaiseNodeRatio delta mu top k := by
  unfold branchingWeight
  rw [branchingProduct_raise_top_spectral hd mu top k hk hi hi']
  exact mul_div_cancel_left₀ _ (branchingProduct_pos hd mu.property hi).ne'

end CBetaE

end
