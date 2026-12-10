/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopRaiseIdentity

/-! # Matching the top side of one-box branching coherence

The explicit one-box hook product times the source branching ratio is exactly
the rational kernel term. This is a source coefficient identity. It does not
assert the as yet unproved polynomial Pieri multiplication rule.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- The literal one-box hook product at an index of a source signature. -/
noncomputable def oneBoxHookProduct {n : ℕ} (delta : ℝ) (top : Signature n) (k : Fin n) : ℝ :=
  let x := signatureSpectralNode delta top
  ∏ j : Fin n, if j < k then
    ((x j - x k - delta) * (x j - x k + delta - 1)) /
      ((x j - x k) * (x j - x k - 1)) else 1

/-- The top-side rational term after multiplying by the one-box hook product. -/
noncomputable def topPieriKernelTerm {n : ℕ} (delta : ℝ)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1)) : ℝ :=
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  (∏ j ∈ Finset.univ.erase k, (x k - x j + 1 - delta) / (x k - x j)) *
    ∏ j : Fin n, (x k - y j) / (x k - y j + 1 - delta)

/-- An addable corner has at least one unit of part gap above it, as well as
the positive spectral separation. This controls the hook denominators. -/
theorem signatureSpectralNode_addable_gap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (k : Fin n) (hk : top.CanRaise k)
    (j : Fin n) (hj : j < k) :
    1 + delta ≤ signatureSpectralNode delta top j - signatureSpectralNode delta top k := by
  have hpart : (top.val k : ℝ) + 1 ≤ top.val j := by
    exact_mod_cast (Nat.succ_le_of_lt (hk j hj))
  have hidx : (j.val : ℝ) + 1 ≤ k.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show j.val < k.val from hj))
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ (k.val : ℝ) - j.val by linarith) hd.le
  rw [signatureSpectralNode_sub]
  linarith only [hpart, hm]

theorem oneBoxHookProduct_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (k : Fin n) (hk : top.CanRaise k) :
    0 < oneBoxHookProduct delta top k := by
  apply Finset.prod_pos
  intro j _
  split_ifs with hj
  · have h := signatureSpectralNode_addable_gap hd top k hk j hj
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · exact zero_lt_one

/-- The complete algebraic cancellation in every rank; there is no restriction
on the positive parameter other than delta>0, including delta=1. -/
theorem oneBoxHookProduct_mul_topRaiseRatio {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1))
    (hk : top.CanRaise k) :
    oneBoxHookProduct delta top k * branchingTopRaiseNodeRatio delta mu top k =
      topPieriKernelTerm delta mu top k := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  let h : Fin (n + 1) → ℝ := fun j => if j < k then
    ((x j - x k - delta) * (x j - x k + delta - 1)) /
      ((x j - x k) * (x j - x k - 1)) else 1
  let f : Fin (n + 1) → ℝ := fun j => (x k - x j + 1 - delta) / (x k - x j)
  let l : Fin n → ℝ := fun j => (x k - y j) / (x k - y j + 1 - delta)
  have hh : oneBoxHookProduct delta top k = ∏ j : Fin n, h j.castSucc := by
    change (∏ j : Fin (n + 1), h j) = _
    rw [Fin.prod_univ_castSucc]
    have hn : ¬ Fin.last n < k := not_lt_of_ge (Fin.le_last k)
    simp only [h, hn, ite_false, mul_one]
  have hc (j : Fin n) : h j.castSucc *
      (l j * if k ≤ j.castSucc then
        (x k - x j.succ + 1 - delta) / (x k - x j.succ)
      else (x k - x j.castSucc + 1) / (x k - x j.castSucc + delta)) =
      (if k ≤ j.castSucc then f j.succ else f j.castSucc) * l j := by
    by_cases hj : k ≤ j.castSucc
    · have hn : ¬ j.castSucc < k := not_lt_of_ge hj
      simp only [h, hj, hn, ite_true, ite_false, one_mul, f]
      exact mul_comm _ _
    · have hlt : j.castSucc < k := lt_of_not_ge hj
      have hg := signatureSpectralNode_addable_gap hd top k hk j.castSucc hlt
      change 1 + delta ≤ x j.castSucc - x k at hg
      have hn0 : x j.castSucc - x k ≠ 0 := by linarith
      have hn1 : x j.castSucc - x k - 1 ≠ 0 := by linarith
      have hnd : x k - x j.castSucc + delta ≠ 0 := by linarith
      simp only [h, hj, hlt, ite_true, ite_false, f]
      have hcancel :
          (((x j.castSucc - x k - delta) * (x j.castSucc - x k + delta - 1)) /
            ((x j.castSucc - x k) * (x j.castSucc - x k - 1))) *
            ((x k - x j.castSucc + 1) / (x k - x j.castSucc + delta)) =
          (x k - x j.castSucc + 1 - delta) / (x k - x j.castSucc) := by
        have hn0' : x k - x j.castSucc ≠ 0 := by linarith
        field_simp [hn0, hn1, hnd, hn0']
        ring
      rw [mul_left_comm, hcancel, mul_comm]
  rw [hh]
  change (∏ j : Fin n, h j.castSucc) *
    (∏ j : Fin n, l j * if k ≤ j.castSucc then
      (x k - x j.succ + 1 - delta) / (x k - x j.succ)
      else (x k - x j.castSucc + 1) / (x k - x j.castSucc + delta)) = _
  rw [← Finset.prod_mul_distrib]
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, prod_topRaise_complement]
  rfl

/-- The top side of source one-box coherence is the rational kernel term.
No multiplication identity or intermediate coefficient identity is assumed. -/
theorem source_top_pieri_coefficient_identity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (k : Fin (n + 1))
    (hk : top.CanRaise k) (hi : Interlaces mu.val top.val)
    (hi' : Interlaces mu.val (top.raise k hk).val) :
    oneBoxHookProduct delta top k * branchingProduct delta mu.val (top.raise k hk).val =
      branchingProduct delta mu.val top.val * topPieriKernelTerm delta mu top k := by
  rw [branchingProduct_raise_top_spectral hd mu top k hk hi hi']
  calc
    _ = branchingProduct delta mu.val top.val *
        (oneBoxHookProduct delta top k * branchingTopRaiseNodeRatio delta mu top k) := by ring
    _ = _ := by rw [oneBoxHookProduct_mul_topRaiseRatio hd mu top k hk]

end CBetaE

end
