/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSpectralDifferences
public import CBetaE.PieriAddableCorners

/-! # Pole control from the actual interlacing inequalities -/

@[expose] public section

namespace CBetaE

theorem interlacing_node_upper_gap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i ≤ j) :
    delta ≤ signatureSpectralNode delta top i.castSucc - signatureSpectralNode delta mu j := by
  have hp : (mu.val j : ℝ) ≤ top.val i.castSucc := by
    exact_mod_cast ((mu.property hij).trans (hi i).2)
  have hn : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hm := mul_nonneg hd.le (show 0 ≤ (j.val : ℝ) - i.val by linarith)
  rw [signatureSpectralNode_cross_sub]
  simp only [Fin.val_castSucc]
  nlinarith only [hp, hm]

theorem interlacing_node_upper_gap_strict {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (i j : Fin n) (hij : i ≤ j) (hpart : mu.val j < top.val i.castSucc) :
    1 + delta ≤ signatureSpectralNode delta top i.castSucc - signatureSpectralNode delta mu j := by
  have hp : (mu.val j : ℝ) + 1 ≤ top.val i.castSucc := by
    exact_mod_cast (Nat.succ_le_of_lt hpart)
  have hn : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hm := mul_nonneg hd.le (show 0 ≤ (j.val : ℝ) - i.val by linarith)
  rw [signatureSpectralNode_cross_sub]
  simp only [Fin.val_castSucc]
  nlinarith only [hp, hm]

theorem interlacing_node_lower_gap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i ≤ j) :
    0 ≤ signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ := by
  have hp : (top.val j.succ : ℝ) ≤ mu.val i := by
    exact_mod_cast ((hi j).1.trans (mu.property hij))
  have hn : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hm := mul_nonneg hd.le (show 0 ≤ (j.val : ℝ) - i.val by linarith)
  rw [show signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
      -(signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) by ring,
    signatureSpectralNode_cross_sub]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  nlinarith only [hp, hm]

theorem signatureSpectralNode_raise {n : ℕ} (delta : ℝ) (mu : Signature n)
    (k : Fin n) (hk : mu.CanRaise k) (j : Fin n) :
    signatureSpectralNode delta (mu.raise k hk) j =
      signatureSpectralNode delta mu j + if j = k then 1 else 0 := by
  by_cases hj : j = k <;>
    simp only [signatureSpectralNode, Signature.raise_val, hj, ite_true, ite_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

end CBetaE

end
