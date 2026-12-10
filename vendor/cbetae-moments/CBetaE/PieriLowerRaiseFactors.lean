/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopRaiseFactors

/-! # Source factors changed by a lower-row increment

The diagonal changes both lower arguments simultaneously. The other changed
factors are a row of start shifts and a column of start/length shifts.
-/

@[expose] public section

namespace CBetaE

theorem branchFactor_succ_diagonal {delta : ℝ} (hd : 0 < delta) {a c d : ℕ}
    (ha : c < a) (hdc : d ≤ c) :
    branchFactor delta a (c + 1) (c + 1) d 0 = branchFactor delta a c c d 0 *
      ((delta + (c - d : ℕ)) * ((a : ℝ) - c)) /
        ((1 + (c - d : ℕ)) * ((a : ℝ) - c + delta - 1)) := by
  let t : ℝ := (a : ℝ) - c
  let m := c - d
  have ht : 1 ≤ t := by
    have h : (c : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt ha)
    dsimp only [t]
    linarith
  have htd : 0 < t + delta - 1 := by linarith
  have hstep (q : ℝ) : rising q (m + 1) = rising q m * (q + m) := by
    rw [rising_eq_prod, Finset.prod_range_succ, ← rising_eq_prod]
  have hleft (q : ℝ) : rising q (m + 1) = q * rising (q + 1) m := by
    simp only [rising, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
  simp only [branchFactor, sub_self, Nat.cast_zero, mul_zero, add_zero, zero_add]
  rw [show c + 1 - d = m + 1 by dsimp [m]; omega]
  have hu : (a : ℝ) - (c + 1 : ℕ) + 1 = t := by
    simp only [Nat.cast_add, Nat.cast_one, t]
    ring
  have hv : (a : ℝ) - (c + 1 : ℕ) + delta = t + delta - 1 := by
    simp only [Nat.cast_add, Nat.cast_one, t]
    ring
  rw [hu, hv, hstep delta, hstep 1, hleft t, hleft (t + delta - 1)]
  rw [show t + delta - 1 + 1 = t + delta by ring]
  change (rising delta m * (delta + m) * (t * rising (t + 1) m)) /
    (rising 1 m * (1 + m) * ((t + delta - 1) * rising (t + delta) m)) =
    (rising delta m * rising (t + 1) m) / (rising 1 m * rising (t + delta) m) *
      ((delta + m) * t) / ((1 + m) * (t + delta - 1))
  have hm : (1 : ℝ) + m ≠ 0 := by positivity
  field_simp [hm, htd.ne', (rising_pos zero_lt_one m).ne',
    (rising_pos (show 0 < t + delta by linarith) m).ne']

theorem branchFactor_raise_b_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i ≤ j) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc) (mu.val i + 1) (mu.val j) (top.val j.succ)
        (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) *
      (((y i - x j.succ + delta) * (y i - y j + 1)) /
        ((y i - y j + delta) * (y i - x j.succ + 1))) := by
  have h := branchFactor_succ_b hd (d := top.val j.succ) (s := j.val - i.val)
    ((mu.property hij).trans (hi i).2) (mu.property hij)
  dsimp only at h ⊢
  rw [mul_div_assoc] at h
  rw [h]
  congr 1
  rw [show signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
      -(signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) by ring,
    signatureSpectralNode_cross_sub, signatureSpectralNode_sub,
    Nat.cast_sub (show i.val ≤ j.val from hij), Nat.cast_sub (hi j).1]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

theorem branchFactor_raise_c_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i < j) (hmu : mu.val j < mu.val i)
    (htop : mu.val j < top.val i.castSucc) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j + 1) (top.val j.succ)
        (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) *
      (((y i - y j + delta - 1) * (x i.castSucc - y j - delta)) /
        ((y i - y j) * (x i.castSucc - y j - 1))) := by
  have h := branchFactor_succ_c hd (d := top.val j.succ) (s := j.val - i.val)
    htop hmu (hi j).1
  dsimp only at h ⊢
  rw [mul_div_assoc] at h
  rw [h]
  congr 1
  rw [signatureSpectralNode_sub, signatureSpectralNode_cross_sub,
    Nat.cast_sub (show i.val ≤ j.val from hij.le)]
  simp only [Fin.val_castSucc]
  congr 1 <;> ring

theorem branchFactor_raise_diagonal_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (k : Fin n) (hk : mu.val k < top.val k.castSucc) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val k.castSucc) (mu.val k + 1) (mu.val k + 1) (top.val k.succ) 0 =
      branchFactor delta (top.val k.castSucc) (mu.val k) (mu.val k) (top.val k.succ) 0 *
      (((y k - x k.succ + delta) * (x k.castSucc - y k - delta)) /
        ((y k - x k.succ + 1) * (x k.castSucc - y k - 1))) := by
  have h := branchFactor_succ_diagonal hd hk (hi k).1
  dsimp only at h ⊢
  rw [mul_div_assoc] at h
  rw [h]
  congr 1
  rw [show signatureSpectralNode delta mu k - signatureSpectralNode delta top k.succ =
      -(signatureSpectralNode delta top k.succ - signatureSpectralNode delta mu k) by ring,
    signatureSpectralNode_cross_sub, signatureSpectralNode_cross_sub, Nat.cast_sub (hi k).1]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

end CBetaE

end
