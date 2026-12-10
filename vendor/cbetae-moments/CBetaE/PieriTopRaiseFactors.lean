/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriBranchFactorRatios
public import CBetaE.PieriAddableCorners
public import CBetaE.PieriSpectralDifferences

/-! # Source factor ratios in spectral coordinates

Both changes of a source branching factor caused by raising a top part are
proved from the original Pochhammer formula, on their exact valid domains.
-/

@[expose] public section

namespace CBetaE

/-- The inverse length step, valid when the raised lower endpoint is admissible. -/
theorem branchFactor_succ_d {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) (hdc : d < c) :
    let m := c - (d + 1)
    let u : ℝ := (b : ℝ) - c + delta * s + delta
    let v : ℝ := (a : ℝ) - c + delta * s + 1
    let w : ℝ := (b : ℝ) - c + delta * s + 1
    let z : ℝ := (a : ℝ) - c + delta * s + delta
    branchFactor delta a b c (d + 1) s = branchFactor delta a b c d s *
      ((w + m) * (z + m)) / ((u + m) * (v + m)) := by
  dsimp only
  have h := branchFactor_length_step hd (s := s) ha hb hdc
  dsimp only at h
  have haR : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hbR : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hm : 0 ≤ ((c - (d + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu : (b : ℝ) - c + delta * s + delta + (c - (d + 1) : ℕ) ≠ 0 := by linarith
  have hv : (a : ℝ) - c + delta * s + 1 + (c - (d + 1) : ℕ) ≠ 0 := by linarith
  have hw : (b : ℝ) - c + delta * s + 1 + (c - (d + 1) : ℕ) ≠ 0 := by linarith
  have hz : (a : ℝ) - c + delta * s + delta + (c - (d + 1) : ℕ) ≠ 0 := by linarith
  rw [h]
  field_simp [hu, hv, hw, hz]

/-- Raising the `lam_i` start in a source factor, expressed in spectral nodes. -/
theorem branchFactor_raise_a_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hi : Interlaces mu.val top.val) (i j : Fin n) (hij : i ≤ j) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc + 1) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) *
      (((x i.castSucc - x j.succ + 1 - delta) * (x i.castSucc - y j)) /
        ((x i.castSucc - y j + 1 - delta) * (x i.castSucc - x j.succ))) := by
  have h := branchFactor_succ_a hd (d := top.val j.succ) (s := j.val - i.val)
    ((mu.property hij).trans (hi i).2) (mu.property hij)
  dsimp only at h ⊢
  rw [mul_div_assoc] at h
  rw [h]
  congr 1
  rw [signatureSpectralNode_sub, signatureSpectralNode_cross_sub,
    Nat.cast_sub (show i.val ≤ j.val from hij), Nat.cast_sub (hi j).1]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

/-- Raising `lam_(j+1)` removes one Pochhammer term. The admissibility premise
is precisely that the lower signature still interlaces after that increase. -/
theorem branchFactor_raise_d_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hi : Interlaces mu.val top.val) (i j : Fin n) (hij : i ≤ j)
    (hj : top.val j.succ < mu.val j) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ + 1)
        (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) *
      (((y i - x j.succ) * (x i.castSucc - x j.succ - 1)) /
        ((y i - x j.succ + delta - 1) * (x i.castSucc - x j.succ - delta))) := by
  have h := branchFactor_succ_d hd (d := top.val j.succ) (s := j.val - i.val)
    ((mu.property hij).trans (hi i).2) (mu.property hij) hj
  dsimp only at h ⊢
  rw [mul_div_assoc] at h
  rw [h]
  congr 1
  rw [show signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
      -(signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) by ring,
    signatureSpectralNode_cross_sub, signatureSpectralNode_sub,
    Nat.cast_sub (show i.val ≤ j.val from hij),
    Nat.cast_sub (show top.val j.succ + 1 ≤ mu.val j from hj)]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

end CBetaE

end
