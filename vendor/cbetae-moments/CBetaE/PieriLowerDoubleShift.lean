/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerRaiseFactors

/-! # Joint lower-endpoint shifts, including diagonal source factors -/

@[expose] public section

namespace CBetaE

theorem branchFactor_succ_b_succ_c {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c < a) (hb : c ≤ b) (hdc : d ≤ c) :
    branchFactor delta a (b + 1) (c + 1) d s = branchFactor delta a b c d s *
      (((b : ℝ) - d + delta * s + delta) / ((b : ℝ) - d + delta * s + 1)) *
      (((a : ℝ) - c + delta * s) / ((a : ℝ) - c + delta * s + delta - 1)) := by
  have h1 := branchFactor_succ_c hd (b := b + 1) (s := s) ha (by omega) hdc
  have h2 := branchFactor_succ_b hd (d := d) (s := s) ha.le hb
  dsimp only at h1 h2
  rw [h1, h2, Nat.cast_sub hdc]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (b : ℝ) + 1 - c + delta * s + delta - 1 = (b : ℝ) - c + delta * s + delta by ring,
    show (b : ℝ) + 1 - c + delta * s + 1 - 1 = (b : ℝ) - c + delta * s + 1 by ring]
  have haR : (c : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hbR : (c : ℝ) ≤ b := by exact_mod_cast hb
  have hdR : (d : ℝ) ≤ c := by exact_mod_cast hdc
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg _)
  have hu : (b : ℝ) - c + delta * s + delta ≠ 0 := by linarith
  have hv : (b : ℝ) - c + delta * s + 1 ≠ 0 := by linarith
  have hw : (b : ℝ) - c + delta * s + 1 + ((c : ℝ) - d) ≠ 0 := by linarith
  have hz : (a : ℝ) - c + delta * s + delta - 1 ≠ 0 := by linarith
  have hden : (b : ℝ) - d + delta * s + 1 ≠ 0 := by linarith
  field_simp [hu, hv, hw, hz, hden]
  ring

theorem branchFactor_raise_bc_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i ≤ j) (htop : mu.val j < top.val i.castSucc) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc) (mu.val i + 1) (mu.val j + 1)
        (top.val j.succ) (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j)
        (top.val j.succ) (j.val - i.val) *
      ((y i - x j.succ + delta) / (y i - x j.succ + 1)) *
      ((x i.castSucc - y j - delta) / (x i.castSucc - y j - 1)) := by
  have h := branchFactor_succ_b_succ_c hd (s := j.val - i.val) htop (mu.property hij) (hi j).1
  dsimp only at h ⊢
  rw [h]
  have he : signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
      (mu.val i : ℝ) - top.val j.succ + delta * ((j.val : ℝ) - i.val) := by
    rw [show signatureSpectralNode delta mu i - signatureSpectralNode delta top j.succ =
      -(signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) by ring,
      signatureSpectralNode_cross_sub]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, signatureSpectralNode_cross_sub, Nat.cast_sub (show i.val ≤ j.val from hij)]
  simp only [Fin.val_castSucc]
  congr 1
  congr 1 <;> ring

end CBetaE

end
