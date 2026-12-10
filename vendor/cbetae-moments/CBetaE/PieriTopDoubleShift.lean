/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopRaiseFactors

/-! # Simultaneous increments of both top endpoints of a branching factor

The top-top interaction cancels when both endpoints increase. The theorem
is derived from the original Pochhammer shifts, including weak interlacing.
-/

@[expose] public section

namespace CBetaE

theorem branchFactor_succ_a_succ_d {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) (hdc : d < c) :
    branchFactor delta (a + 1) b c (d + 1) s = branchFactor delta a b c d s *
      (((a : ℝ) - c + delta * s + delta) / ((a : ℝ) - c + delta * s + 1)) *
      (((b : ℝ) - d + delta * s) / ((b : ℝ) - d + delta * s + delta - 1)) := by
  have h1 := branchFactor_succ_d hd (a := a + 1) (s := s) (by omega) hb hdc
  have h2 := branchFactor_succ_a hd (d := d) (s := s) ha hb
  dsimp only at h1 h2
  rw [h1, h2]
  have hcast : ((c - (d + 1) : ℕ) : ℝ) = (c : ℝ) - d - 1 := by
    rw [Nat.cast_sub (show d + 1 ≤ c by omega), Nat.cast_add, Nat.cast_one]
    ring
  have hcast' : ((c - d : ℕ) : ℝ) = (c : ℝ) - d := Nat.cast_sub (by omega)
  rw [hcast, hcast']
  simp only [Nat.cast_add, Nat.cast_one]
  have haR : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hbR : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hdcR : (d : ℝ) + 1 ≤ c := by exact_mod_cast hdc
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg _)
  have hu : (a : ℝ) - c + delta * s + 1 ≠ 0 := by linarith
  have hv : (a : ℝ) - c + delta * s + delta + ((c : ℝ) - d) ≠ 0 := by linarith
  have hw : (b : ℝ) - c + delta * s + delta + ((c : ℝ) - d - 1) ≠ 0 := by linarith
  have hz : ((a : ℝ) + 1) - c + delta * s + 1 + ((c : ℝ) - d - 1) ≠ 0 := by linarith
  have hden : (b : ℝ) - d + delta * s + delta - 1 ≠ 0 := by linarith
  field_simp [hu, hv, hw, hz, hden]
  ring

theorem branchFactor_raise_ad_spectral {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (i j : Fin n) (hij : i ≤ j) (hj : top.val j.succ < mu.val j) :
    let x := signatureSpectralNode delta top
    let y := signatureSpectralNode delta mu
    branchFactor delta (top.val i.castSucc + 1) (mu.val i) (mu.val j)
        (top.val j.succ + 1) (j.val - i.val) =
      branchFactor delta (top.val i.castSucc) (mu.val i) (mu.val j) (top.val j.succ)
        (j.val - i.val) *
      ((x i.castSucc - y j) / (x i.castSucc - y j + 1 - delta)) *
      ((x j.succ - y i) / (x j.succ - y i + 1 - delta)) := by
  have h := branchFactor_succ_a_succ_d hd (s := j.val - i.val)
    ((mu.property hij).trans (hi i).2) (mu.property hij) hj
  dsimp only at h ⊢
  rw [h]
  have ha :
      ((top.val i.castSucc : ℝ) - mu.val j + delta * (j.val - i.val : ℕ) + delta) /
        ((top.val i.castSucc : ℝ) - mu.val j + delta * (j.val - i.val : ℕ) + 1) =
      (signatureSpectralNode delta top i.castSucc - signatureSpectralNode delta mu j) /
        (signatureSpectralNode delta top i.castSucc - signatureSpectralNode delta mu j + 1 - delta) := by
    rw [signatureSpectralNode_cross_sub, Nat.cast_sub (show i.val ≤ j.val from hij)]
    simp only [Fin.val_castSucc]
    congr 1 <;> ring
  have hd' :
      ((mu.val i : ℝ) - top.val j.succ + delta * (j.val - i.val : ℕ)) /
        ((mu.val i : ℝ) - top.val j.succ + delta * (j.val - i.val : ℕ) + delta - 1) =
      (signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i) /
        (signatureSpectralNode delta top j.succ - signatureSpectralNode delta mu i + 1 - delta) := by
    rw [signatureSpectralNode_cross_sub, Nat.cast_sub (show i.val ≤ j.val from hij)]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hnum : (top.val j.succ : ℝ) - mu.val i + delta * ((i.val : ℝ) - (j.val + 1) + 1) =
        -((mu.val i : ℝ) - top.val j.succ + delta * (j.val - i.val)) := by ring
    rw [hnum]
    have hden (u : ℝ) : -u + 1 - delta = -(u + delta - 1) := by ring
    rw [hden, neg_div_neg_eq]
  rw [ha, hd']

end CBetaE

end
