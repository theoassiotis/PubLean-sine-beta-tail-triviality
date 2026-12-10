/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSpectralNodes
import Mathlib.Tactic.Ring

/-! # Differences of source spectral nodes

These identities express natural index displacements as real differences,
both within a signature and between consecutive ranks.
-/

@[expose] public section

namespace CBetaE

theorem signatureSpectralNode_affine {n : ℕ} (delta : ℝ) (top : Signature n) (i : Fin n) :
    signatureSpectralNode delta top i =
      (top.val i : ℝ) + delta * ((n - 1 : ℕ) : ℝ) - delta * i.val := by
  unfold signatureSpectralNode
  rw [Nat.cast_sub (show i.val ≤ n - 1 by omega)]
  ring

theorem signatureSpectralNode_sub {n : ℕ} (delta : ℝ) (top : Signature n) (i j : Fin n) :
    signatureSpectralNode delta top i - signatureSpectralNode delta top j =
      (top.val i : ℝ) - top.val j + delta * ((j.val : ℝ) - i.val) := by
  rw [signatureSpectralNode_affine, signatureSpectralNode_affine]
  ring

theorem signatureSpectralNode_cross_sub {n : ℕ} (delta : ℝ)
    (top : Signature (n + 1)) (mu : Signature n) (i : Fin (n + 1)) (j : Fin n) :
    signatureSpectralNode delta top i - signatureSpectralNode delta mu j =
      (top.val i : ℝ) - mu.val j + delta * ((j.val : ℝ) - i.val + 1) := by
  have hn : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have hj := j.isLt
    exact_mod_cast (show n = (n - 1) + 1 by omega)
  rw [signatureSpectralNode_affine, signatureSpectralNode_affine, Nat.add_sub_cancel, hn]
  ring

end CBetaE

end
