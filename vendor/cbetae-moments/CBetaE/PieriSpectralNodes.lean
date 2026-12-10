/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriInterpolationIdentity
public import CBetaE.Signatures
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The all-rank spectral raising weights for a source signature

The node products are normalized algebraically. Identifying them with
normalized Jack multiplication coefficients is not established here.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Strictly separated spectral nodes associated with a source signature. -/
noncomputable def signatureSpectralNode {n : ℕ} (delta : ℝ) (top : Signature n) (i : Fin n) : ℝ :=
  (top.val i : ℝ) + delta * (n - 1 - i.val : ℕ)

/-- The rational one-box raising weight; this is a literal node-product definition. -/
noncomputable def spectralRaiseWeight {n : ℕ} (delta : ℝ) (top : Signature n) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    (signatureSpectralNode delta top i - signatureSpectralNode delta top j + delta) /
      (signatureSpectralNode delta top i - signatureSpectralNode delta top j)

/-- The positive parameter separates every pair of ordered nodes by at least delta. -/
theorem signatureSpectralNode_gap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) {i j : Fin n} (hij : i < j) :
    delta ≤ signatureSpectralNode delta top i - signatureSpectralNode delta top j := by
  have hval : (top.val j : ℝ) ≤ top.val i := by exact_mod_cast top.property hij.le
  have hr : (n - 1 - j.val : ℕ) + 1 ≤ n - 1 - i.val := by omega
  have hrR : ((n - 1 - j.val : ℕ) : ℝ) + 1 ≤ ((n - 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_left hrR hd.le
  unfold signatureSpectralNode
  nlinarith only [hval, hm]

theorem signatureSpectralNode_strictAnti {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    StrictAnti (signatureSpectralNode delta top) := by
  intro i j hij
  have h := signatureSpectralNode_gap hd top hij
  linarith

theorem spectralRaiseWeight_nonneg {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) : 0 ≤ spectralRaiseWeight delta top i := by
  apply Finset.prod_nonneg
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with hji | hij
  · have h := signatureSpectralNode_gap hd top hji
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have h := signatureSpectralNode_gap hd top hij
    exact div_nonneg (by linarith) (by linarith)

/-- Total raising mass is n for every source signature and delta>0, including n=0. -/
theorem sum_spectralRaiseWeight {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    (∑ i, spectralRaiseWeight delta top i) = n := by
  have hx := (signatureSpectralNode_strictAnti hd top).injective
  simpa only [spectralRaiseWeight, Finset.card_univ, Fintype.card_fin] using
    sum_uniform_shifted_products Finset.univ (signatureSpectralNode delta top) hx.injOn delta hd.ne'

theorem spectralRaiseWeight_le_rank {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (i : Fin n) : spectralRaiseWeight delta top i ≤ n := by
  rw [← sum_spectralRaiseWeight hd top]
  exact Finset.single_le_sum (fun j _ => spectralRaiseWeight_nonneg hd top j) (Finset.mem_univ i)

end CBetaE

end
