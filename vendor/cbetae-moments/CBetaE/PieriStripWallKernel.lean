/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripBoundaryGeometry

/-! # Simultaneous upper-wall kernel identity for arbitrary strips

Every selected lower part equals its paired upper part before both rows
increase. Products involving unselected nodes exchange their roles, and
the selected-selected cross product is transposed. No generic parameter
restriction is needed for this rational identity.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem strip_wall_kernel_identity {n : ℕ} (delta : ℝ)
    (nu : Signature n) (top : Signature (n + 1)) (d : Finset (Fin n))
    (hnu : nu.CanRaiseSet d) (ht : top.CanRaiseSet (d.map Fin.castSuccEmb))
    (hwall : ∀ k ∈ d, nu.val k = top.val k.castSucc) :
    topStripKernelTerm delta nu top (d.map Fin.castSuccEmb) =
      lowerStripKernelTerm delta (nu.raiseSet d hnu) (top.raiseSet (d.map Fin.castSuccEmb) ht) d := by
  let f := d.map Fin.castSuccEmb
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta nu
  let a : Fin n → Fin (n + 1) → ℝ := fun k i =>
    (x k.castSucc - x i + (1 - delta)) / (x k.castSucc - x i)
  let b : Fin n → Fin n → ℝ := fun k l =>
    (x k.castSucc - y l) / (x k.castSucc - y l + 1 - delta)
  let p : Fin n → Fin (n + 1) → ℝ := fun k i =>
    (signatureSpectralNode delta (top.raiseSet f ht) i - signatureSpectralNode delta (nu.raiseSet d hnu) k) /
      (signatureSpectralNode delta (top.raiseSet f ht) i - signatureSpectralNode delta (nu.raiseSet d hnu) k + 1 - delta)
  have hmem (k : Fin n) : k.castSucc ∈ f ↔ k ∈ d := by simp [f]
  have hx (k : Fin n) (hk : k ∈ d) : x k.castSucc = y k + delta := by
    have he := hwall k hk
    have hdiff : x k.castSucc - y k = delta := by
      dsimp only [x, y]
      rw [signatureSpectralNode_cross_sub, he]
      simp only [Fin.val_castSucc, sub_self, zero_add, mul_one]
    linarith only [hdiff]
  have hpout (k : Fin n) (hk : k ∈ d) (i : Fin (n + 1)) (hi : i ∈ Finset.univ \ f) :
      p k i = a k i := by
    have hi' := (Finset.mem_sdiff.mp hi).2
    simp only [p, signatureSpectralNode_raiseSet, hi', hk, ite_false, ite_true, add_zero]
    change (x i - (y k + 1)) / (x i - (y k + 1) + 1 - delta) = _
    calc
      _ = (-(x k.castSucc - x i + (1 - delta))) / (-(x k.castSucc - x i)) := by
        congr 1 <;> rw [hx k hk] <;> ring
      _ = _ := neg_div_neg_eq _ _
  have hpin (k l : Fin n) (hk : k ∈ d) (hl : l ∈ d) : p k l.castSucc = b l k := by
    simp only [p, signatureSpectralNode_raiseSet, hk, hmem l |>.mpr hl, ite_true]
    dsimp only [b, x, y]
    congr 1 <;> ring
  have hlowerV :
      nodeSubsetWeight (delta - 1) (signatureSpectralNode delta (nu.raiseSet d hnu)) d =
      ∏ k ∈ d, ∏ l ∈ Finset.univ \ d, b k l := by
    apply Finset.prod_congr rfl
    intro k hk
    apply Finset.prod_congr rfl
    intro l hl
    have hl' := (Finset.mem_sdiff.mp hl).2
    simp only [signatureSpectralNode_raiseSet, hk, hl', ite_true, ite_false, add_zero]
    change (y k + 1 - y l + (delta - 1)) / (y k + 1 - y l) = b k l
    dsimp only [b]
    rw [hx k hk]
    congr 1 <;> ring
  have hcross (k : Fin n) (hk : k ∈ d) :
      (∏ i : Fin (n + 1), p k i) =
        (∏ i ∈ Finset.univ \ f, a k i) * ∏ l ∈ d, b l k := by
    rw [← Finset.prod_sdiff (Finset.subset_univ f)]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => hpout k hk i hi)
    · change (∏ i ∈ d.map Fin.castSuccEmb, p k i) = _
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl (fun l hl => hpin k l hk hl)
  have htopV : nodeSubsetWeight (1 - delta) x f = ∏ k ∈ d, ∏ i ∈ Finset.univ \ f, a k i := by
    change (∏ k ∈ d.map Fin.castSuccEmb, ∏ i ∈ Finset.univ \ f,
      (x k - x i + (1 - delta)) / (x k - x i)) = _
    rw [Finset.prod_map]
    rfl
  have htopcross : (∏ k ∈ f, ∏ l : Fin n, topStripCrossFactor delta nu top k l) =
      (∏ k ∈ d, ∏ l ∈ Finset.univ \ d, b k l) * (∏ k ∈ d, ∏ l ∈ d, b k l) := by
    change (∏ k ∈ d.map Fin.castSuccEmb, ∏ l : Fin n, topStripCrossFactor delta nu top k l) = _
    rw [Finset.prod_map, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    exact (Finset.prod_sdiff (Finset.subset_univ d)).symm
  change nodeSubsetWeight (1 - delta) x f * (∏ k ∈ f, ∏ l : Fin n, topStripCrossFactor delta nu top k l) =
    nodeSubsetWeight (delta - 1) (signatureSpectralNode delta (nu.raiseSet d hnu)) d *
      (∏ k ∈ d, ∏ i : Fin (n + 1), p k i)
  rw [htopV, htopcross, hlowerV]
  have hcrossprod : (∏ k ∈ d, ∏ i : Fin (n + 1), p k i) =
      (∏ k ∈ d, ∏ i ∈ Finset.univ \ f, a k i) * (∏ k ∈ d, ∏ l ∈ d, b l k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun k hk => hcross k hk)
  rw [hcrossprod, Finset.prod_comm (f := fun k l => b l k)]
  ring

end CBetaE

end
