/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedHookGauge
public import CBetaE.ConjugateStripPaths

/-! # Exact lowered signatures and evaluation of the grid shift -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

theorem lowerSet_add_indicator {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanLowerSet s) (i : Fin n) :
    (top.lowerSet s hs).val i + (if i ∈ s then 1 else 0) = top.val i := by
  change top.val i - (if i ∈ s then 1 else 0) + (if i ∈ s then 1 else 0) = top.val i
  by_cases hi : i ∈ s
  · have := hs.1 i hi
    rw [ite_eq_left hi]
    omega
  · rw [ite_eq_right hi, Nat.sub_zero, Nat.add_zero]

theorem lowerSet_canRaiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanLowerSet s) : (top.lowerSet s hs).CanRaiseSet s := by
  intro i j hij
  simpa only [lowerSet_add_indicator] using top.property hij

theorem raiseSet_lowerSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanLowerSet s) :
    (top.lowerSet s hs).raiseSet s (top.lowerSet_canRaiseSet s hs) = top := by
  apply Subtype.ext
  funext i
  exact top.lowerSet_add_indicator s hs i

theorem rowSum_lowerSet_add_card {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanLowerSet s) : rowSum (top.lowerSet s hs).val + s.card = rowSum top.val := by
  have h := rowSum_raiseSet (top.lowerSet s hs) s (top.lowerSet_canRaiseSet s hs)
  rw [raiseSet_lowerSet] at h
  exact h.symm

theorem canLowerSet_raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) : (top.raiseSet s hs).CanLowerSet s := by
  constructor
  · intro i hi
    change 0 < top.val i + (if i ∈ s then 1 else 0)
    rw [ite_eq_left hi]
    omega
  · intro i j hij
    change top.val j + (if j ∈ s then 1 else 0) - (if j ∈ s then 1 else 0) ≤
      top.val i + (if i ∈ s then 1 else 0) - (if i ∈ s then 1 else 0)
    simpa only [Nat.add_sub_cancel] using top.property hij

theorem lowerSet_raiseSet {n : ℕ} (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanRaiseSet s) :
    (top.raiseSet s hs).lowerSet s (top.canLowerSet_raiseSet s hs) = top := by
  apply Subtype.ext
  funext i
  change top.val i + (if i ∈ s then 1 else 0) - (if i ∈ s then 1 else 0) = top.val i
  exact Nat.add_sub_cancel _ _

theorem StripIndex.raised_injective {n r : ℕ} (top : Signature n) :
    Function.Injective (StripIndex.raised (top := top) (r := r)) := by
  intro s t h
  have he : AllStrips.raised (⟨s.val, s.property.2⟩ : top.AllStrips) =
      AllStrips.raised (⟨t.val, t.property.2⟩ : top.AllStrips) := h
  have hv := congrArg Subtype.val (AllStrips.raised_injective top he)
  exact Subtype.ext hv

end Signature

theorem eval_subsetShift {n : ℕ} (s : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (subsetShift s p) = MvPolynomial.eval (fun i => x i - if i ∈ s then 1 else 0) p := by
  unfold subsetShift
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]
  change MvPolynomial.eval₂ (RingHom.id ℝ) x
      (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i - if i ∈ s then 1 else 0) p) = _
  rw [← MvPolynomial.eval₂_assoc]
  have he (i : Fin n) : MvPolynomial.eval₂ (RingHom.id ℝ) x
      (MvPolynomial.X i - if i ∈ s then 1 else 0) = x i - if i ∈ s then 1 else 0 := by
    change MvPolynomial.eval x (MvPolynomial.X i - if i ∈ s then 1 else 0) = _
    rw [map_sub, MvPolynomial.eval_X]
    by_cases hi : i ∈ s <;> simp only [hi, ite_true, ite_false, map_one, map_zero]
  simp_rw [he]
  rfl

theorem eval_subsetShift_spectral {n : ℕ} (delta : ℝ) (top : Signature n) (s : Finset (Fin n))
    (hs : top.CanLowerSet s) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (signatureSpectralNode delta top) (subsetShift s p) =
      MvPolynomial.eval (signatureSpectralNode delta (top.lowerSet s hs)) p := by
  rw [eval_subsetShift]
  apply congrArg (fun y : Fin n → ℝ => MvPolynomial.eval y p)
  funext i
  change (top.val i : ℝ) + delta * (n - 1 - i.val : ℕ) - (if i ∈ s then 1 else 0) =
    ((top.val i - if i ∈ s then 1 else 0 : ℕ) : ℝ) + delta * (n - 1 - i.val : ℕ)
  by_cases hi : i ∈ s
  · have hp := hs.1 i hi
    simp only [hi, ite_true, Nat.cast_sub (by omega : 1 ≤ top.val i), Nat.cast_one]
    ring
  · simp only [hi, ite_false, Nat.sub_zero, sub_zero]

end CBetaE

end
