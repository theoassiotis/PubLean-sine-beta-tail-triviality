/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JoinedArrayIntegral

/-! # Disintegration over an unconstrained or affine-constrained shared row -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE
open CBetaE.Continuous

noncomputable def splitArrayWeight {T : Type*} {m : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : (T → ℝ) → (Fin m → ℝ))
    (w : (T ⊕ (LowerArrayIndex m ⊕ LowerArrayIndex m)) → ℝ) : ℝ≥0∞ :=
  (orderedUnitRegion m).indicator (fun z => joinedArrayWeight delta hd m z (fun p => w (.inr p)))
    (top (fun t => w (.inl t)))

theorem measurable_splitArrayWeight {T : Type*} {m : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : (T → ℝ) → (Fin m → ℝ)) (htop : Measurable top) :
    Measurable (splitArrayWeight delta hd top) := by
  have hz : Measurable (fun w : (T ⊕ (LowerArrayIndex m ⊕ LowerArrayIndex m)) → ℝ =>
      top (fun t => w (.inl t))) := htop.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hx : Measurable (fun w : (T ⊕ (LowerArrayIndex m ⊕ LowerArrayIndex m)) → ℝ =>
      fun p : LowerArrayIndex m ⊕ LowerArrayIndex m => w (.inr p)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold splitArrayWeight
  apply Measurable.ite ((isOpen_orderedUnitRegion m).measurableSet.preimage hz)
  · exact (measurable_joinedArrayWeight delta hd m).comp (f := fun w : (T ⊕ (LowerArrayIndex m ⊕ LowerArrayIndex m)) → ℝ =>
      (top (fun t => w (.inl t)), fun p => w (.inr p))) (hz.prodMk hx)
  · exact measurable_const

/-- A middle-row chart may be affine; the lower-array integration does not
introduce an additional Jacobian or any new analytic hypothesis. -/
theorem lintegral_splitArrayWeight {T : Type*} [Fintype T] {m : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : (T → ℝ) → (Fin m → ℝ)) (htop : Measurable top) :
    (∫⁻ w, splitArrayWeight delta hd top w) =
      ENNReal.ofReal (arrayReductionConstant delta m) *
        ∫⁻ t in {t | top t ∈ orderedUnitRegion m}, selbergKernel delta delta delta (top t) := by
  rw [lintegral_sum_coordinates _ (measurable_splitArrayWeight delta hd top htop)]
  have hS : MeasurableSet {t | top t ∈ orderedUnitRegion m} :=
    (isOpen_orderedUnitRegion m).measurableSet.preimage htop
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS]
  apply lintegral_congr
  intro t
  change (∫⁻ x : (LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ,
    (orderedUnitRegion m).indicator (fun z => joinedArrayWeight delta hd m z x) (top t)) = _
  by_cases ht : top t ∈ orderedUnitRegion m
  · simp only [indicator_of_mem ht, indicator_of_mem (show t ∈ {t | top t ∈ orderedUnitRegion m} from ht)]
    exact lintegral_joinedArrayWeight hd m ht
  · simp only [indicator_of_notMem ht, lintegral_zero,
      indicator_of_notMem (show t ∉ {t | top t ∈ orderedUnitRegion m} from ht)]

end CBetaE

end
