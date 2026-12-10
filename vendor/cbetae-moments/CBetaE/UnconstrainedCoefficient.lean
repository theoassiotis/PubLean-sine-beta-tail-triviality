/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayDensityDisintegration
public import CBetaE.JoinedArrayTonelli

/-! # Reduction of the coefficient when the square chart has no pivots -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE.Continuous

/-- The unconstrained source chart, with no coercion between square sizes. -/
noncomputable def noPivotSplitEquiv {k q : ℕ} (hp : ∀ p, ¬ IsPivot k q p) :
    SplitArrayIndex (k * q) ≃ FreeIndex k q where
  toFun s := ⟨splitArrayPosition s, hp _⟩
  invFun p := (splitArrayIndexEquiv (k * q)).symm p.val
  left_inv s := (splitArrayIndexEquiv (k * q)).symm_apply_apply s
  right_inv p := Subtype.ext ((splitArrayIndexEquiv (k * q)).apply_symm_apply p.val)

theorem noPivot_restore_split {k q : ℕ} (hp : ∀ p, ¬ IsPivot k q p)
    (w : SplitArrayIndex (k * q) → ℝ) (s : SplitArrayIndex (k * q)) :
    restore (fun p => w ((noPivotSplitEquiv hp).symm p)) (splitArrayPosition s) = w s := by
  change restore (fun p => w ((noPivotSplitEquiv hp).symm p)) ((noPivotSplitEquiv hp) s).val = _
  rw [restore_free, Equiv.symm_apply_apply]

theorem noPivot_source_weight {k q : ℕ} (hp : ∀ p, ¬ IsPivot k q p)
    (delta : ℝ) (hd : 0 < delta) (w : SplitArrayIndex (k * q) → ℝ) :
    (strictRegion k q).indicator (arrayDensity k q delta hd)
      (fun p => w ((noPivotSplitEquiv hp).symm p)) = splitArrayWeight delta hd id w := by
  rw [source_density_triangular_factors]
  have ht : leftRow (restore (fun p => w ((noPivotSplitEquiv hp).symm p))) (k * q) le_rfl =
      fun i => w (.inl i) := by
    funext i
    exact noPivot_restore_split hp w (.inl i)
  have hl : (fun p : LowerArrayIndex (k * q) =>
      leftRow (restore (fun p => w ((noPivotSplitEquiv hp).symm p))) p.1.val (by omega) p.2) =
        fun p => w (.inr (.inl p)) := by
    funext p
    exact noPivot_restore_split hp w (.inr (.inl p))
  have hr : (fun p : LowerArrayIndex (k * q) =>
      rightRow (restore (fun p => w ((noPivotSplitEquiv hp).symm p))) p.1.val (by omega) p.2) =
        fun p => w (.inr (.inr p)) := by
    funext p
    exact noPivot_restore_split hp w (.inr (.inr p))
  rw [ht, hl, hr]
  rfl

                                                                             
                                                      
theorem leadingCoefficient_eq_selberg_of_noPivot {k q : ℕ}
    (hp : ∀ p, ¬ IsPivot k q p) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient k q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) (k * q)) *
        orderedSelbergIntegral (k * q) (2 / beta) (2 / beta) (2 / beta) := by
  rw [leadingCoefficient_eq_strictRegion, ← lintegral_indicator (isOpen_strictRegion k q).measurableSet,
    lintegral_reindex (noPivotSplitEquiv hp)]
  simp_rw [noPivot_source_weight hp]
  exact lintegral_splitArrayWeight (div_pos (by norm_num) hb) id measurable_id

/-- The first reduced integral in Lemma 3.5, in the strict ordered chamber.
The source weak chamber is equal to it up to a null boundary. -/
theorem leadingCoefficient_one_reduced (q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 1 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) q) *
        orderedSelbergIntegral q (2 / beta) (2 / beta) (2 / beta) := by
  have h := leadingCoefficient_eq_selberg_of_noPivot (k := 1) (q := q) (fun p => not_isPivot_one p) beta hb
  simpa only [Nat.one_mul] using h

/-- The explicit k=1 Gamma product in Lemma 3.5. There are no external analytic
inputs: the Selberg evaluation and both array normalisations are proved above. -/
theorem leadingCoefficient_one_gammaProduct (q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 1 q beta hb = ENNReal.ofReal
      (∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
        Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta))) := by
  rw [leadingCoefficient_one_reduced]
  exact normalised_balanced_selberg q (div_pos (by norm_num) hb)

end CBetaE.Continuous

end
