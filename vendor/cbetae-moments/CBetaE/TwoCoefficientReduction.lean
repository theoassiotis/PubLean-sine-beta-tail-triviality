/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoArrayCoordinates
public import CBetaE.UnconstrainedCoefficient

/-! # The constrained middle-row integral for k=2 -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE.Continuous

/-- The source chart eliminates the first middle-row variable with coefficient
one, so the reduced measure is ordinary Lebesgue measure on the remaining entries. -/
noncomputable def balancedMiddleRow {q : ℕ} (hq : 0 < q) (t : Fin (2 * q - 1) → ℝ) : Fin (2 * q) → ℝ :=
  fun i => if hi : i.val = 0 then (q : ℝ) - ∑ j, t j else t ⟨i.val - 1, by omega⟩

/-- The restored middle row obeys exactly the source sum constraint. -/
theorem balancedMiddleRow_sum {q : ℕ} (hq : 0 < q) (t : Fin (2 * q - 1) → ℝ) :
    ∑ i : Fin (2 * q), balancedMiddleRow hq t i = (q : ℝ) := by
  rw [sum_fin_pred (by omega : 0 < 2 * q)]
  simp [balancedMiddleRow]

theorem measurable_balancedMiddleRow {q : ℕ} (hq : 0 < q) : Measurable (balancedMiddleRow hq) := by
  apply Measurable.of_eval
  intro i
  unfold balancedMiddleRow
  split_ifs
  · exact measurable_const.sub (Finset.measurable_sum _ fun _ _ => measurable_pi_apply _)
  · exact measurable_pi_apply _

theorem two_restore_split {q : ℕ} (hq : 0 < q) (w : TwoSplitArrayIndex q → ℝ) (s : TwoSplitArrayIndex q) :
    restore (fun p => w ((twoFreeIndexEquiv hq).symm p)) (splitArrayPosition (twoSplitInclude hq s)) = w s := by
  change restore (fun p => w ((twoFreeIndexEquiv hq).symm p)) ((twoFreeIndexEquiv hq) s).val = _
  rw [restore_free, Equiv.symm_apply_apply]

theorem two_restore_middle {q : ℕ} (hq : 0 < q) (w : TwoSplitArrayIndex q → ℝ) :
    leftRow (restore (fun p => w ((twoFreeIndexEquiv hq).symm p))) (2 * q) le_rfl =
      balancedMiddleRow hq (fun i => w (.inl i)) := by
  funext i
  by_cases hi : i.val = 0
  · have he : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [he, restore_two_middle_first hq]
    change (q : ℝ) - ∑ j : Fin (2 * q - 1), leftRow (restore (fun p => w ((twoFreeIndexEquiv hq).symm p)))
        (2 * q) le_rfl ⟨j.val + 1, by omega⟩ = (q : ℝ) - ∑ j, w (.inl j)
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact two_restore_split hq w (.inl j)
  · have h := two_restore_split hq w (.inl ⟨i.val - 1, by omega⟩)
    have he : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * q)) = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    change leftRow (restore (fun p => w ((twoFreeIndexEquiv hq).symm p))) (2 * q) le_rfl
      ⟨i.val - 1 + 1, by omega⟩ = w (.inl ⟨i.val - 1, by omega⟩) at h
    rw [he] at h
    simpa only [balancedMiddleRow, dite_eq_right hi] using h

theorem two_source_weight {q : ℕ} (hq : 0 < q) (delta : ℝ) (hd : 0 < delta)
    (w : TwoSplitArrayIndex q → ℝ) :
    (strictRegion 2 q).indicator (arrayDensity 2 q delta hd)
      (fun p => w ((twoFreeIndexEquiv hq).symm p)) = splitArrayWeight delta hd (balancedMiddleRow hq) w := by
  rw [source_density_triangular_factors, two_restore_middle hq]
  have hl : (fun p : LowerArrayIndex (2 * q) =>
      leftRow (restore (fun p => w ((twoFreeIndexEquiv hq).symm p))) p.1.val (by omega) p.2) =
        fun p => w (.inr (.inl p)) := by
    funext p
    exact two_restore_split hq w (.inr (.inl p))
  have hr : (fun p : LowerArrayIndex (2 * q) =>
      rightRow (restore (fun p => w ((twoFreeIndexEquiv hq).symm p))) p.1.val (by omega) p.2) =
        fun p => w (.inr (.inr p)) := by
    funext p
    exact two_restore_split hq w (.inr (.inr p))
  rw [hl, hr]
  rfl

/-- The second reduced integral in Lemma 3.5, with exactly 2q-1 free middle-row
variables and the original source coefficient on the left. -/
theorem leadingCoefficient_two_reduced {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 2 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) (2 * q)) *
        ∫⁻ t in {t | balancedMiddleRow hq t ∈ orderedUnitRegion (2 * q)},
          selbergKernel (2 / beta) (2 / beta) (2 / beta) (balancedMiddleRow hq t) := by
  rw [leadingCoefficient_eq_strictRegion, ← lintegral_indicator (isOpen_strictRegion 2 q).measurableSet,
    lintegral_reindex (twoFreeIndexEquiv hq)]
  simp_rw [two_source_weight hq]
  exact lintegral_splitArrayWeight (div_pos (by norm_num) hb) (balancedMiddleRow hq) (measurable_balancedMiddleRow hq)

end CBetaE.Continuous

end
