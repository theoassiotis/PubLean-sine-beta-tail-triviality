/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayCoordinateSplit
public import CBetaE.FiniteCoordinateTonelli

/-! # Product coordinates for a triangle with fixed top row -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

def lowerArrayInsert {m : ℕ} : Fin m ⊕ LowerArrayIndex m → LowerArrayIndex (m + 1)
  | .inl i => ⟨Fin.last m, i⟩
  | .inr ⟨r, i⟩ => ⟨r.castSucc, i⟩

theorem lowerArrayInsert_bijective (m : ℕ) : Function.Bijective (lowerArrayInsert (m := m)) := by
  constructor
  · intro a b h
    have hr := congrArg (fun p : LowerArrayIndex (m + 1) => p.1.val) h
    rcases a with i | ⟨r, i⟩ <;> rcases b with j | ⟨s, j⟩
    · have hi : i = j := by cases h; rfl
      exact congrArg Sum.inl hi
    · have := s.isLt; change m = s.val at hr; omega
    · have := r.isLt; change r.val = m at hr; omega
    · have he : r = s := Fin.ext hr
      subst s
      have hi : i = j := by cases h; rfl
      subst j
      rfl
  · rintro ⟨r, i⟩
    refine Fin.lastCases (motive := fun r => ∀ i : Fin r.val,
      ∃ a, lowerArrayInsert a = ⟨r, i⟩) (fun i => ⟨.inl i, rfl⟩)
        (fun r i => ⟨.inr ⟨r, i⟩, rfl⟩) r i

noncomputable def lowerArrayInsertEquiv (m : ℕ) :
    Fin m ⊕ LowerArrayIndex m ≃ LowerArrayIndex (m + 1) :=
  Equiv.ofBijective lowerArrayInsert (lowerArrayInsert_bijective m)

def lowerArrayTop {m : ℕ} (x : LowerArrayIndex (m + 1) → ℝ) : Fin m → ℝ :=
  fun i => x ⟨Fin.last m, i⟩

def lowerArrayTail {m : ℕ} (x : LowerArrayIndex (m + 1) → ℝ) : LowerArrayIndex m → ℝ :=
  fun ⟨r, i⟩ => x ⟨r.castSucc, i⟩

theorem measurable_lowerArrayTop (m : ℕ) : Measurable (@lowerArrayTop m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_lowerArrayTail (m : ℕ) : Measurable (@lowerArrayTail m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Nonnegative Tonelli in the literal triangular coordinate measure. -/
theorem lintegral_lowerArray {m : ℕ} (f : (LowerArrayIndex (m + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ y : Fin m → ℝ, ∫⁻ t : LowerArrayIndex m → ℝ,
      f (fun p => Sum.elim y t ((lowerArrayInsertEquiv m).symm p)) := by
  rw [lintegral_reindex (lowerArrayInsertEquiv m)]
  apply lintegral_sum_coordinates
  exact hf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

@[simp] theorem lowerArrayTop_insert {m : ℕ} (y : Fin m → ℝ) (t : LowerArrayIndex m → ℝ) :
    lowerArrayTop (fun p => Sum.elim y t ((lowerArrayInsertEquiv m).symm p)) = y := by
  funext i
  change Sum.elim y t ((lowerArrayInsertEquiv m).symm (lowerArrayInsertEquiv m (.inl i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem lowerArrayTail_insert {m : ℕ} (y : Fin m → ℝ) (t : LowerArrayIndex m → ℝ) :
    lowerArrayTail (fun p => Sum.elim y t ((lowerArrayInsertEquiv m).symm p)) = t := by
  funext ⟨r, i⟩
  change Sum.elim y t ((lowerArrayInsertEquiv m).symm (lowerArrayInsertEquiv m (.inr ⟨r, i⟩))) = t ⟨r, i⟩
  rw [Equiv.symm_apply_apply]
  rfl

end CBetaE.Continuous

end
