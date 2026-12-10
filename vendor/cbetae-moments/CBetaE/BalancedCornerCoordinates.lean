/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoCoefficientReduction
public import CBetaE.TraceCoordinates

/-! # Exact coordinates at the balanced endpoint corner -/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace CBetaE
open CBetaE.Continuous

def cornerTailPosition (n : ℕ) : Fin n ⊕ Fin (n + 1) → Fin (2 * (n + 1) - 1)
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨n + j.val, by omega⟩

theorem cornerTailPosition_bijective (n : ℕ) : Function.Bijective (cornerTailPosition n) := by
  constructor
  · intro a b hab
    have h := congrArg Fin.val hab
    rcases a with a | a <;> rcases b with b | b <;> dsimp [cornerTailPosition] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · have := a.isLt; omega
    · have := b.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i
    by_cases hi : i.val < n
    · exact ⟨.inl ⟨i.val, hi⟩, Fin.ext rfl⟩
    · exact ⟨.inr ⟨i.val - n, by omega⟩, Fin.ext (by dsimp [cornerTailPosition]; omega)⟩

noncomputable def cornerTailEquiv (n : ℕ) : Fin n ⊕ Fin (n + 1) ≃ Fin (2 * (n + 1) - 1) :=
  Equiv.ofBijective (cornerTailPosition n) (cornerTailPosition_bijective n)

def cornerFullPosition (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → Fin (2 * (n + 1))
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨(n + 1) + j.val, by omega⟩

theorem cornerFullPosition_bijective (n : ℕ) : Function.Bijective (cornerFullPosition n) := by
  constructor
  · intro a b hab
    have h := congrArg Fin.val hab
    rcases a with a | a <;> rcases b with b | b <;> dsimp [cornerFullPosition] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · have := a.isLt; omega
    · have := b.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i
    by_cases hi : i.val < n + 1
    · exact ⟨.inl ⟨i.val, hi⟩, Fin.ext rfl⟩
    · exact ⟨.inr ⟨i.val - (n + 1), by omega⟩, Fin.ext (by dsimp [cornerFullPosition]; omega)⟩

noncomputable def cornerFullEquiv (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * (n + 1)) :=
  Equiv.ofBijective (cornerFullPosition n) (cornerFullPosition_bijective n)

@[simp] theorem cornerFullEquiv_apply (n : ℕ) (i : Fin (n + 1) ⊕ Fin (n + 1)) :
    cornerFullEquiv n i = cornerFullPosition n i := rfl

noncomputable def cornerRow (n : ℕ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) : Fin (2 * (n + 1)) → ℝ :=
  fun i => Sum.elim (fun j => 1 - traceRow (∑ k, v k) u j) v ((cornerFullEquiv n).symm i)

@[simp] theorem cornerRow_left (n : ℕ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cornerRow n u v (cornerFullPosition n (.inl i)) = 1 - traceRow (∑ k, v k) u i := by
  change Sum.elim _ _ ((cornerFullEquiv n).symm ((cornerFullEquiv n) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem cornerRow_right (n : ℕ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cornerRow n u v (cornerFullPosition n (.inr i)) = v i := by
  change Sum.elim _ _ ((cornerFullEquiv n).symm ((cornerFullEquiv n) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem sum_cornerRow (n : ℕ) (u : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    ∑ i, cornerRow n u v i = (n + 1 : ℕ) := by
  rw [← (cornerFullEquiv n).sum_comp (cornerRow n u v), Fintype.sum_sum_type]
  simp only [show ∀ i, (cornerFullEquiv n) i = cornerFullPosition n i from fun _ => rfl,
    cornerRow_left, cornerRow_right, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_traceRow]
  ring

noncomputable def cornerFlip (n : ℕ) (w : Fin n ⊕ Fin (n + 1) → ℝ) : Fin n ⊕ Fin (n + 1) → ℝ :=
  Sum.elim (fun i => 1 - w (.inl i)) (fun i => w (.inr i))

noncomputable def cornerSourceCoordinates (n : ℕ) (w : Fin n ⊕ Fin (n + 1) → ℝ) : Fin (2 * (n + 1) - 1) → ℝ :=
  fun i => cornerFlip n w ((cornerTailEquiv n).symm i)

theorem lintegral_cornerSourceCoordinates (n : ℕ)
    (f : (Fin (2 * (n + 1) - 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t) = ∫⁻ w, f (cornerSourceCoordinates n w) := by
  rw [lintegral_reindex (cornerTailEquiv n)]
  have hg : Measurable (fun w : Fin n ⊕ Fin (n + 1) → ℝ => f (fun i => w ((cornerTailEquiv n).symm i))) :=
    hf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hm : MeasurePreserving (cornerFlip n) volume volume := by
    let a : (Fin n ⊕ Fin (n + 1)) → ℝ → ℝ := Sum.elim (fun _ x => 1 - x) (fun _ x => x)
    have ha (i) : MeasurePreserving (a i) volume volume := by
      cases i
      · exact volume.measurePreserving_sub_left 1
      · exact MeasurePreserving.id volume
    have he : cornerFlip n = fun w i => a i (w i) := by
      funext w i
      cases i <;> rfl
    rw [he]
    exact volume_preserving_pi ha
  exact (hm.lintegral_comp hg).symm

theorem balancedMiddleRow_eq_of_sum {q : ℕ} (hq : 0 < q) (z : Fin (2 * q) → ℝ)
    (hz : ∑ i, z i = (q : ℝ)) :
    balancedMiddleRow hq (fun i : Fin (2 * q - 1) => z ⟨i.val + 1, by omega⟩) = z := by
  funext i
  unfold balancedMiddleRow
  split_ifs with hi
  · have he : i = (⟨0, by omega⟩ : Fin (2 * q)) := Fin.ext hi
    rw [he]
    rw [sum_fin_pred (by omega : 0 < 2 * q)] at hz
    linarith
  · have he : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * q)) = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact congrArg z he

theorem balancedMiddleRow_cornerCoordinates (n : ℕ) (w : Fin n ⊕ Fin (n + 1) → ℝ) :
    balancedMiddleRow (by omega : 0 < n + 1) (cornerSourceCoordinates n w) =
      cornerRow n (fun i => w (.inl i)) (fun i => w (.inr i)) := by
  have ht : cornerSourceCoordinates n w = fun i : Fin (2 * (n + 1) - 1) =>
      cornerRow n (fun i => w (.inl i)) (fun i => w (.inr i)) ⟨i.val + 1, by omega⟩ := by
    funext i
    obtain ⟨s, rfl⟩ := (cornerTailEquiv n).surjective i
    rw [cornerSourceCoordinates, Equiv.symm_apply_apply]
    rcases s with j | j
    · have he : (⟨((cornerTailEquiv n) (.inl j)).val + 1, by omega⟩ : Fin (2 * (n + 1))) =
          cornerFullPosition n (.inl j.succ) := Fin.ext rfl
      rw [he, cornerRow_left, traceRow_succ]
      rfl
    · have he : (⟨((cornerTailEquiv n) (.inr j)).val + 1, by omega⟩ : Fin (2 * (n + 1))) =
          cornerFullPosition n (.inr j) := by apply Fin.ext; dsimp [cornerTailEquiv, cornerTailPosition, cornerFullPosition]; omega
      rw [he, cornerRow_right]
      rfl
  rw [ht, balancedMiddleRow_eq_of_sum _ _ (sum_cornerRow n _ _)]

end CBetaE

end
