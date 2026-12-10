/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BlockFaceProjection
public import CBetaE.FiniteCoordinateTonelli

/-! # Separating normal and tangential coordinates of the diagonal-block face -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Classical

namespace CBetaE.Continuous

abbrev BlockFreeIndex (k q : ℕ) := {p : FreeIndex k q // IsDiagonalBlock q p.val}
abbrev NormalFreeIndex (k q : ℕ) := {p : FreeIndex k q // ¬ IsDiagonalBlock q p.val}
abbrev OffSquareIndex (k q : ℕ) := {p : SquareIndex (k * q) // ¬ IsDiagonalBlock q p}
abbrev BlockSquareIndex (k q : ℕ) := {p : SquareIndex (k * q) // IsDiagonalBlock q p}

noncomputable def joinBlockFace {k q : ℕ} (z : BlockFreeIndex k q → ℝ) (u : NormalFreeIndex k q → ℝ) : FreeIndex k q → ℝ :=
  fun p => if h : IsDiagonalBlock q p.val then z ⟨p, h⟩ else u ⟨p, h⟩

noncomputable def joinBlockFaceAffine {k q : ℕ} (z : BlockFreeIndex k q → ℝ) :
    (NormalFreeIndex k q → ℝ) →ᵃ[ℝ] (FreeIndex k q → ℝ) :=
  AffineMap.pi (fun p => if h : IsDiagonalBlock q p.val then AffineMap.const ℝ _ (z ⟨p, h⟩)
    else AffineMap.proj ⟨p, h⟩)

@[simp] theorem joinBlockFaceAffine_apply {k q : ℕ} (z : BlockFreeIndex k q → ℝ) (u : NormalFreeIndex k q → ℝ) :
    joinBlockFaceAffine z u = joinBlockFace z u := by
  funext p
  simp only [joinBlockFaceAffine, AffineMap.pi_apply, joinBlockFace]
  split_ifs <;> rfl

noncomputable def normalFaceBase (k q : ℕ) : NormalFreeIndex k q → ℝ :=
  fun p => blockClipValue (p.val.val.1.val / q) (p.val.val.2.val / q) 0

noncomputable def normalCentre (k q : ℕ) : NormalFreeIndex k q → ℝ := fun p => centre k q p.val
noncomputable def blockCentre (k q : ℕ) : BlockFreeIndex k q → ℝ := fun p => centre k q p.val

@[simp] theorem joinBlockFace_centre (k q : ℕ) : joinBlockFace (blockCentre k q) (normalCentre k q) = centre k q := by
  funext p
  unfold joinBlockFace
  split_ifs <;> rfl

/-- Setting the normal coordinates to the binary base is exactly the already
proved source face projection, for every tangential parameter. -/
theorem joinBlockFace_base {k q : ℕ} (z : BlockFreeIndex k q → ℝ) (u : NormalFreeIndex k q → ℝ) :
    joinBlockFace z (normalFaceBase k q) = blockFace (joinBlockFace z u) := by
  funext p
  change _ = blockFaceArray q (restore (joinBlockFace z u)) p.val
  by_cases h : IsDiagonalBlock q p.val
  · have he : p.val.1.val / q = p.val.2.val / q := h
    simp only [joinBlockFace, dite_eq_left h, blockFaceArray, blockClipValue, ite_eq_left he, restore_free]
  · have hn : p.val.1.val / q ≠ p.val.2.val / q := h
    simp only [joinBlockFace, dite_eq_right h, blockFaceArray, normalFaceBase, blockClipValue, ite_eq_right hn]

theorem continuous_joinBlockFace (k q : ℕ) :
    Continuous (fun p : (BlockFreeIndex k q → ℝ) × (NormalFreeIndex k q → ℝ) => joinBlockFace p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold joinBlockFace
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

noncomputable def faceParameterRegion (k q : ℕ) : Set (BlockFreeIndex k q → ℝ) :=
  {z | joinBlockFace z (normalCentre k q) ∈ strictRegion k q}

theorem isOpen_faceParameterRegion (k q : ℕ) : IsOpen (faceParameterRegion k q) := by
  have hc : Continuous (fun z : BlockFreeIndex k q → ℝ => joinBlockFace z (normalCentre k q)) := by
    apply continuous_pi
    intro p
    unfold joinBlockFace
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact (isOpen_strictRegion k q).preimage hc

theorem faceParameterRegion_nonempty (k q : ℕ) : (faceParameterRegion k q).Nonempty :=
  ⟨blockCentre k q, by simpa only [faceParameterRegion, Set.mem_ofPred_eq, joinBlockFace_centre] using centre_mem_strictRegion k q⟩

theorem volume_faceParameterRegion_pos (k q : ℕ) : 0 < volume (faceParameterRegion k q) :=
  (isOpen_faceParameterRegion k q).measure_pos volume (faceParameterRegion_nonempty k q)

theorem joinBlockFace_base_mem_region {k q : ℕ} (hq : 0 < q) {z : BlockFreeIndex k q → ℝ}
    (hz : z ∈ faceParameterRegion k q) : joinBlockFace z (normalFaceBase k q) ∈ region k q := by
  rw [joinBlockFace_base z (normalCentre k q)]
  exact blockFace_mem_region hq (strictRegion_subset_region k q hz)

noncomputable def blockFaceIndexEquiv (k q : ℕ) : NormalFreeIndex k q ⊕ BlockFreeIndex k q ≃ FreeIndex k q where
  toFun s := match s with | .inl p => p.val | .inr p => p.val
  invFun p := if h : IsDiagonalBlock q p.val then .inr ⟨p, h⟩ else .inl ⟨p, h⟩
  left_inv p := by
    cases p with
    | inl p =>
      change ((if h : IsDiagonalBlock q p.val.val then Sum.inr ⟨p.val, h⟩ else Sum.inl ⟨p.val, h⟩) : NormalFreeIndex k q ⊕ BlockFreeIndex k q) = Sum.inl p
      rw [dite_eq_right p.property]
    | inr p =>
      change ((if h : IsDiagonalBlock q p.val.val then Sum.inr ⟨p.val, h⟩ else Sum.inl ⟨p.val, h⟩) : NormalFreeIndex k q ⊕ BlockFreeIndex k q) = Sum.inr p
      rw [dite_eq_left p.property]
  right_inv p := by dsimp only; split_ifs <;> rfl

/-- Tonelli in the unchanged source free-coordinate measure. -/
theorem lintegral_joinBlockFace (k q : ℕ) (f : (FreeIndex k q → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ z : BlockFreeIndex k q → ℝ, ∫⁻ u : NormalFreeIndex k q → ℝ, f (joinBlockFace z u) := by
  rw [CBetaE.lintegral_reindex (blockFaceIndexEquiv k q)]
  have hm : Measurable (fun w : NormalFreeIndex k q ⊕ BlockFreeIndex k q → ℝ =>
      f (fun p => w ((blockFaceIndexEquiv k q).symm p))) :=
    hf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [CBetaE.lintegral_sum_coordinates _ hm]
  have he (u : NormalFreeIndex k q → ℝ) (z : BlockFreeIndex k q → ℝ) :
      (fun p => Sum.elim u z ((blockFaceIndexEquiv k q).symm p)) = joinBlockFace z u := by
    funext p
    by_cases h : IsDiagonalBlock q p.val <;> simp [blockFaceIndexEquiv, joinBlockFace, h]
  simp_rw [he]
  have hp : Measurable (fun p : (BlockFreeIndex k q → ℝ) × (NormalFreeIndex k q → ℝ) => f (joinBlockFace p.1 p.2)) :=
    hf.comp (continuous_joinBlockFace k q).measurable
  exact (lintegral_lintegral_swap hp.aemeasurable).symm

end CBetaE.Continuous

end
