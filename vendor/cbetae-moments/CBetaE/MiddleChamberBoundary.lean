/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoCoefficientReduction
public import CBetaE.OrderedChamberBoundary

/-! # Closed and strict source middle-row chambers have the same measure -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE
open CBetaE.Continuous

noncomputable def balancedMiddleAffine {q : ℕ} (hq : 0 < q) :
    (Fin (2 * q - 1) → ℝ) →ᵃ[ℝ] (Fin (2 * q) → ℝ) :=
  AffineMap.pi (fun i => if hi : i.val = 0 then
    AffineMap.const ℝ (Fin (2 * q - 1) → ℝ) (q : ℝ) - ∑ j : Fin (2 * q - 1), AffineMap.proj j
    else AffineMap.proj ⟨i.val - 1, by omega⟩)

@[simp] theorem balancedMiddleAffine_apply {q : ℕ} (hq : 0 < q) (t : Fin (2 * q - 1) → ℝ) :
    balancedMiddleAffine hq t = balancedMiddleRow hq t := by
  have hsum (s : Finset (Fin (2 * q - 1))) :
      (∑ j ∈ s, (AffineMap.proj j : (Fin (2 * q - 1) → ℝ) →ᵃ[ℝ] ℝ)) t = ∑ j ∈ s, t j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, AffineMap.coe_add, Pi.add_apply, ih]
      rfl
  funext i
  simp only [balancedMiddleAffine, AffineMap.pi_apply]
  split_ifs with hi
  · simp [balancedMiddleRow, hi, hsum]
  · simp [balancedMiddleRow, hi]

theorem exists_balancedMiddle_interior {q : ℕ} (hq : 0 < q) :
    ∃ t : Fin (2 * q - 1) → ℝ, balancedMiddleRow hq t ∈ orderedUnitRegion (2 * q) := by
  let w : TwoSplitArrayIndex q → ℝ := fun s => centre 2 q ((twoFreeIndexEquiv hq) s)
  have hx : (fun p => w ((twoFreeIndexEquiv hq).symm p)) = centre 2 q := by
    funext p
    exact congrArg (centre 2 q) ((twoFreeIndexEquiv hq).apply_symm_apply p)
  refine ⟨fun i => w (.inl i), ?_⟩
  rw [← two_restore_middle hq w, hx]
  exact ((strictRegion_iff_middle (centre 2 q)).mp (centre_mem_strictRegion 2 q)).1

theorem balancedMiddle_chambers_ae_eq {q : ℕ} (hq : 0 < q) :
    {t | balancedMiddleRow hq t ∈ closedOrderedUnitRegion (2 * q)} =ᵐ[volume]
      {t | balancedMiddleRow hq t ∈ orderedUnitRegion (2 * q)} := by
  simpa only [balancedMiddleAffine_apply] using
    affine_orderedRegion_ae_eq (balancedMiddleAffine hq) (by
      simpa only [balancedMiddleAffine_apply] using exists_balancedMiddle_interior hq)

theorem exists_orderedUnitRegion (m : ℕ) : (orderedUnitRegion m).Nonempty := by
  let u : Fin m → ℝ := fun i => ((m : ℝ) - i.val) / ((m : ℝ) + 1)
  have hden : 0 < (m : ℝ) + 1 := by positivity
  refine ⟨u, ?_, ?_⟩
  · intro i j hij
    apply (div_lt_div_iff_of_pos_right hden).mpr
    exact sub_lt_sub_left (by exact_mod_cast hij) _
  · intro i
    have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := by positivity
    constructor
    · exact div_pos (by linarith) hden
    · exact (div_lt_one hden).mpr (by linarith)

theorem orderedUnit_chambers_ae_eq (m : ℕ) :
    closedOrderedUnitRegion m =ᵐ[volume] orderedUnitRegion m :=
  affine_orderedRegion_ae_eq (AffineMap.id ℝ (Fin m → ℝ)) (exists_orderedUnitRegion m)

end CBetaE

end
