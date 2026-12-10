/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BlockFaceDimension
public import CBetaE.SourceEndpointLower
public import CBetaE.NonpositiveAffinePowers

/-! # The transverse endpoint singularity along the diagonal-block face -/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE.Continuous

abbrev NormalEndpointIndex (k q : ℕ) := (OffSquareIndex k q × Bool) ⊕ GapIndex (k * q)

noncomputable def normalEndpointGap {k q : ℕ} (z : BlockFreeIndex k q → ℝ) :
    NormalEndpointIndex k q → ((NormalFreeIndex k q → ℝ) →ᵃ[ℝ] ℝ)
  | .inl (p, false) => (restoreAffineEntry p.val).comp (joinBlockFaceAffine z)
  | .inl (p, true) => AffineMap.const ℝ _ 1 - (restoreAffineEntry p.val).comp (joinBlockFaceAffine z)
  | .inr a => (gapAffine k q a).comp (joinBlockFaceAffine z)

def normalEndpointPower (k q : ℕ) (delta : ℝ) : NormalEndpointIndex k q → ℝ
  | .inl _ => delta - 1
  | .inr _ => 0

@[simp] theorem normalEndpointGap_lower {k q : ℕ} (z : BlockFreeIndex k q → ℝ)
    (p : OffSquareIndex k q) (u : NormalFreeIndex k q → ℝ) :
    normalEndpointGap z (.inl (p, false)) u = restore (joinBlockFace z u) p.val := by
  simp only [normalEndpointGap, AffineMap.comp_apply, joinBlockFaceAffine_apply, restoreAffineEntry_apply]

@[simp] theorem normalEndpointGap_upper {k q : ℕ} (z : BlockFreeIndex k q → ℝ)
    (p : OffSquareIndex k q) (u : NormalFreeIndex k q → ℝ) :
    normalEndpointGap z (.inl (p, true)) u = 1 - restore (joinBlockFace z u) p.val := by
  simp only [normalEndpointGap, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
    AffineMap.comp_apply, joinBlockFaceAffine_apply, restoreAffineEntry_apply]

@[simp] theorem normalEndpointGap_aux {k q : ℕ} (z : BlockFreeIndex k q → ℝ)
    (a : GapIndex (k * q)) (u : NormalFreeIndex k q → ℝ) :
    normalEndpointGap z (.inr a) u = gapAffine k q a (joinBlockFace z u) := by
  simp only [normalEndpointGap, AffineMap.comp_apply, joinBlockFaceAffine_apply]

theorem normalEndpointGap_pos_iff {k q : ℕ} (z : BlockFreeIndex k q → ℝ) (u : NormalFreeIndex k q → ℝ) :
    (∀ a, 0 < normalEndpointGap z a u) ↔ joinBlockFace z u ∈ strictRegion k q := by
  constructor
  · intro h
    exact (mem_strictRegion_iff_gaps _).mpr fun a => by simpa only [normalEndpointGap_aux] using h (.inr a)
  · intro h a
    rcases a with ⟨p, b⟩ | a
    · cases b
      · simpa only [normalEndpointGap_lower] using (h.1 p.val).1
      · simpa only [normalEndpointGap_upper] using sub_pos.mpr (h.1 p.val).2
    · simpa only [normalEndpointGap_aux] using (mem_strictRegion_iff_gaps _).mp h a

theorem normalEndpointGap_nonneg {k q : ℕ} (z : BlockFreeIndex k q → ℝ) (u : NormalFreeIndex k q → ℝ)
    (hu : joinBlockFace z u ∈ region k q) : ∀ a, 0 ≤ normalEndpointGap z a u := by
  rintro (⟨p, b⟩ | a)
  · cases b
    · simpa only [normalEndpointGap_lower] using (hu.1 p.val).1
    · simpa only [normalEndpointGap_upper] using sub_nonneg.mpr (hu.1 p.val).2
  · simpa only [normalEndpointGap_aux] using (mem_region_iff_gaps _).mp hu a

theorem normalEndpointPower_nonpos (k q : ℕ) {delta : ℝ} (hd : delta ≤ 1) :
    ∀ a, normalEndpointPower k q delta a ≤ 0 := by
  intro a
  cases a <;> dsimp only [normalEndpointPower] <;> linarith

theorem normalEndpoint_product_eq {k q : ℕ} (delta : ℝ) (z : BlockFreeIndex k q → ℝ)
    (u : NormalFreeIndex k q → ℝ) (hu : joinBlockFace z u ∈ strictRegion k q) :
    affinePowerProduct (normalEndpointGap z) (normalEndpointPower k q delta) u =
      offEndpointProduct k q delta (joinBlockFace z u) := by
  unfold affinePowerProduct
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
    normalEndpointPower, Real.rpow_zero, Finset.prod_const_one, mul_one,
    normalEndpointGap_lower, normalEndpointGap_upper]
  unfold offEndpointProduct
  apply Finset.prod_congr rfl
  intro p _
  rw [Real.mul_rpow (hu.1 p.val).1.le (sub_pos.mpr (hu.1 p.val).2).le]
  ring

theorem restored_normalFaceBase_binary {k q : ℕ} (hq : 0 < q) (z : BlockFreeIndex k q → ℝ)
    (p : OffSquareIndex k q) :
    restore (joinBlockFace z (normalFaceBase k q)) p.val = 0 ∨
      restore (joinBlockFace z (normalFaceBase k q)) p.val = 1 := by
  rw [joinBlockFace_base z (normalCentre k q), restore_blockFace hq]
  unfold blockFaceArray blockClipValue
  have hp : p.val.1.val / q ≠ p.val.2.val / q := p.property
  rw [ite_eq_right hp]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Each off-block entry supplies one, and only one, vanishing endpoint factor.
All source-domain auxiliary gaps carry exponent zero. -/
theorem normalEndpoint_degree {k q : ℕ} (hq : 0 < q) (delta : ℝ) (z : BlockFreeIndex k q → ℝ) :
    (∑ a, if normalEndpointGap z a (normalFaceBase k q) = 0 then normalEndpointPower k q delta a else 0) =
      (Fintype.card (OffSquareIndex k q) : ℝ) * (delta - 1) := by
  have hpair (p : OffSquareIndex k q) :
      (∑ b : Bool, if normalEndpointGap z (.inl (p, b)) (normalFaceBase k q) = 0 then delta - 1 else 0) = delta - 1 := by
    rw [Fintype.sum_bool]
    rcases restored_normalFaceBase_binary hq z p with h | h <;>
      simp only [normalEndpointGap_lower, normalEndpointGap_upper, h] <;> norm_num
  rw [Fintype.sum_sum_type]
  simp only [normalEndpointPower, ite_self, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  simp_rw [hpair]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The dimension and singular degree are compared in the transverse coordinate
space, rather than on a measure-zero slice of the ambient coefficient integral. -/
theorem normalEndpoint_bad_degree {k q : ℕ} (hq : 0 < q) (hk : 2 ≤ k) {delta : ℝ}
    (hcrit : delta * (k * q ^ 2 : ℕ) ≤ 1) (z : BlockFreeIndex k q → ℝ) :
    (∑ a, if normalEndpointGap z a (normalFaceBase k q) = 0 then normalEndpointPower k q delta a else 0) +
      Fintype.card (NormalFreeIndex k q) ≤ 0 := by
  rw [normalEndpoint_degree hq]
  have hc : (Fintype.card (NormalFreeIndex k q) : ℝ) + (k - 1 : ℕ) = Fintype.card (OffSquareIndex k q) :=
    by exact_mod_cast normal_codimension hq (by omega : 0 < k)
  have hR : (Fintype.card (OffSquareIndex k q) : ℝ) = (k * q ^ 2 : ℕ) * (k - 1 : ℕ) :=
    by exact_mod_cast card_offSquareIndex (k := k) hq
  have hnon : 0 ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcrit hnon
  rw [hR] at hc ⊢
  nlinarith only [hc, hmul]

end CBetaE.Continuous

end
