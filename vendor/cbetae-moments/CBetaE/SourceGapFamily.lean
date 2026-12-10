/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.EdgeGapAtoms
public import CBetaE.StrictRows

/-! # The complete affine-gap family of the source density

The last summand includes every bounding and adjacent gap with exponent zero.
It does not change the density, and ensures comparison balls stay in the region.
-/

@[expose] public section

namespace CBetaE.Continuous

noncomputable def extendedRightAffineEntry {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) :
    Fin (r + 2) → ((FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ) :=
  Fin.cons (AffineMap.const ℝ _ 1) (Fin.snoc (rightAffineEntry r hr) (AffineMap.const ℝ _ 0))

theorem extendedRightAffineEntry_apply {k q : ℕ} (r : ℕ) (hr : r ≤ k * q)
    (i : Fin (r + 2)) (x : FreeIndex k q → ℝ) :
    extendedRightAffineEntry r hr i x = edgeExtension (rightRow (restore x) r hr) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [extendedRightAffineEntry, edgeExtension, Fin.cons_succ, Fin.snoc_last,
        AffineMap.const_apply]
    · simp only [extendedRightAffineEntry, edgeExtension, Fin.cons_succ, Fin.snoc_castSucc,
        rightAffineEntry_apply]

abbrev SourceGapIndex (k q : ℕ) :=
  ((r : Fin (k * q)) × EdgeAtom r.val) ⊕
    ((r : Fin (k * q)) × EdgeAtom (r.val + 1)) ⊕ GapIndex (k * q)

noncomputable def sourceGap (k q : ℕ) :
    SourceGapIndex k q → ((FreeIndex k q → ℝ) →ᵃ[ℝ] ℝ)
  | .inl ⟨r, a⟩ => edgeGap (leftAffineEntry r.val (by omega))
      (leftAffineEntry (r.val + 1) r.isLt) a
  | .inr (.inl ⟨r, a⟩) => edgeGap (rightAffineEntry (r.val + 1) r.isLt)
      (extendedRightAffineEntry r.val (by omega)) a
  | .inr (.inr a) => gapAffine k q a

def sourcePower (k q : ℕ) (delta : ℝ) : SourceGapIndex k q → ℝ
  | .inl ⟨_r, a⟩ => edgePower delta a
  | .inr (.inl ⟨_r, a⟩) => edgePower delta a
  | .inr (.inr _a) => 0

theorem sourceGap_nonneg {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ region k q) (a : SourceGapIndex k q) : 0 ≤ sourceGap k q a x := by
  rcases a with ⟨r, a⟩ | (⟨r, a⟩ | a)
  · apply edgeGap_nonneg
    · simpa only [leftAffineEntry_apply] using leftRow_antitone hx r.val (by omega)
    · simpa only [leftAffineEntry_apply] using hx.2.1 r.val r.isLt
  · apply edgeGap_nonneg
    · simpa only [rightAffineEntry_apply] using rightRow_antitone hx (r.val + 1) r.isLt
    · simpa only [rightAffineEntry_apply, extendedRightAffineEntry_apply] using
        interlaces_edgeExtension (hx.2.2 r.val r.isLt) (fun _i => hx.1 _)
  · exact (mem_region_iff_gaps x).mp hx a

theorem sourceGap_pos {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q) (a : SourceGapIndex k q) : 0 < sourceGap k q a x := by
  rcases a with ⟨r, a⟩ | (⟨r, a⟩ | a)
  · apply edgeGap_pos
    · simpa only [leftAffineEntry_apply] using leftRow_strictAnti hx r.val (by omega)
    · simpa only [leftAffineEntry_apply] using hx.2.1 r.val r.isLt
  · apply edgeGap_pos
    · simpa only [rightAffineEntry_apply] using rightRow_strictAnti hx (r.val + 1) r.isLt
    · simpa only [rightAffineEntry_apply, extendedRightAffineEntry_apply] using
        rightRow_strictly_interlaces_extension hx r.val r.isLt
  · exact (mem_strictRegion_iff_gaps x).mp hx a

theorem sourceGap_centre_pos (k q : ℕ) (a : SourceGapIndex k q) :
    0 < sourceGap k q a (centre k q) := sourceGap_pos (centre_mem_strictRegion k q) a

theorem strictRegion_of_sourceGap_pos {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : ∀ a, 0 < sourceGap k q a x) : x ∈ strictRegion k q :=
  (mem_strictRegion_iff_gaps x).mpr (fun a => hx (.inr (.inr a)))

end CBetaE.Continuous

end
