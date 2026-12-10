/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.MomentWeightIdentity

/-!
# Finiteness of the constrained pattern spaces

Entries are encoded by finite bounded coordinates. The resulting finite sums
are genuine sums over every pattern, not over an arbitrary enumeration.
-/

@[expose] public section

namespace CBetaE

namespace RectangularPattern

/-- A faithful finite-coordinate encoding using the proved top-row bounds. -/
def boundedCoordinates {N m : ℕ} (a : RectangularPattern N m) :
    (r : Fin (2 * m + 1)) → Fin r.val → Fin (N + 1) :=
  fun r i => ⟨a.row r.val (by omega) i,
    Nat.lt_succ_of_le (a.entry_le r.val i.val (by omega) i.isLt)⟩

theorem boundedCoordinates_injective (N m : ℕ) :
    Function.Injective (boundedCoordinates (N := N) (m := m)) := by
  intro a b hab
  apply RectangularPattern.ext
  apply GTPattern.ext
  intro r hr i
  exact congrArg Fin.val (congrFun (congrFun hab ⟨r, by omega⟩) i)

instance (N m : ℕ) : Finite (RectangularPattern N m) :=
  Finite.of_injective boundedCoordinates (boundedCoordinates_injective N m)

noncomputable instance (N m : ℕ) : Fintype (RectangularPattern N m) := Fintype.ofFinite _

end RectangularPattern

instance (N m : ℕ) : Finite (PairedPattern N m) :=
  Finite.of_equiv (RectangularPattern N m) (rectangularEquivPaired N m)

noncomputable instance (N m : ℕ) : Fintype (PairedPattern N m) := Fintype.ofFinite _

instance (N k q : ℕ) : Finite (JPattern N k q) := by
  unfold JPattern
  infer_instance

noncomputable instance (N k q : ℕ) : Fintype (JPattern N k q) := Fintype.ofFinite _

instance (N k q : ℕ) : Finite (IPattern N k q) := by
  unfold IPattern
  infer_instance

noncomputable instance (N k q : ℕ) : Fintype (IPattern N k q) := Fintype.ofFinite _

/-- Count equality for the two finite pattern carriers. -/
theorem moment_pattern_card (N k q : ℕ) :
    Fintype.card (JPattern N k q) = Fintype.card (IPattern N k q) :=
  Fintype.card_congr (momentPatternEquiv N k q)

end CBetaE

end
