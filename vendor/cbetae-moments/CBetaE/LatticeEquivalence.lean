/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternToGrid

/-! # The exact constrained lattice correspondence and finite sum transport -/

@[expose] public section

namespace CBetaE.Continuous

theorem naturalRestore_patternGrid {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) (p : SquareIndex (k * q)) :
    naturalRestore (patternGrid hN hq a) p = pairedSquare a.val p := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have he : (naturalRestore (patternGrid hN hq a) p : ℝ) = (pairedSquare a.val p : ℝ) := by
    rw [naturalRestore_cast hN, restore_patternGrid]
    unfold normalisedSquare
    field_simp
  exact_mod_cast he

theorem gridIPattern_patternGrid {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : IPattern N k q) : gridIPattern hN hq (patternGrid hN hq a) = a := by
  apply Subtype.ext
  apply pairedSquare_injective N (k * q)
  funext p
  change pairedSquare (gridPaired hN (patternGrid hN hq a)) p = _
  rw [pairedSquare_gridPaired, naturalRestore_patternGrid]

theorem patternGrid_gridIPattern {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (z : GridPoint N k q) : patternGrid hN hq (gridIPattern hN hq z) = z := by
  apply Subtype.ext
  funext p
  change (pairedSquare (gridPaired hN z) p.val : ℤ) = z.val p
  rw [pairedSquare_gridPaired]
  have he : (naturalRestore z p.val : ℤ) = integerRestore N z.val p.val :=
    Int.toNat_of_nonneg (integerRestore_bounds hN z p.val).1
  rw [he]
  simp only [integerRestore, dite_eq_right p.property]
  exact congrArg z.val (Subtype.ext rfl)

/-- Every discrete constrained array corresponds to exactly one integer free-coordinate
vector in the scaled continuous region, for every positive denominator. -/
noncomputable def patternGridEquiv {N k q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    IPattern N k q ≃ GridPoint N k q where
  toFun := patternGrid hN hq
  invFun := gridIPattern hN hq
  left_inv := gridIPattern_patternGrid hN hq
  right_inv := patternGrid_gridIPattern hN hq

instance {N k q : ℕ} [NeZero N] [NeZero q] : Finite (GridPoint N k q) :=
  Finite.of_equiv (IPattern N k q)
    (patternGridEquiv (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne q)))

noncomputable instance {N k q : ℕ} [NeZero N] [NeZero q] : Fintype (GridPoint N k q) :=
  Fintype.ofFinite _

theorem sum_grid_eq_sum_patterns {N k q : ℕ} [NeZero N] [NeZero q]
    (hN : 0 < N) (hq : 0 < q) (f : IPattern N k q → ℝ) :
    ∑ z : GridPoint N k q, f (gridIPattern hN hq z) = ∑ a : IPattern N k q, f a :=
  Equiv.sum_comp (patternGridEquiv hN hq).symm f

/-- Proposition 2.8 expressed on the exact grid; the only external input remains Matsumoto. -/
theorem moment_eq_grid_sum {N k q : ℕ} [NeZero N] [NeZero q]
    (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) {beta : ℝ} (hb : 0 < beta)
    (hM : ∀ t : Fin k → Angle,
      (mixedMoment (N := N) q beta hb t : ℂ) = jackMomentIntegrand N k q beta hb t) :
    cbetaMoment N k q beta hb = ∑ z : GridPoint N k q,
      (gridIPattern hN hq z).val.weight (2 / beta) := by
  exact (proposition_2_8 N k q hN hk hq hb hM).trans
    (sum_grid_eq_sum_patterns hN hq (fun a => a.val.weight (2 / beta))).symm

end CBetaE.Continuous

end
