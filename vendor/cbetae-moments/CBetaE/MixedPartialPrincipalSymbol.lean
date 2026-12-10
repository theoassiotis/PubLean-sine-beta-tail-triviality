/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FiniteDifferencePrincipalSymbol
public import Mathlib.Data.Finset.NoncommProd

/-! # Mixed coordinate derivatives as the principal symbols of finite differences -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem partialLinearMaps_commute {n : ℕ} (i j : Fin n) :
    Commute (MvPolynomial.pderiv (R := ℝ) i).toLinearMap (MvPolynomial.pderiv j).toLinearMap := by
  apply LinearMap.ext
  intro p
  exact MvPolynomial.pderiv_comm i j p

noncomputable def mixedPartial {n : ℕ} (s : Finset (Fin n)) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  s.noncommProd (fun i => (MvPolynomial.pderiv (R := ℝ) i).toLinearMap)
    (fun i _ j _ _ => partialLinearMaps_commute i j)

set_option backward.isDefEq.respectTransparency false in
theorem mixedPartial_empty {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : mixedPartial ∅ p = p := by
  rw [mixedPartial, noncommProd_empty]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem mixedPartial_insert {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (p : MvPolynomial (Fin n) ℝ) :
    mixedPartial (insert i s) p = MvPolynomial.pderiv i (mixedPartial s p) := by
  rw [mixedPartial, noncommProd_insert_of_notMem _ _ _ _ hi]
  rfl

theorem homogeneousComponent_subsetDifference {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) (hs : s.card ≤ d) :
    MvPolynomial.homogeneousComponent (d - s.card) (subsetDifference s p) =
      mixedPartial s (MvPolynomial.homogeneousComponent d p) := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty, Nat.sub_zero, subsetDifference_empty, mixedPartial_empty]
  | @insert i s hi ih =>
    have hcard : s.card ≤ d := by rw [card_insert_of_notMem hi] at hs; omega
    have hb := (subsetDifference_degree_control s p d hp).2
    rw [subsetDifference_insert s i hi, card_insert_of_notMem hi,
      show d - (s.card + 1) = (d - s.card) - 1 by omega,
      homogeneousComponent_sub_singletonShift i (subsetDifference s p) (d - s.card) hb,
      ih hcard, mixedPartial_insert s i hi]

theorem mixedPartial_eq_zero_of_card_gt {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.IsHomogeneous d) (hs : d < s.card) :
    mixedPartial s p = 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty, not_lt_zero] at hs
  | @insert i s hi ih =>
    rw [mixedPartial_insert s i hi]
    by_cases hsmall : d < s.card
    · rw [ih hsmall, map_zero]
    · have hc : s.card = d := by rw [card_insert_of_notMem hi] at hs; omega
      have he := homogeneousComponent_subsetDifference s p d hp.totalDegree_le (by omega)
      rw [hc, Nat.sub_self, MvPolynomial.homogeneousComponent_zero,
        MvPolynomial.homogeneousComponent_eq_self hp] at he
      rw [← he, MvPolynomial.pderiv_C]

end CBetaE

end
