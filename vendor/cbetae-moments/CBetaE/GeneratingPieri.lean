/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ConjugateStripPaths
public import CBetaE.JackElementaryPieri
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Generating elementary Pieri over every valid vertical strip -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

def allStripsDegreeEquiv {n : ℕ} (top : Signature n) :
    (Σ r : Fin (n + 1), top.StripIndex r.val) ≃ top.AllStrips where
  toFun p := ⟨p.2.val, p.2.property.2⟩
  invFun s := ⟨⟨s.val.card, by
    have h := card_le_card (subset_univ s.val)
    simp only [card_univ, Fintype.card_fin] at h
    omega⟩, ⟨s.val, rfl, s.property⟩⟩
  left_inv := by
    rintro ⟨⟨r, hr⟩, s, hc, hs⟩
    dsimp only
    change s.card = r at hc
    subst r
    rfl
  right_inv _ := rfl

theorem sum_allStrips_by_card {R : Type*} [AddCommMonoid R] {n : ℕ}
    (top : Signature n) (f : top.AllStrips → R) :
    (∑ s : top.AllStrips, f s) =
      ∑ r : Fin (n + 1), ∑ s : top.StripIndex r.val, f ⟨s.val, s.property.2⟩ := by
  have h := Fintype.sum_equiv (allStripsDegreeEquiv top)
    (fun p : (Σ r : Fin (n + 1), top.StripIndex r.val) => f ⟨p.2.val, p.2.property.2⟩)
    f (fun _ => rfl)
  rw [Fintype.sum_sigma] at h
  exact h.symm

theorem prod_one_add_eq_sum_esymm {R : Type*} [CommRing R] {n : ℕ}
    (coeff : ℝ →+* R) (x : Fin n → R) (t : R) :
    (∏ i, (1 + x i * t)) = ∑ r : Fin (n + 1),
      MvPolynomial.eval₂ coeff x (MvPolynomial.esymm (Fin n) ℝ r.val) * t ^ r.val := by
  have hmap : ∀ s ∈ (univ : Finset (Fin n)).powerset, s.card ∈ range (n + 1) := by
    intro s hs
    have h := card_le_card (mem_powerset.mp hs)
    simp only [card_univ, Fintype.card_fin] at h
    exact mem_range.mpr (by omega)
  rw [prod_one_add, ← sum_fiberwise_of_maps_to hmap (fun s => ∏ i ∈ s, x i * t)]
  rw [← Finset.sum_range (fun r =>
    MvPolynomial.eval₂ coeff x (MvPolynomial.esymm (Fin n) ℝ r) * t ^ r)]
  apply sum_congr rfl
  intro r hr
  rw [← powersetCard_eq_filter]
  simp only [MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X, sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]

/-- The checked elementary Pieri rules assembled into their finite generating
identity, after evaluation in any commutative real coefficient ring. -/
theorem jackPolynomial_generating_pieri {R : Type*} [CommRing R] {n : ℕ}
    (coeff : ℝ →+* R) (x : Fin n → R) (t : R) {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    (∏ i, (1 + x i * t)) * MvPolynomial.eval₂ coeff x (jackPolynomial delta hd top) =
      ∑ s : top.AllStrips, coeff (stripHookProduct delta top s.val) *
        MvPolynomial.eval₂ coeff x (jackPolynomial delta hd s.raised) * t ^ s.val.card := by
  rw [prod_one_add_eq_sum_esymm coeff, sum_mul, sum_allStrips_by_card]
  apply sum_congr rfl
  intro r _
  have hp := congrArg (MvPolynomial.eval₂ coeff x) (jackPolynomial_pieri_esymm delta hd top r.val)
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_C] at hp
  calc
    _ = (MvPolynomial.eval₂ coeff x (MvPolynomial.esymm (Fin n) ℝ r.val) *
        MvPolynomial.eval₂ coeff x (jackPolynomial delta hd top)) * t ^ r.val := by ring
    _ = _ := by
      rw [hp, sum_mul]
      apply sum_congr rfl
      intro s _
      change coeff (stripHookProduct delta top s.val) *
          MvPolynomial.eval₂ coeff x (jackPolynomial delta hd s.raised) * t ^ r.val =
        coeff (stripHookProduct delta top s.val) *
          MvPolynomial.eval₂ coeff x (jackPolynomial delta hd s.raised) * t ^ s.val.card
      rw [s.property.1]

end CBetaE

end
