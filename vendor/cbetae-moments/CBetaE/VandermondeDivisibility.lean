/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularJackDivisibility
public import Mathlib.Algebra.Prime.Defs

/-! # Exact Vandermonde divisibility for alternating polynomials

The proof uses variable collapse to identify the kernel of each collision
factor. Distinct oriented collision factors are prime and do not divide one
another, so divisibility by the full product follows without a quotient
convention. This supports determinant interpolation operators.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

def collapseVariable {n : ℕ} (i j : Fin n) (k : Fin n) : Fin n := if k = i then j else k

theorem rename_collapse_collision {n : ℕ} (i j : Fin n) :
    MvPolynomial.rename (collapseVariable i j)
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) = 0 := by
  simp only [map_sub, MvPolynomial.rename_X, collapseVariable, ite_true]
  by_cases h : j = i <;> simp only [h, ite_true, ite_false, sub_self]

theorem X_sub_X_dvd_sub_collapse {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p - MvPolynomial.rename (collapseVariable i j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.rename_C, sub_self, dvd_zero]
  | add p q hp hq =>
    rw [map_add]
    have he : p + q - (MvPolynomial.rename (collapseVariable i j) p + MvPolynomial.rename (collapseVariable i j) q) =
        (p - MvPolynomial.rename (collapseVariable i j) p) + (q - MvPolynomial.rename (collapseVariable i j) q) := by ring
    rw [he]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have hx : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ∣
        MvPolynomial.X k - MvPolynomial.X (collapseVariable i j k) := by
      by_cases hk : k = i
      · subst k
        simp only [collapseVariable, ite_true, dvd_refl]
      · simp only [collapseVariable, hk, ite_false, sub_self, dvd_zero]
    rw [map_mul, MvPolynomial.rename_X]
    have he : p * MvPolynomial.X k - MvPolynomial.rename (collapseVariable i j) p * MvPolynomial.X (collapseVariable i j k) =
        (p - MvPolynomial.rename (collapseVariable i j) p) * MvPolynomial.X k +
          MvPolynomial.rename (collapseVariable i j) p * (MvPolynomial.X k - MvPolynomial.X (collapseVariable i j k)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

theorem X_sub_X_dvd_iff_collapse_eq_zero {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p ↔ MvPolynomial.rename (collapseVariable i j) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, rename_collapse_collision, zero_mul]
  · intro h
    have hd := X_sub_X_dvd_sub_collapse i j p
    simpa only [h, sub_zero] using hd

theorem prime_X_sub_X {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Prime (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) := by
  refine ⟨sub_ne_zero.mpr (fun h => hij (MvPolynomial.X_injective h)), ?_, ?_⟩
  · intro hu
    have hm := hu.map (MvPolynomial.rename (collapseVariable i j)).toRingHom
    change IsUnit (MvPolynomial.rename (collapseVariable i j)
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ)) at hm
    rw [rename_collapse_collision] at hm
    exact not_isUnit_zero hm
  · intro p q hpq
    have hz := (X_sub_X_dvd_iff_collapse_eq_zero i j (p * q)).mp hpq
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with hp | hq
    · exact Or.inl ((X_sub_X_dvd_iff_collapse_eq_zero i j p).mpr hp)
    · exact Or.inr ((X_sub_X_dvd_iff_collapse_eq_zero i j q).mpr hq)

theorem collision_factor_not_dvd {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) :
    ¬ (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ∣ MvPolynomial.X k - MvPolynomial.X l := by
  intro hd
  have hz := (X_sub_X_dvd_iff_collapse_eq_zero i j _).mp hd
  rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, sub_eq_zero] at hz
  have he := MvPolynomial.X_injective hz
  change (if k = i then j else k) = (if l = i then j else l) at he
  by_cases hk : k = i
  · by_cases hl : l = i
    · exact (ne_of_lt hkl) (hk.trans hl.symm)
    · rw [ite_eq_left hk, ite_eq_right hl] at he
      exact hne (Prod.ext hk.symm he)
  · by_cases hl : l = i
    · rw [ite_eq_right hk, ite_eq_left hl] at he
      rw [he, hl] at hkl
      exact (lt_asymm hij) hkl
    · rw [ite_eq_right hk, ite_eq_right hl] at he
      exact (ne_of_lt hkl) he

theorem prime_not_dvd_finset_prod {R I : Type*} [CommMonoidWithZero R] [DecidableEq I]
    (s : Finset I) (f : I → R) (p : R) (hp : Prime p) (hf : ∀ i ∈ s, ¬ p ∣ f i) :
    ¬ p ∣ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using hp.not_dvd_one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact hp.not_dvd_mul (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem prod_dvd_of_distinct_primes {R I : Type*} [CommMonoidWithZero R] [DecidableEq I]
    (s : Finset I) (f : I → R) (p : R) (hp : ∀ i ∈ s, Prime (f i))
    (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j) (hd : ∀ i ∈ s, f i ∣ p) :
    (∏ i ∈ s, f i) ∣ p := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, one_dvd]
  | @insert i s hi ih =>
    have hsub (j : I) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    obtain ⟨q, hq⟩ := ih (fun j hj => hp j (hsub j hj))
      (fun j hj k hk hjk => hnd j (hsub j hj) k (hsub k hk) hjk) (fun j hj => hd j (hsub j hj))
    have hpi := hp i (mem_insert_self _ _)
    have hno : ¬ f i ∣ ∏ j ∈ s, f j := prime_not_dvd_finset_prod s f (f i) hpi
      (fun j hj => hnd i (mem_insert_self _ _) j (hsub j hj) (fun he => hi (he ▸ hj)))
    have hiq := hd i (mem_insert_self _ _)
    rw [hq] at hiq
    have hqdiv : f i ∣ q := (hpi.dvd_or_dvd hiq).resolve_left hno
    obtain ⟨r, hr⟩ := hqdiv
    refine ⟨r, ?_⟩
    rw [prod_insert hi, hq, hr]
    ac_rfl

theorem X_sub_X_dvd_of_swap_neg {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (h : MvPolynomial.rename (Equiv.swap i j) p = -p) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p := by
  obtain ⟨q, hq⟩ := X_sub_X_dvd_sub_swap i j p
  rw [h, sub_neg_eq_add] at hq
  refine ⟨MvPolynomial.C (1 / 2 : ℝ) * q, ?_⟩
  have hc : (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) = 1 := by
    rw [← map_add]
    norm_num
  calc
    p = (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) * p := by rw [hc, one_mul]
    _ = MvPolynomial.C (1 / 2 : ℝ) * (p + p) := by ring
    _ = _ := by rw [hq]; ring

/-- Every alternating real polynomial is divisible by the full Vandermonde,
including the empty ranks and all collision points. -/
theorem circularVandermonde_dvd_of_swaps {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ i j : Fin n, i ≠ j → MvPolynomial.rename (Equiv.swap i j) p = -p) :
    circularVandermonde n ∣ p := by
  apply prod_dvd_of_distinct_primes
  · intro ij hij
    exact prime_X_sub_X ij.1 ij.2 (ne_of_lt (mem_filter.mp hij).2)
  · intro ij hij kl hkl hne
    exact collision_factor_not_dvd (mem_filter.mp hij).2 (mem_filter.mp hkl).2 hne
  · intro ij hij
    exact X_sub_X_dvd_of_swap_neg ij.1 ij.2 p (h _ _ (ne_of_lt (mem_filter.mp hij).2))

end CBetaE

end
