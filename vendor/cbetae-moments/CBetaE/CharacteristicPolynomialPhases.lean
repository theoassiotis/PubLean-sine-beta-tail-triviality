/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackAngles
public import CBetaE.CircularCauchyAverage

/-! # Exact norm, determinant and repeated-angle factors in Matsumoto's identity -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def inverseCharacteristicPolynomial {n : ℕ} (theta : Fin n → Angle) (t : Angle) : ℂ :=
  ∏ i, (1 - star (unitPoint (theta i)) * unitPoint t)

theorem star_characteristicPolynomial {n : ℕ} (theta : Fin n → Angle) (t : Angle) :
    star (characteristicPolynomial theta t) = inverseCharacteristicPolynomial theta t := by
  simp only [characteristicPolynomial, inverseCharacteristicPolynomial, star_prod, star_sub,
    star_one, star_mul, star_star]

theorem characteristicPolynomial_phase {n : ℕ} (theta : Fin n → Angle) (t : Angle) :
    unitPoint t ^ n * characteristicPolynomial theta t =
      (-1 : ℂ) ^ n * (∏ i, unitPoint (theta i)) * inverseCharacteristicPolynomial theta t := by
  have hpair (i : Fin n) : unitPoint t * (1 - star (unitPoint t) * unitPoint (theta i)) =
      (-1 : ℂ) * unitPoint (theta i) * (1 - star (unitPoint (theta i)) * unitPoint t) := by
    have ht := unitPoint_mul_star_self t
    have hi := unitPoint_mul_star_self (theta i)
    linear_combination -(unitPoint (theta i)) * ht - unitPoint t * hi
  have h := prod_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => hpair i)
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    characteristicPolynomial, inverseCharacteristicPolynomial] using h

theorem characteristicPolynomial_norm_phase {n : ℕ} (theta : Fin n → Angle) (t : Angle) (q : ℕ) :
    unitPoint t ^ (n * q) * (‖characteristicPolynomial theta t‖ ^ (2 * q) : ℝ) =
      (-1 : ℂ) ^ (n * q) * (∏ i, unitPoint (theta i)) ^ q *
        inverseCharacteristicPolynomial theta t ^ (2 * q) := by
  have he : unitPoint t ^ n * (‖characteristicPolynomial theta t‖ ^ 2 : ℝ) =
      (-1 : ℂ) ^ n * (∏ i, unitPoint (theta i)) * inverseCharacteristicPolynomial theta t ^ 2 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change unitPoint t ^ n * (characteristicPolynomial theta t * star (characteristicPolynomial theta t)) = _
    rw [← mul_assoc, characteristicPolynomial_phase, star_characteristicPolynomial]
    ring
  have h := congrArg (fun z : ℂ => z ^ q) he
  simpa only [mul_pow, ← pow_mul, ← Complex.ofReal_pow] using h

theorem prod_repeated_characteristic_factors {n k : ℕ} (theta : Fin n → Angle)
    (q : ℕ) (t : Fin k → Angle) :
    (∏ i : Fin n, ∏ r : Fin (2 * (k * q)), (1 - star (unitPoint (theta i)) * repeatedPoints q t r)) =
      ∏ j : Fin k, inverseCharacteristicPolynomial theta (t j) ^ (2 * q) := by
  rw [prod_comm]
  rw [← Equiv.prod_comp (blockIndexEquiv k q), Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j hj
  simp only [repeatedPoints, Equiv.symm_apply_apply, inverseCharacteristicPolynomial,
    prod_const, card_univ, Fintype.card_fin]

theorem mixed_characteristic_norm_phase {n k : ℕ} (theta : Fin n → Angle)
    (q : ℕ) (t : Fin k → Angle) :
    (∏ j, unitPoint (t j) ^ (n * q)) * (∏ j, (‖characteristicPolynomial theta (t j)‖ ^ (2 * q) : ℝ)) =
      (-1 : ℂ) ^ (n * (k * q)) * (∏ i, unitPoint (theta i)) ^ (k * q) *
        (∏ i : Fin n, ∏ r : Fin (2 * (k * q)), (1 - star (unitPoint (theta i)) * repeatedPoints q t r)) := by
  rw [Complex.ofReal_prod, ← prod_mul_distrib]
  simp_rw [characteristicPolynomial_norm_phase]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, ← pow_mul, prod_repeated_characteristic_factors]
  have h1 : n * q * k = n * (k * q) := by ring
  have h2 : q * k = k * q := by ring
  rw [h1, h2]

theorem mixed_characteristic_phase_ne_zero {k : ℕ} (n q : ℕ) (t : Fin k → Angle) :
    (∏ j, unitPoint (t j) ^ (n * q)) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (unitPoint_ne_zero (t j)))

end CBetaE

end
