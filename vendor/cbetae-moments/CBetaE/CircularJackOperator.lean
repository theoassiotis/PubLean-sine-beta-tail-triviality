/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackCircularSpectrum
public import CBetaE.JackPolynomialLeadingTerm
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The circular Jack differential operator with denominators cleared

The operator is V*sum_i E_i^2 plus the pair interactions, where E_i=X_i*d_i
and V is the full Vandermonde product. Thus all objects are actual
polynomials, including on collision loci. Only the rectangular eigenfunction
is proved here; the eigenfunction identity for every source shape is open.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def jackEuler {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.X i * MvPolynomial.pderiv i p

theorem jackEuler_C_mul {n : ℕ} (i : Fin n) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    jackEuler i (MvPolynomial.C c * p) = MvPolynomial.C c * jackEuler i p := by
  unfold jackEuler
  rw [MvPolynomial.pderiv_C_mul]
  ring

theorem jackEuler_monomial {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) (r : ℝ) :
    jackEuler i (MvPolynomial.monomial m r) =
      MvPolynomial.C (m i : ℝ) * MvPolynomial.monomial m r := by
  unfold jackEuler
  rw [MvPolynomial.X_mul_pderiv_monomial]
  simp only [nsmul_eq_mul, map_natCast]

def circularPairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

noncomputable def circularVandermonde (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ ij ∈ circularPairs n, (MvPolynomial.X ij.1 - MvPolynomial.X ij.2)

theorem circularVandermonde_ne_zero (n : ℕ) : circularVandermonde n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro ij hij
  exact sub_ne_zero.mpr (fun h => (ne_of_lt (mem_filter.mp hij).2) (MvPolynomial.X_injective h))

/-- V times the circular Laplace-Beltrami operator. Each interaction omits
exactly its own Vandermonde factor, with no polynomial division convention. -/
noncomputable def clearedCircularJackOperator {n : ℕ} (delta : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  circularVandermonde n * (∑ i, jackEuler i (jackEuler i p)) +
    MvPolynomial.C delta * ∑ ij ∈ circularPairs n,
      (∏ kl ∈ (circularPairs n).erase ij, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
        (MvPolynomial.X ij.1 + MvPolynomial.X ij.2) * (jackEuler ij.1 p - jackEuler ij.2 p)

theorem jackEuler_rectangle {n : ℕ} {delta : ℝ} (hd : 0 < delta) (L : ℕ) (i : Fin n) :
    jackEuler i (jackPolynomial delta hd (constantSignature n L)) =
      MvPolynomial.C (L : ℝ) * jackPolynomial delta hd (constantSignature n L) := by
  have hp : jackPolynomial delta hd (constantSignature n L) =
      MvPolynomial.monomial (signatureExponent (constantSignature n L)) 1 := by
    rw [jackPolynomial_constantSignature hd, ← prod_pow, MvPolynomial.prod_X_pow]
    rfl
  rw [hp, jackEuler_monomial, signatureExponent_apply]
  rfl

theorem clearedCircularJackOperator_rectangle {n : ℕ} {delta : ℝ} (hd : 0 < delta) (L : ℕ) :
    clearedCircularJackOperator delta (jackPolynomial delta hd (constantSignature n L)) =
      circularVandermonde n * MvPolynomial.C ((n : ℝ) * (L : ℝ) ^ 2) *
        jackPolynomial delta hd (constantSignature n L) := by
  have he (i : Fin n) := jackEuler_rectangle hd L i
  have hee (i : Fin n) :
      jackEuler i (jackEuler i (jackPolynomial delta hd (constantSignature n L))) =
        MvPolynomial.C ((L : ℝ) ^ 2) * jackPolynomial delta hd (constantSignature n L) := by
    rw [he, jackEuler_C_mul, he, pow_two, map_mul]
    ring
  unfold clearedCircularJackOperator
  simp_rw [hee]
  simp only [he, sub_self, mul_zero, sum_const_zero, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, map_mul, map_pow, map_natCast]
  ring

/-- Away from collisions this polynomial construction is precisely V times
the usual rational circular differential operator. -/
theorem eval₂_clearedCircularJackOperator {n : ℕ} (delta : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (hz : Function.Injective z) :
    MvPolynomial.eval₂ Complex.ofRealHom z (clearedCircularJackOperator delta p) =
      MvPolynomial.eval₂ Complex.ofRealHom z (circularVandermonde n) *
        ((∑ i, MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler i (jackEuler i p))) +
          (delta : ℂ) * ∑ ij ∈ circularPairs n,
            (z ij.1 + z ij.2) / (z ij.1 - z ij.2) *
              (MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler ij.1 p) -
                MvPolynomial.eval₂ Complex.ofRealHom z (jackEuler ij.2 p))) := by
  let ev := MvPolynomial.eval₂ Complex.ofRealHom z
  let gap : Fin n × Fin n → ℂ := fun ij => z ij.1 - z ij.2
  let v := ∏ ij ∈ circularPairs n, gap ij
  let term : Fin n × Fin n → ℂ := fun ij =>
    (z ij.1 + z ij.2) / gap ij * (ev (jackEuler ij.1 p) - ev (jackEuler ij.2 p))
  have eval_sub (a b : MvPolynomial (Fin n) ℝ) :
      MvPolynomial.eval₂ Complex.ofRealHom z (a - b) =
        MvPolynomial.eval₂ Complex.ofRealHom z a - MvPolynomial.eval₂ Complex.ofRealHom z b :=
    map_sub (MvPolynomial.eval₂Hom Complex.ofRealHom z) a b
  have hpair (ij : Fin n × Fin n) (hij : ij ∈ circularPairs n) :
      (∏ kl ∈ (circularPairs n).erase ij, gap kl) * (z ij.1 + z ij.2) *
          (ev (jackEuler ij.1 p) - ev (jackEuler ij.2 p)) = v * term ij := by
    have hlt : ij.1 < ij.2 := (mem_filter.mp hij).2
    have hgap : gap ij ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_lt hlt) (hz h))
    dsimp only [v, term]
    rw [← prod_erase_mul (circularPairs n) gap hij]
    field_simp [hgap]
  have hv : MvPolynomial.eval₂ Complex.ofRealHom z (circularVandermonde n) = v := by
    simp only [circularVandermonde, MvPolynomial.eval₂_prod, eval_sub,
      MvPolynomial.eval₂_X, v, gap]
  rw [hv]
  change ev (clearedCircularJackOperator delta p) =
    v * ((∑ i, ev (jackEuler i (jackEuler i p))) + (delta : ℂ) * ∑ ij ∈ circularPairs n, term ij)
  have hstart : ev (clearedCircularJackOperator delta p) =
      v * (∑ i, ev (jackEuler i (jackEuler i p))) +
        (delta : ℂ) * ∑ ij ∈ circularPairs n,
          (∏ kl ∈ (circularPairs n).erase ij, gap kl) * (z ij.1 + z ij.2) *
            (ev (jackEuler ij.1 p) - ev (jackEuler ij.2 p)) := by
    simp only [ev, clearedCircularJackOperator, circularVandermonde, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_C,
      eval_sub, MvPolynomial.eval₂_X, v, gap]
    rfl
  rw [hstart]
  rw [sum_congr rfl hpair]
  rw [← mul_sum]
  ring

end CBetaE

end
