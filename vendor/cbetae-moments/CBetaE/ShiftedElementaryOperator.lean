/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PolynomialAlternation

/-! # Polynomial shifted elementary operators for interpolation

This is the alternating form of the dehomogenization operators in
Knop--Sahi, q-alg/9610017v1, Section 6. Polynomiality and symmetry follow
from proved Vandermonde divisibility. Their interpolation and eigenfunction
properties are not presumed by these definitions.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem det_descendingVandermonde {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (Matrix.of (fun i j : Fin n => x i ^ (n - 1 - j.val))).det =
      ∏ ij ∈ circularPairs n, (x ij.1 - x ij.2) := by
  have hm : Matrix.of (fun i j : Fin n => x i ^ (n - 1 - j.val)) =
      (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hm, Matrix.det_permute']
  rw [← Matrix.det_permute Fin.revPerm]
  change (Matrix.vandermonde (fun i => x i.rev)).det = _
  rw [Matrix.det_vandermonde, ← prod_circularPairs n (fun ij => x ij.2.rev - x ij.1.rev)]
  apply prod_bij (fun ij _ => (ij.2.rev, ij.1.rev))
  · intro ij hij
    exact mem_filter.mpr ⟨mem_univ _, Fin.rev_lt_rev.mpr (mem_filter.mp hij).2⟩
  · intro ij _ kl _ he
    apply Prod.ext
    · exact Fin.rev_injective (congrArg Prod.snd he)
    · exact Fin.rev_injective (congrArg Prod.fst he)
  · intro ij hij
    refine ⟨(ij.2.rev, ij.1.rev), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact Fin.rev_lt_rev.mpr (mem_filter.mp hij).2
    · simp only [Fin.rev_rev]
  · intro _ _
    rfl

theorem polynomialAlternation_staircase {n : ℕ} (c : ℝ) :
    polynomialAlternation (∏ i : Fin n,
      (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
        circularVandermonde n := by
  have hd : polynomialAlternation (∏ i : Fin n,
      (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) =
      (Matrix.of (fun i j : Fin n =>
        (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (n - 1 - j.val))).det := by
    rw [polynomialAlternation, Matrix.det_apply']
    simp only [map_prod, map_pow, map_add, MvPolynomial.rename_X, MvPolynomial.rename_C, Matrix.of_apply]
    apply sum_congr rfl
    intro e _
    congr 1
  rw [hd, det_descendingVandermonde]
  simp only [add_sub_add_right_eq_sub, circularVandermonde]

theorem polynomialAlternation_mul_symmetric {n : ℕ} (q p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) : polynomialAlternation (q * p) = polynomialAlternation q * p := by
  unfold polynomialAlternation
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  rw [map_mul, hp e]
  ring

/-- The polynomial before alternation, expanded by selected shifted rows. -/
noncomputable def shiftedElementarySeed {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
    (∏ i : Fin n, if i ∈ s then MvPolynomial.X i ^ (n - 1 - i.val + 1)
      else (MvPolynomial.X i + MvPolynomial.C delta) ^ (n - 1 - i.val)) *
        MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i - if i ∈ s then 1 else 0) p

/-- The exact symmetric polynomial shifted operator. Vandermonde divisibility
is proved for every input, so no rational-function fallback is used. -/
noncomputable def shiftedElementaryOperator {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  ⟨alternationQuotient (shiftedElementarySeed delta r p.val), isSymmetric_alternationQuotient _⟩

theorem shiftedElementaryOperator_spec {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    polynomialAlternation (shiftedElementarySeed delta r p.val) =
      circularVandermonde n * (shiftedElementaryOperator delta r p).val := alternationQuotient_spec _

theorem shiftedElementaryOperator_zero {n : ℕ} (delta : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) : shiftedElementaryOperator delta 0 p = p := by
  apply Subtype.ext
  apply mul_left_cancel₀ (circularVandermonde_ne_zero n)
  rw [← shiftedElementaryOperator_spec]
  have hs : shiftedElementarySeed delta 0 p.val =
      (∏ i : Fin n, (MvPolynomial.X i + MvPolynomial.C delta) ^ (n - 1 - i.val)) * p.val := by
    simp only [shiftedElementarySeed, powersetCard_zero, sum_singleton, notMem_empty,
      ite_false, sub_zero, MvPolynomial.eval₂_eta]
  rw [hs, polynomialAlternation_mul_symmetric _ _ p.property, polynomialAlternation_staircase]

end CBetaE

end
