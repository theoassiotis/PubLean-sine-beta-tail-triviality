/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedElementaryOperator

/-! # The exact determinant subset formula for shifted elementary operators

This is the polynomial numerator of Knop--Sahi's Section 6 operator, before
Vandermonde cancellation. The equality is proved on the symmetric domain,
with finite subset reindexing and substitution equivariance explicit.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def subsetShift {n : ℕ} (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i - if i ∈ s then 1 else 0)

theorem rename_subsetShift {n : ℕ} (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.rename e (subsetShift s p) =
      subsetShift (s.map e.toEmbedding) (MvPolynomial.rename e p) := by
  have he : (MvPolynomial.rename e).comp (subsetShift s) =
      (subsetShift (s.map e.toEmbedding)).comp (MvPolynomial.rename e) := by
    ext i
    by_cases hi : i ∈ s <;> simp [subsetShift, hi]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ => f p) he

theorem sum_powersetCard_map_perm {R : Type*} [AddCommMonoid R] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (r : ℕ) (f : Finset (Fin n) → R) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard r, f (s.map e.toEmbedding)) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard r, f s := by
  have hu : (univ : Finset (Fin n)).map e.toEmbedding = univ := by ext i; simp
  have hs : ((univ : Finset (Fin n)).powersetCard r).map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding = univ.powersetCard r := by
    rw [← powersetCard_map, hu]
  have hsum : (∑ s ∈ ((univ : Finset (Fin n)).powersetCard r).map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding, f s) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard r, f (s.map e.toEmbedding) := by
    rw [sum_map]
    rfl
  rw [← hsum, hs]

noncomputable def shiftedRowKernel {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of (fun i j => if i ∈ s then MvPolynomial.X i ^ (n - 1 - j.val + 1)
    else (MvPolynomial.X i + MvPolynomial.C delta) ^ (n - 1 - j.val))

noncomputable def shiftedCoefficientPolynomial {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ := (shiftedRowKernel delta s).det

theorem shiftedElementarySeed_eq {n : ℕ} (delta : ℝ) (r : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    shiftedElementarySeed delta r p =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
        (∏ i, shiftedRowKernel delta s i i) * subsetShift s p := by
  simp only [shiftedElementarySeed, shiftedRowKernel, Matrix.of_apply, subsetShift,
    MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]

theorem rename_shiftedSeed_term {n : ℕ} (delta : ℝ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    MvPolynomial.rename e ((∏ i, shiftedRowKernel delta s i i) * subsetShift s p) =
      (∏ i, shiftedRowKernel delta (s.map e.toEmbedding) (e i) i) * subsetShift (s.map e.toEmbedding) p := by
  rw [map_mul, rename_subsetShift, hp e]
  congr 1
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  have hm : e i ∈ s.map e.toEmbedding ↔ i ∈ s := by simp
  by_cases hi : i ∈ s <;>
    simp only [shiftedRowKernel, Matrix.of_apply, hm, hi, ite_true, ite_false, map_pow,
      map_add, MvPolynomial.rename_X, MvPolynomial.rename_C]

/-- Exact polynomial identity, without division or a generic-node hypothesis. -/
theorem shiftedElementaryOperator_determinant {n : ℕ} (delta : ℝ) (r : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    circularVandermonde n * (shiftedElementaryOperator delta r p).val =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
        shiftedCoefficientPolynomial delta s * subsetShift s p.val := by
  rw [← shiftedElementaryOperator_spec, shiftedElementarySeed_eq, polynomialAlternation]
  simp only [map_sum, mul_sum]
  simp_rw [rename_shiftedSeed_term delta _ _ p.val p.property]
  have hsum (e : Equiv.Perm (Fin n)) :
      (∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
        permutationSignPolynomial e * ((∏ i, shiftedRowKernel delta (s.map e.toEmbedding) (e i) i) *
          subsetShift (s.map e.toEmbedding) p.val)) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard r,
        permutationSignPolynomial e * ((∏ i, shiftedRowKernel delta s (e i) i) * subsetShift s p.val) :=
    sum_powersetCard_map_perm e r (fun s => permutationSignPolynomial e *
      ((∏ i, shiftedRowKernel delta s (e i) i) * subsetShift s p.val))
  simp_rw [hsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [shiftedCoefficientPolynomial, Matrix.det_apply', sum_mul]
  apply sum_congr rfl
  intro e _
  have hc : (Equiv.Perm.sign e : MvPolynomial (Fin n) ℝ) = permutationSignPolynomial e := by
    rfl
  rw [hc]
  ring

end CBetaE

end
