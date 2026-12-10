/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedSekiguchiOperator

/-! # The determinant subset formula for the shifted Sekiguchi operator -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def sekiguchiComplementFactor {n : ℕ} (t : ℝ) (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, if i ∈ s then -1 else MvPolynomial.X i + MvPolynomial.C t

theorem shiftedSekiguchiSeed_eq {n : ℕ} (delta t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    shiftedSekiguchiSeed delta t p =
      ∑ s : Finset (Fin n), sekiguchiComplementFactor t s *
        ((∏ i, shiftedRowKernel delta s i i) * subsetShift s p) := by
  rw [shiftedSekiguchiSeed, weightedShiftSum]
  have hu : (univ : Finset (Fin n)).powerset = univ := by ext s; simp
  rw [hu]
  apply sum_congr rfl
  intro s _
  simp only [sekiguchiComplementFactor, shiftedRowKernel, Matrix.of_apply, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff,
    univ_inter, prod_const, sekiguchiRowBase, sekiguchiRowShift, prod_mul_distrib]
  ring

theorem rename_sekiguchiComplementFactor {n : ℕ} (t : ℝ) (s : Finset (Fin n))
    (e : Equiv.Perm (Fin n)) :
    MvPolynomial.rename e (sekiguchiComplementFactor t s) =
      sekiguchiComplementFactor t (s.map e.toEmbedding) := by
  unfold sekiguchiComplementFactor
  rw [map_prod]
  apply Fintype.prod_equiv e
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

theorem sum_allFinsets_map_perm {R : Type*} [AddCommMonoid R] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (f : Finset (Fin n) → R) :
    (∑ s : Finset (Fin n), f (s.map e.toEmbedding)) = ∑ s : Finset (Fin n), f s := by
  exact Fintype.sum_equiv (Equiv.finsetCongr e) _ _ (fun _ => rfl)

theorem shiftedSekiguchiOperator_determinant {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    circularVandermonde n * (shiftedSekiguchiOperator delta t p).val =
      ∑ s : Finset (Fin n), sekiguchiComplementFactor t s *
        (shiftedCoefficientPolynomial delta s * subsetShift s p.val) := by
  rw [← shiftedSekiguchiOperator_spec, shiftedSekiguchiSeed_eq, polynomialAlternation]
  have hrename (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      MvPolynomial.rename e (sekiguchiComplementFactor t s *
        ((∏ i, shiftedRowKernel delta s i i) * subsetShift s p.val)) =
      sekiguchiComplementFactor t (s.map e.toEmbedding) *
        ((∏ i, shiftedRowKernel delta (s.map e.toEmbedding) (e i) i) * subsetShift (s.map e.toEmbedding) p.val) := by
    rw [map_mul, rename_sekiguchiComplementFactor, rename_shiftedSeed_term delta e s p.val p.property]
  simp only [map_sum, mul_sum]
  simp_rw [hrename]
  have hs (e : Equiv.Perm (Fin n)) :
      (∑ s : Finset (Fin n), permutationSignPolynomial e *
        (sekiguchiComplementFactor t (s.map e.toEmbedding) *
          ((∏ i, shiftedRowKernel delta (s.map e.toEmbedding) (e i) i) * subsetShift (s.map e.toEmbedding) p.val))) =
      ∑ s : Finset (Fin n), permutationSignPolynomial e *
        (sekiguchiComplementFactor t s * ((∏ i, shiftedRowKernel delta s (e i) i) * subsetShift s p.val)) :=
    sum_allFinsets_map_perm e (fun s => permutationSignPolynomial e *
      (sekiguchiComplementFactor t s * ((∏ i, shiftedRowKernel delta s (e i) i) * subsetShift s p.val)))
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [shiftedCoefficientPolynomial, Matrix.det_apply', sum_mul, mul_sum]
  apply sum_congr rfl
  intro e _
  have hc : (Equiv.Perm.sign e : MvPolynomial (Fin n) ℝ) = permutationSignPolynomial e := rfl
  rw [hc]
  ring

theorem shiftedCoefficientPolynomial_empty {n : ℕ} (delta : ℝ) :
    shiftedCoefficientPolynomial (n := n) delta ∅ = circularVandermonde n := by
  rw [shiftedCoefficientPolynomial]
  have hm : shiftedRowKernel (n := n) delta ∅ =
      Matrix.of (fun i j : Fin n => (MvPolynomial.X i + MvPolynomial.C delta) ^ (n - 1 - j.val)) := by
    ext i j
    simp only [shiftedRowKernel, Matrix.of_apply, notMem_empty, ite_false]
  rw [hm, det_descendingVandermonde]
  simp only [add_sub_add_right_eq_sub, circularVandermonde]

end CBetaE

end
