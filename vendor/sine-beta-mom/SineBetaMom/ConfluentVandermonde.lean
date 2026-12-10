module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace SineBetaMom

open Finset Matrix Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluation and first derivative at each node, on monomials in ascending
degree order. Each node contributes two consecutive rows. -/
def confluentVandermonde (z : Fin n → R) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R :=
  Matrix.of fun i j =>
    let k := (finProdFinEquiv j).val
    if i.2 = 0 then z i.1 ^ k else (k : R) * z i.1 ^ (k - 1)

private noncomputable def repeatedNewton (z : Fin n → R) (i : Fin n × Fin 2) : R[X] :=
  (∏ j ∈ Iio i.1, (X - C (z j))^2) * (X - C (z i.1)) ^ i.2.val

private theorem repeatedNewton_monic (z : Fin n → R) (i : Fin n × Fin 2) :
    (repeatedNewton z i).Monic := by
  apply Monic.mul
  · exact monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  · exact (monic_X_sub_C _).pow _

private theorem repeatedNewton_degree [Nontrivial R] (z : Fin n → R) (i : Fin n × Fin 2) :
    (repeatedNewton z i).natDegree = (finProdFinEquiv i).val := by
  have hMonic : (∏ j ∈ Iio i.1, (X - C (z j))^2).Monic :=
    monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  unfold repeatedNewton
  rw [natDegree_mul' (by simp [hMonic.leadingCoeff, ((monic_X_sub_C _).pow _).leadingCoeff]),
    natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  have hp (a : R) (k : ℕ) : ((X - C a)^k).natDegree = k := by
    rw [natDegree_pow' (by simp [(monic_X_sub_C a).leadingCoeff])]
    simp
  change (∑ j ∈ Iio i.1, ((X - C (z j))^2).natDegree) +
    ((X - C (z i.1))^i.2.val).natDegree = i.2.val + 2*i.1.val
  simp [hp]
  omega

private theorem eval_fin_sum {d : ℕ} {p : R[X]} (hp : p.natDegree < d) (x : R) :
    p.eval x = ∑ k : Fin d, p.coeff k.val * x ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * x^k), eval_eq_sum_range' hp]

private theorem eval_derivative_fin_sum {d : ℕ} {p : R[X]} (hp : p.natDegree < d) (x : R) :
    p.derivative.eval x =
      ∑ k : Fin d, p.coeff k.val * (k.val : R) * x ^ (k.val - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * (k : R) * x^(k-1)), derivative_eval,
    sum_over_range' _ (fun k => by simp) d hp]

/-- The confluent Vandermonde determinant, proved by the monic Newton basis
with each node repeated twice. No distinctness hypothesis is needed. -/
theorem det_confluentVandermonde (z : Fin n → R) :
    (confluentVandermonde z).det = ∏ i : Fin n, ∏ j ∈ Iio i, (z i - z j)^4 := by
  classical
  nontriviality R
  let V := confluentVandermonde z
  let U : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R :=
    Matrix.of fun i j => (repeatedNewton z j).coeff (finProdFinEquiv i).val
  let B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R :=
    Matrix.of fun i j => if i.2 = 0 then (repeatedNewton z j).eval (z i.1)
      else (repeatedNewton z j).derivative.eval (z i.1)
  let e : Fin n × Fin 2 ≃ Fin (n*2) := finProdFinEquiv
  have hU : U.det = 1 := by
    rw [← Matrix.det_reindex_self e U]
    have hu : (Matrix.reindex e e U).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      change (repeatedNewton z (e.symm j)).coeff (e (e.symm i)).val = 0
      rw [e.apply_symm_apply]
      apply coeff_eq_zero_of_natDegree_lt
      rw [repeatedNewton_degree, show finProdFinEquiv (e.symm j) = j from e.apply_symm_apply j]
      exact hij
    rw [Matrix.det_of_isUpperTriangular hu]
    apply Finset.prod_eq_one
    intro i _
    change (repeatedNewton z (e.symm i)).coeff (e (e.symm i)).val = 1
    rw [← repeatedNewton_degree z (e.symm i)]
    exact (repeatedNewton_monic z _).coeff_natDegree
  have hVU : V * U = B := by
    ext i j
    have hd : (repeatedNewton z j).natDegree < n*2 := by
      rw [repeatedNewton_degree]
      exact (e j).isLt
    change (∑ k, (if i.2 = 0 then z i.1 ^ (e k).val else
        ((e k).val : R) * z i.1 ^ ((e k).val - 1)) *
        (repeatedNewton z j).coeff (e k).val) = _
    rw [e.sum_comp (fun k : Fin (n*2) => (if i.2 = 0 then z i.1 ^ k.val else
      (k.val : R) * z i.1 ^ (k.val - 1)) * (repeatedNewton z j).coeff k.val)]
    by_cases hi : i.2 = 0
    · simp only [B, Matrix.of_apply, hi, ite_true]
      rw [eval_fin_sum hd]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    · simp only [B, Matrix.of_apply, hi, ite_false]
      rw [eval_derivative_fin_sum hd]
      apply Finset.sum_congr rfl
      intro _ _
      ring
  have hBefore {i j : Fin n} (hij : i < j) (k : Fin 2) :
      (repeatedNewton z (j,k)).eval (z i) = 0 ∧
        (repeatedNewton z (j,k)).derivative.eval (z i) = 0 := by
    have hm : i ∈ Iio j := mem_Iio.mpr hij
    rw [repeatedNewton, ← Finset.mul_prod_erase _ _ hm]
    let q : R[X] := (∏ x ∈ (Iio j).erase i, (X - C (z x))^2) * (X - C (z j))^k.val
    change ((((X - C (z i))^2) * (∏ x ∈ (Iio j).erase i, (X - C (z x))^2)) *
        (X - C (z j))^k.val).eval (z i) = 0 ∧ _
    rw [mul_assoc]
    change (((X - C (z i))^2) * q).eval (z i) = 0 ∧
      (((X - C (z i))^2) * q).derivative.eval (z i) = 0
    simp [derivative_mul, pow_two]
  have hBt : Bᵀ.BlockTriangular Prod.fst := by
    intro i j hij
    have h := hBefore hij i.2
    change (if j.2 = 0 then (repeatedNewton z i).eval (z j.1)
        else (repeatedNewton z i).derivative.eval (z j.1)) = 0
    split <;> tauto
  have hBlock (i : Fin n) : ((Bᵀ).toSquareBlock Prod.fst i).det =
      ∏ j ∈ Iio i, (z i - z j)^4 := by
    let ef : Fin 2 ≃ {x : Fin n × Fin 2 // x.1 = i} :=
      { toFun := fun k => ⟨(i,k), rfl⟩
        invFun := fun x => x.val.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨j,k⟩,h⟩ => by change j = i at h; subst j; rfl }
    rw [← Matrix.det_reindex_self ef.symm]
    change (Matrix.of fun a b : Fin 2 => B (i,b) (i,a)).det = _
    rw [Matrix.det_fin_two]
    let p : R[X] := ∏ j ∈ Iio i, (X - C (z j))^2
    have h0 : repeatedNewton z (i, 0) = p := by simp [repeatedNewton, p]
    have h1 : repeatedNewton z (i, 1) = p * (X - C (z i)) := by simp [repeatedNewton, p]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.of_apply, B, hne, ite_true, ite_false, h0, h1]
    simp [derivative_mul]
    rw [show p.eval (z i) = ∏ j ∈ Iio i, (z i-z j)^2 by simp [p, eval_prod],
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    ring
  change V.det = _
  rw [← mul_one V.det, ← hU, ← Matrix.det_mul, hVU, ← Matrix.det_transpose B, hBt.det_fintype]
  exact Finset.prod_congr rfl fun i _ => hBlock i

end SineBetaMom

end
