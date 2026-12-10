/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriCardinalDeterminant

/-! # Independently weighted shifts of evaluation matrices

Row multilinearity expresses a mixed evaluation determinant as a sum over
all subsets, with independent weights at the selected nodes. This is an
algebraic ingredient for higher Pieri, not the polynomial Pieri theorem.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

noncomputable def weightedShiftMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (theta : R) (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => x i ^ j.val + a i * (x i + theta) ^ j.val)

theorem det_weightedShiftMatrix {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (theta : R) (a : Fin n → R) :
    (weightedShiftMatrix x theta a).det =
      ∑ s : Finset (Fin n), (∏ i ∈ s, a i) *
        (Matrix.vandermonde (fun i => x i + if i ∈ s then theta else 0)).det := by
  have hmulti := (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).map_add_univ
    (fun i j => a i * (x i + theta) ^ j.val) (fun i j => x i ^ j.val)
  have hterm (s : Finset (Fin n)) :
      (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R)
        (s.piecewise (fun i j => a i * (x i + theta) ^ j.val) (fun i j => x i ^ j.val)) =
      (∏ i ∈ s, a i) * (Matrix.vandermonde
        (fun i => x i + if i ∈ s then theta else 0)).det := by
    let m : Fin n → Fin n → R := fun i j =>
      (x i + if i ∈ s then theta else 0) ^ j.val
    have hm : s.piecewise (fun i j => a i * (x i + theta) ^ j.val) (fun i j => x i ^ j.val) =
        s.piecewise (fun i => a i • m i) m := by
      funext i j
      by_cases hi : i ∈ s <;> simp [m, hi]
    rw [hm]
    change Matrix.detRowAlternating.toMultilinearMap
      (s.piecewise (fun i => a i • m i) m) = _
    rw [MultilinearMap.map_piecewise_smul]
    simp only [smul_eq_mul]
    rfl
  simp_rw [hterm] at hmulti
  rw [← hmulti]
  change (weightedShiftMatrix x theta a).det =
    (Matrix.of (fun i j : Fin n => a i * (x i + theta) ^ j.val + x i ^ j.val)).det
  congr 1
  ext i j
  exact add_comm _ _

theorem det_weightedShiftMatrix_div_vandermonde {F : Type*} [Field F] {n : ℕ}
    (x : Fin n → F) (hx : Function.Injective x) (theta : F) (a : Fin n → F) :
    (weightedShiftMatrix x theta a).det / (Matrix.vandermonde x).det =
      ∑ s : Finset (Fin n), (∏ i ∈ s, a i) * nodeSubsetWeight theta x s := by
  rw [det_weightedShiftMatrix, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [nodeSubsetWeight_eq_vandermonde_ratio theta x hx s, div_eq_mul_inv, mul_assoc]

theorem mixed_eval_matrix_eq_weightedShiftMatrix_mul_coeff
    {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (theta : R) (a : Fin n → R)
    (p : Fin n → R[X]) (hp : ∀ j, (p j).natDegree < n) :
    Matrix.of (fun i j : Fin n => (p j).eval (x i) + a i * (p j).eval (x i + theta)) =
      weightedShiftMatrix x theta a * Matrix.of (fun i j : Fin n => (p j).coeff i.val) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, weightedShiftMatrix, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Polynomial.eval_eq_sum_range' (hp j), Polynomial.eval_eq_sum_range' (hp j),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _

end CBetaE

end
