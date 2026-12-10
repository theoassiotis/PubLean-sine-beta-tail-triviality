/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedHookFactors

/-! # Matching the shifted interpolation coefficients to the source Pieri hooks -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem shiftedHookNormalization_raiseSet {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n)
    (s : Finset (Fin n)) (hs : top.CanRaiseSet s) :
    shiftedHookNormalization delta (top.raiseSet s hs) * stripHookProduct delta top s =
      shiftedHookNormalization delta top * (∏ i ∈ s, signatureSpectralNode delta (top.raiseSet s hs) i) *
        nodeSubsetWeight (-delta) (signatureSpectralNode delta (top.raiseSet s hs)) s := by
  let a := shiftedHookRowProduct delta top
  let b := ∏ i ∈ s, signatureSpectralNode delta (top.raiseSet s hs) i
  let c := ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then shiftedHookPair delta (top.raiseSet s hs) i j else 1
  let d := ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then shiftedHookPair delta top i j else 1
  let k := nodeSubsetWeight (-delta) (signatureSpectralNode delta (top.raiseSet s hs)) s
  have hpair : c * stripHookProduct delta top s = d * k := by
    dsimp only [c, d, k]
    rw [stripHookProduct_eq_lower_triangle, nodeSubsetWeight_eq_lower_triangle]
    simp only [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases hij : i ≤ j
    · simp only [hij, ite_true]
      exact shiftedHookPair_raiseSet hd top s hs i j hij
    · simp only [hij, ite_false, mul_one]
  unfold shiftedHookNormalization
  rw [shiftedHookRowProduct_raiseSet]
  change (a * b) * c * stripHookProduct delta top s = (a * d) * b * k
  calc
    _ = (a * b) * (c * stripHookProduct delta top s) := by ring
    _ = (a * b) * (d * k) := by rw [hpair]
    _ = _ := by ring

theorem det_descendingVandermonde_eq_sign {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (Matrix.of (fun i j : Fin n => x i ^ (n - 1 - j.val))).det =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : R) * (Matrix.vandermonde x).det := by
  have hm : Matrix.of (fun i j : Fin n => x i ^ (n - 1 - j.val)) =
      (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hm, Matrix.det_permute']

/-- The literal determinant coefficient at arbitrary distinct real nodes. -/
theorem eval_shiftedCoefficientPolynomial {n : ℕ} (delta : ℝ) (s : Finset (Fin n))
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    MvPolynomial.eval x (shiftedCoefficientPolynomial delta s) =
      MvPolynomial.eval x (circularVandermonde n) * (∏ i ∈ s, x i) * nodeSubsetWeight (-delta) x s := by
  let y : Fin n → ℝ := fun i => if i ∈ s then x i else x i + delta
  let v : Fin n → ℝ := fun i => if i ∈ s then x i else 1
  let z : Fin n → ℝ := fun i => x i + if i ∈ s then -delta else 0
  have hdiff (i j : Fin n) : y j - y i = z j - z i := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [y, z, hi, hj, ite_true, ite_false] <;> ring
  have hdet : (Matrix.vandermonde y).det = (Matrix.vandermonde z).det := by
    simp only [Matrix.det_vandermonde, hdiff]
  have hn := nodeSubsetWeight_eq_vandermonde_ratio (-delta) x hx s
  change nodeSubsetWeight (-delta) x s = (Matrix.vandermonde z).det / (Matrix.vandermonde x).det at hn
  have hv : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hd : (Matrix.vandermonde z).det = nodeSubsetWeight (-delta) x s * (Matrix.vandermonde x).det :=
    (eq_div_iff hv).mp hn |>.symm
  have hM : (shiftedRowKernel delta s).map (MvPolynomial.eval x) =
      Matrix.of (fun i j : Fin n => v i * y i ^ (n - 1 - j.val)) := by
    ext i j
    change MvPolynomial.eval x (shiftedRowKernel delta s i j) = _
    rw [eval_shiftedRowKernel]
    by_cases hi : i ∈ s
    · simp only [Matrix.of_apply, v, y, hi, ite_true, pow_succ]
      ring
    · simp only [Matrix.of_apply, v, y, hi, ite_false, one_mul]
  have hV : MvPolynomial.eval x (circularVandermonde n) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℝ) * (Matrix.vandermonde x).det := by
    rw [← det_descendingVandermonde_eq_sign, det_descendingVandermonde]
    simp only [circularVandermonde, map_prod, map_sub, MvPolynomial.eval_X]
  rw [shiftedCoefficientPolynomial, RingHom.map_det]
  change ((shiftedRowKernel delta s).map (MvPolynomial.eval x)).det = _
  have hscale := Matrix.det_mul_column v (Matrix.of (fun i j : Fin n => y i ^ (n - 1 - j.val)))
  simp only [Matrix.of_apply] at hscale
  rw [hM, hscale, det_descendingVandermonde_eq_sign, hdet, hd, hV]
  have hvprod : (∏ i, v i) = ∏ i ∈ s, x i := by
    dsimp only [v]
    rw [prod_ite_mem, univ_inter]
  rw [hvprod]
  ring

/-- Exact normalization of the evaluated shifted determinant by the original
source strip hook, on every valid vertical strip and positive parameter. -/
theorem shiftedCoefficientPolynomial_pieri_gauge {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s) :
    MvPolynomial.eval (signatureSpectralNode delta (top.raiseSet s hs)) (shiftedCoefficientPolynomial delta s) *
        shiftedHookNormalization delta top =
      MvPolynomial.eval (signatureSpectralNode delta (top.raiseSet s hs)) (circularVandermonde n) *
        stripHookProduct delta top s * shiftedHookNormalization delta (top.raiseSet s hs) := by
  rw [eval_shiftedCoefficientPolynomial delta s _ (signatureSpectralNode_strictAnti hd _).injective]
  have h := shiftedHookNormalization_raiseSet hd top s hs
  calc
    _ = MvPolynomial.eval (signatureSpectralNode delta (top.raiseSet s hs)) (circularVandermonde n) *
        (shiftedHookNormalization delta top * (∏ i ∈ s, signatureSpectralNode delta (top.raiseSet s hs) i) *
          nodeSubsetWeight (-delta) (signatureSpectralNode delta (top.raiseSet s hs)) s) := by ring
    _ = _ := by rw [← h]; ring

end CBetaE

end
