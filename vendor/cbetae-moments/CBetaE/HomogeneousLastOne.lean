/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackBranchingRecursion
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fin.Rev

/-! # Recovering a homogeneous polynomial from a variable set to one

Homogeneous components distinguish the coefficients of the removed variable.
The final specialization removes the last variable and reverses the others.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem homogeneous_zero_of_first_one {R : Type*} [CommRing R] {n D : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) (hp : p.IsHomogeneous D)
    (hz : ((MvPolynomial.finSuccEquiv R n) p).eval 1 = 0) : p = 0 := by
  let F := MvPolynomial.finSuccEquiv R n p
  have hdeg : F.natDegree ≤ D := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree p 0).trans hp.totalDegree_le
  have hsum : (∑ j ∈ Finset.range (D + 1), F.coeff j) = 0 := by
    change F.eval 1 = 0 at hz
    rw [Polynomial.eval_eq_sum_range' (show F.natDegree < D + 1 by omega)] at hz
    simpa only [one_pow, mul_one] using hz
  have hcoeff (i : ℕ) : F.coeff i = 0 := by
    by_cases hi : i ≤ D
    · have hiHom : (F.coeff i).IsHomogeneous (D - i) :=
        hp.finSuccEquiv_coeff_isHomogeneous i (D - i) (by omega)
      have hh := congrArg (MvPolynomial.homogeneousComponent (D - i)) hsum
      simp only [map_sum, map_zero] at hh
      have he : (∑ j ∈ Finset.range (D + 1),
          MvPolynomial.homogeneousComponent (D - i) (F.coeff j)) = F.coeff i := by
        rw [Finset.sum_eq_single i]
        · exact MvPolynomial.homogeneousComponent_eq_self hiHom
        · intro j hj hji
          have hjD : j ≤ D := by have h := Finset.mem_range.mp hj; omega
          have hjHom : (F.coeff j).IsHomogeneous (D - j) :=
            hp.finSuccEquiv_coeff_isHomogeneous j (D - j) (by omega)
          rw [MvPolynomial.homogeneousComponent_of_mem hjHom, ite_eq_right (by omega)]
        · intro hni
          exact False.elim (hni (Finset.mem_range.mpr (by omega)))
      exact he.symm.trans hh
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  apply (MvPolynomial.finSuccEquiv R n).injective
  change F = (MvPolynomial.finSuccEquiv R n) 0
  rw [map_zero]
  exact Polynomial.ext (fun i => (hcoeff i).trans (Polynomial.coeff_zero i).symm)

/-- Set the original last variable to one and reverse the remaining variable order. -/
noncomputable def lastOneHom (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ →+* MvPolynomial (Fin n) ℝ :=
  (Polynomial.evalRingHom 1).comp
    ((MvPolynomial.finSuccEquiv ℝ n).toRingHom.comp (MvPolynomial.rename Fin.rev).toRingHom)

@[simp]
theorem lastOneHom_C (n : ℕ) (r : ℝ) : lastOneHom n (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [lastOneHom, MvPolynomial.finSuccEquiv_apply]

@[simp]
theorem lastOneHom_X_last (n : ℕ) : lastOneHom n (MvPolynomial.X (Fin.last n)) = 1 := by
  change Polynomial.eval 1 (MvPolynomial.finSuccEquiv ℝ n
    (MvPolynomial.rename Fin.rev (MvPolynomial.X (Fin.last n)))) = 1
  rw [MvPolynomial.rename_X, Fin.rev_last, MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X]

@[simp]
theorem lastOneHom_X_castSucc {n : ℕ} (i : Fin n) :
    lastOneHom n (MvPolynomial.X i.castSucc) = MvPolynomial.X i.rev := by
  change Polynomial.eval 1 (MvPolynomial.finSuccEquiv ℝ n
    (MvPolynomial.rename Fin.rev (MvPolynomial.X i.castSucc))) = _
  rw [MvPolynomial.rename_X, Fin.rev_castSucc, MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]

theorem lastOneHom_rename_castSucc {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    lastOneHom n (MvPolynomial.rename Fin.castSucc p) = MvPolynomial.rename Fin.rev p := by
  have h : (lastOneHom n).comp (MvPolynomial.rename Fin.castSucc).toRingHom =
      (MvPolynomial.rename Fin.rev).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change lastOneHom n (MvPolynomial.rename Fin.castSucc (MvPolynomial.C r)) =
        MvPolynomial.rename Fin.rev (MvPolynomial.C r)
      simp only [MvPolynomial.rename_C, lastOneHom_C]
    · intro i
      change lastOneHom n (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) =
        MvPolynomial.rename Fin.rev (MvPolynomial.X i)
      simp only [MvPolynomial.rename_X, lastOneHom_X_castSucc]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ => f p) h

theorem homogeneous_eq_of_lastOne {n D : ℕ} {p q : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p.IsHomogeneous D) (hq : q.IsHomogeneous D)
    (he : lastOneHom n p = lastOneHom n q) : p = q := by
  have hhom := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.rev) (hp.sub hq)
  have hzero : (MvPolynomial.rename Fin.rev) (p - q) = 0 := by
    apply homogeneous_zero_of_first_one _ hhom
    change lastOneHom n (p - q) = 0
    rw [map_sub, he, sub_self]
  have hi : Function.Injective (Fin.rev : Fin (n + 1) → Fin (n + 1)) :=
    Fin.rev_involutive.injective
  exact sub_eq_zero.mp ((MvPolynomial.rename_injective _ hi) (hzero.trans (map_zero _).symm))

theorem lastOneHom_jackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature (n + 1)) :
    lastOneHom n (jackPolynomial delta hd top) =
      ∑ mu : LowerSignature top, MvPolynomial.C (branchingProduct delta mu.val.val top.val) *
        MvPolynomial.rename Fin.rev (jackPolynomial delta hd mu.val) := by
  rw [jackPolynomial_branching]
  simp only [map_sum, map_mul, map_pow, lastOneHom_C, lastOneHom_rename_castSucc,
    lastOneHom_X_last, one_pow, mul_one]

end CBetaE

end
