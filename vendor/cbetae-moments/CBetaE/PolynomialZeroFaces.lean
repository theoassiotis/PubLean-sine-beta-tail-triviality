/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PolynomialTranslation
public import CBetaE.JackZeroStability

/-! # Symmetric zero faces and exact division by the coordinate product -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

def extendLastPermutation {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem eval_setLastVariableZero {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (setLastVariableZero n p) = MvPolynomial.eval (Fin.snoc x 0) p := by
  have he : (MvPolynomial.eval x).comp (setLastVariableZero n) = MvPolynomial.eval (Fin.snoc x 0) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, setLastVariableZero_C, MvPolynomial.eval_C]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [RingHom.comp_apply, setLastVariableZero_last, map_zero, MvPolynomial.eval_X, Fin.snoc_last]
      · simp only [RingHom.comp_apply, setLastVariableZero, MvPolynomial.eval₂Hom_X',
          Fin.lastCases_castSucc, MvPolynomial.eval_X, Fin.snoc_castSucc]
  exact congrArg (fun f : MvPolynomial (Fin (n + 1)) ℝ →+* ℝ => f p) he

theorem totalDegree_setLastVariableZero_le {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (setLastVariableZero n p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_eval₂_affine_le
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.totalDegree_zero, Nat.zero_le]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.totalDegree_X, le_refl]

theorem setLastVariableZero_rename_extend {n : ℕ} (e : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    setLastVariableZero n (MvPolynomial.rename (extendLastPermutation e) p) =
      MvPolynomial.rename e (setLastVariableZero n p) := by
  have he : (setLastVariableZero n).comp (MvPolynomial.rename (extendLastPermutation e)).toRingHom =
      (MvPolynomial.rename e).toRingHom.comp (setLastVariableZero n) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change setLastVariableZero n (MvPolynomial.rename (extendLastPermutation e) (MvPolynomial.C c)) =
        MvPolynomial.rename e (setLastVariableZero n (MvPolynomial.C c))
      rw [MvPolynomial.rename_C, setLastVariableZero_C, MvPolynomial.rename_C]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [extendLastPermutation, setLastVariableZero]
  exact congrArg (fun f : MvPolynomial (Fin (n + 1)) ℝ →+* MvPolynomial (Fin n) ℝ => f p) he

theorem isSymmetric_setLastVariableZero {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (hp : p.IsSymmetric) : (setLastVariableZero n p).IsSymmetric := by
  intro e
  rw [← setLastVariableZero_rename_extend, hp (extendLastPermutation e)]

noncomputable def zeroVariable {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun k => if k = i then 0 else MvPolynomial.X k)

theorem X_dvd_sub_zeroVariable {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.X i ∣ p - zeroVariable i p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [zeroVariable]
  | add p q hp hq =>
    rw [map_add]
    have he : p + q - (zeroVariable i p + zeroVariable i q) =
        (p - zeroVariable i p) + (q - zeroVariable i q) := by ring
    rw [he]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul]
    by_cases hk : k = i
    · subst k
      simp only [zeroVariable, MvPolynomial.aeval_X, ite_true, mul_zero, sub_zero, dvd_mul_left]
    · have he : zeroVariable i (MvPolynomial.X k) = MvPolynomial.X k := by simp [zeroVariable, hk]
      rw [he, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem X_last_dvd_of_setLastVariableZero_eq_zero {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : setLastVariableZero n p = 0) :
    MvPolynomial.X (Fin.last n) ∣ p := by
  have he : (zeroVariable (Fin.last n)).toRingHom =
      (MvPolynomial.rename Fin.castSucc).toRingHom.comp (setLastVariableZero n) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [zeroVariable]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [zeroVariable, setLastVariableZero]
  have hz : zeroVariable (Fin.last n) p = 0 := by
    change (zeroVariable (Fin.last n)).toRingHom p = 0
    rw [he, RingHom.comp_apply, hp, map_zero]
  simpa only [hz, sub_zero] using X_dvd_sub_zeroVariable (Fin.last n) p

theorem coordinateProduct_dvd_of_setLastVariableZero_eq_zero {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hsym : p.IsSymmetric) (hp : setLastVariableZero n p = 0) :
    (∏ i : Fin (n + 1), MvPolynomial.X i) ∣ p := by
  have hl := X_last_dvd_of_setLastVariableZero_eq_zero p hp
  apply prod_dvd_of_distinct_primes
  · intro i _
    exact MvPolynomial.prime_X
  · intro i _ j _ hij
    exact fun h => hij (MvPolynomial.X_dvd_X.mp h)
  · intro i _
    have he := map_dvd (MvPolynomial.rename (Equiv.swap (Fin.last n) i)).toRingHom hl
    change MvPolynomial.rename (Equiv.swap (Fin.last n) i) (MvPolynomial.X (Fin.last n)) ∣
      MvPolynomial.rename (Equiv.swap (Fin.last n) i) p at he
    rw [MvPolynomial.rename_X, Equiv.swap_apply_left, hsym _] at he
    exact he

theorem isSymmetric_coordinateProduct (n : ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).IsSymmetric := by
  intro e
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  exact Fintype.prod_equiv e _ _ (fun i => rfl)

theorem coordinateProduct_ne_zero (n : ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) ≠ 0 := by
  exact prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)

theorem totalDegree_coordinateProduct (n : ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree = n := by
  have hh := MvPolynomial.IsHomogeneous.prod univ (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℝ i)
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    hh.totalDegree (coordinateProduct_ne_zero n)

theorem isSymmetric_of_coordinateProduct_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) (he : p = (∏ i : Fin n, MvPolynomial.X i) * q) : q.IsSymmetric := by
  intro e
  apply mul_left_cancel₀ (coordinateProduct_ne_zero n)
  have hs := hp e
  rw [he, map_mul, isSymmetric_coordinateProduct n e] at hs
  exact hs

end CBetaE

end
