/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedJackHighestComponent

/-! # Uniform polynomial translations and their degree and symmetry properties -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def polynomialTranslation (n : ℕ) (c : ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C c)

theorem polynomialTranslation_comp (n : ℕ) (c d : ℝ) :
    (polynomialTranslation n c).comp (polynomialTranslation n d) = polynomialTranslation n (c + d) := by
  ext i
  simp [polynomialTranslation, map_add, add_assoc]

theorem polynomialTranslation_zero (n : ℕ) : polynomialTranslation n 0 = AlgHom.id ℝ _ := by
  ext i
  simp only [polynomialTranslation, MvPolynomial.aeval_X, MvPolynomial.C_0, add_zero, AlgHom.id_apply]

theorem polynomialTranslation_injective (n : ℕ) (c : ℝ) :
    Function.Injective (polynomialTranslation n c) := by
  intro p q h
  have he := congrArg (polynomialTranslation n (-c)) h
  change ((polynomialTranslation n (-c)).comp (polynomialTranslation n c)) p =
    ((polynomialTranslation n (-c)).comp (polynomialTranslation n c)) q at he
  simpa only [polynomialTranslation_comp, neg_add_cancel, polynomialTranslation_zero, AlgHom.id_apply] using he

theorem eval_polynomialTranslation {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (polynomialTranslation n c p) = MvPolynomial.eval (fun i => x i + c) p := by
  have he : (MvPolynomial.eval x).comp (polynomialTranslation n c).toRingHom =
      MvPolynomial.eval (fun i => x i + c) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [polynomialTranslation]
    · intro i
      simp [polynomialTranslation]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →+* ℝ => f p) he

theorem totalDegree_polynomialTranslation_le {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (polynomialTranslation n c p).totalDegree ≤ p.totalDegree := by
  change (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C c) p).totalDegree ≤ _
  exact totalDegree_eval₂_affine_le _ (fun i => totalDegree_X_add_C_le i c) p

theorem rename_polynomialTranslation {n : ℕ} (c : ℝ) (e : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.rename e (polynomialTranslation n c p) =
      polynomialTranslation n c (MvPolynomial.rename e p) := by
  have he : (MvPolynomial.rename e).comp (polynomialTranslation n c) =
      (polynomialTranslation n c).comp (MvPolynomial.rename e) := by
    ext i
    simp [polynomialTranslation]
  exact congrArg (fun f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ => f p) he

theorem isSymmetric_polynomialTranslation {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) : (polynomialTranslation n c p).IsSymmetric := by
  intro e
  rw [rename_polynomialTranslation, hp e]

end CBetaE

end
