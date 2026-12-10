/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.InterlacingResidueSurjectivity
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The explicit derivative of the interlacing residue coordinates -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def residueDerivative {n : ℕ} (z : Fin (n + 1) → ℝ) (_hz : StrictAnti z)
    (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k))⁻¹ •
      ∑ j : Fin n, (∏ k ∈ Finset.univ.erase j, (z i.castSucc - y k)) •
        (-ContinuousLinearMap.proj j)

theorem hasFDerivAt_interlacingResidueCoordinates {n : ℕ} (z : Fin (n + 1) → ℝ)
    (hz : StrictAnti z) (y : Fin n → ℝ) :
    HasFDerivAt (interlacingResidueCoordinates z hz) (residueDerivative z hz y) y := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hf (j : Fin n) : HasFDerivAt (fun x : Fin n → ℝ => z i.castSucc - x j)
      (-ContinuousLinearMap.proj j) y :=
    (hasFDerivAt_apply (𝕜 := ℝ) j y).const_sub (z i.castSucc)
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) (𝕜 := ℝ)
    (fun j (_ : j ∈ Finset.univ) => hf j)
  have hd := hp.const_smul (∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k))⁻¹
  convert hd using 1
  ext x
  change (∏ j : Fin n, (z i.castSucc - x j)) /
      (∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k)) =
    (∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k))⁻¹ *
      (∏ j : Fin n, (z i.castSucc - x j))
  ring

noncomputable def residueDerivativeMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => -(∏ k ∈ Finset.univ.erase j, (z i.castSucc - y k)) /
    (∏ k ∈ Finset.univ.erase i.castSucc, (z i.castSucc - z k))

theorem residueDerivative_apply {n : ℕ} (z : Fin (n + 1) → ℝ) (hz : StrictAnti z)
    (y v : Fin n → ℝ) (i : Fin n) :
    residueDerivative z hz y v i = ∑ j : Fin n, residueDerivativeMatrix z y i j * v j := by
  simp only [residueDerivative, residueDerivativeMatrix, ContinuousLinearMap.pi_apply,
    smul_apply, _root_.sum_apply, neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem residueDerivative_toMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) (hz : StrictAnti z)
    (y : Fin n → ℝ) :
    LinearMap.toMatrix' (residueDerivative z hz y).toLinearMap = residueDerivativeMatrix z y := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change residueDerivative z hz y (Pi.single j 1) i = _
  rw [residueDerivative_apply]
  simp [residueDerivativeMatrix, Pi.single_apply]

end CBetaE

end
