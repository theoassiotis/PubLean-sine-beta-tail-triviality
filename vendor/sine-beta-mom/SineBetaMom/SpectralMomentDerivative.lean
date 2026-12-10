module

public import SineBetaMom.KNJacobianMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open scoped BigOperators Matrix

namespace SineBetaMom

theorem unitPoint_zpow_eq_exp (θ : ℝ) (r : ℤ) :
    unitPoint θ ^ r = Complex.exp (Complex.I * (θ : ℂ) * (r : ℂ)) := by
  rw [unitPoint, ← Complex.exp_int_mul]
  congr 1
  ring

theorem differentiable_knSpectralLaurentMoments (n : ℕ) :
    Differentiable ℝ (knSpectralLaurentMoments (n := n)) := by
  refine differentiable_pi.mpr fun j => ?_
  simp only [knSpectralLaurentMoments, knChartWeight, knChartAngle, unitPoint_zpow_eq_exp]
  fun_prop

private theorem knMomentEquiv_position {n : ℕ} (j : KNChartIndex n) :
    finProdFinEquiv (knMomentEquiv n j) = knMomentPosition n j := by
  change finProdFinEquiv (finProdFinEquiv.symm (knMomentPosition n j)) = knMomentPosition n j
  exact finProdFinEquiv.apply_symm_apply _

/-- The complex spectral derivative is the Laurent Vandermonde moment matrix
expressed in the mass, paired-moment and terminal ordering. -/
theorem knMomentDifferential_spectral {n : ℕ} (x : KNChart n) :
    knMomentDifferential knSpectralLaurentMoments x =
      (spectralLaurentJacobian (-(n : ℤ)) (fun i => unitPoint (knChartAngle x i))
        (knChartWeight x)).submatrix (knMomentEquiv n) (knMomentEquiv n) := by
  classical
  ext i j
  let e := knMomentEquiv n
  let k := knLaurentExponent j
  let g (a : Fin (n+1)) (t : ℝ) : ℂ :=
    (knChartWeight (knCoordinateLine x i t) a : ℂ) *
      Complex.exp (Complex.I * (knChartAngle (knCoordinateLine x i t) a : ℂ) * (k : ℂ))
  let dw (a : Fin (n+1)) : ℂ := if e.symm (a,0) = i then 1 else 0
  let dθ (a : Fin (n+1)) : ℂ := if e.symm (a,1) = i then 1 else 0
  let z (a : Fin (n+1)) : ℂ := unitPoint (knChartAngle x a)^k
  let dg (a : Fin (n+1)) : ℂ :=
    dw a * z a + (knChartWeight x a : ℂ) * (Complex.I * dθ a * (k : ℂ)) * z a
  have hg (a : Fin (n+1)) : HasDerivAt (g a) (dg a) 0 := by
    have hw := (hasDerivAt_knCoordinateLine_apply x i (e.symm (a,0))).ofReal_comp
    have ht := (hasDerivAt_knCoordinateLine_apply x i (e.symm (a,1))).ofReal_comp
    have hE := (((ht.const_mul Complex.I).mul_const (k : ℂ)).cexp)
    convert hw.mul hE using 1
    · rfl
    · simp only [dg, z, unitPoint_zpow_eq_exp, knCoordinateLine_zero, dw, dθ, knChartWeight,
        knChartAngle, e, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one]
      ring
  have hD : HasDerivAt (fun t => knSpectralLaurentMoments (knCoordinateLine x i t) j)
      (∑ a, dg a) 0 := by
    simp only [knSpectralLaurentMoments, unitPoint_zpow_eq_exp]
    exact HasDerivAt.fun_sum (A := g) fun a _ => hg a
  rw [knMomentDifferential_apply_of_hasDerivAt
    ((differentiable_knSpectralLaurentMoments n).differentiableAt) hD]
  simp only [Matrix.submatrix_apply, spectralLaurentJacobian, Matrix.of_apply, knMomentEquiv_position,
    ← sub_eq_add_neg]
  change (∑ a, dg a) =
    (if (e i).2 = 0 then z (e i).1 else
      (knChartWeight x (e i).1 : ℂ)*Complex.I*(k : ℂ)*z (e i).1)
  rw [Finset.sum_eq_single (e i).1]
  · have h : (e i).2 = 0 ∨ (e i).2 = 1 := by omega
    rcases h with h | h
    · have hw : e.symm ((e i).1, 0) = i := by
        rw [← h, Prod.mk.eta, e.symm_apply_apply]
      have ht : e.symm ((e i).1, 1) ≠ i := by
        intro h'
        have hh := congrArg (fun a => (e a).2) h'
        simp [h] at hh
      simp [dg, dw, dθ, hw, ht, h]
    · have ht : e.symm ((e i).1, 1) = i := by
        rw [← h, Prod.mk.eta, e.symm_apply_apply]
      have hw : e.symm ((e i).1, 0) ≠ i := by
        intro h'
        have hh := congrArg (fun a => (e a).2) h'
        simp [h] at hh
      simp [dg, dw, dθ, hw, ht, h, show (1 : Fin 2) ≠ 0 by decide, mul_assoc]
  · intro a _ ha
    have hneq (b : Fin 2) : e.symm (a,b) ≠ i := by
      intro h
      have h' := congrArg (fun t => (e t).1) h
      exact ha (by simpa using h')
    simp [dg, dw, dθ, hneq]
  · simp

theorem norm_det_knMomentDifferential_spectral {n : ℕ} (x : KNChart n) :
    ‖(knMomentDifferential knSpectralLaurentMoments x).det‖ =
      (∏ i, |knChartWeight x i|) *
        (∏ i : Fin (n+1), ∏ j ∈ Finset.Iio i,
          ‖unitPoint (knChartAngle x i) - unitPoint (knChartAngle x j)‖^4) := by
  rw [knMomentDifferential_spectral, Matrix.det_submatrix_equiv_self]
  exact norm_det_spectralLaurentJacobian _ _ _ fun i => norm_unitPoint _

end SineBetaMom

end
