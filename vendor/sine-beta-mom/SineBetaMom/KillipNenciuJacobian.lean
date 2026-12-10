module

public import SineBetaMom.FiniteOPUCChart
public import SineBetaMom.FiniteOPUCDeterminant
public import SineBetaMom.SpectralMomentDerivative
public import SineBetaMom.CoefficientMomentDerivative
public import SineBetaMom.SpectralWeightGammaDensity
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

namespace SineBetaMom

private theorem vandermonde_fourth_eq_circularWeight_sq {N : ℕ} (θ : Angles N) :
    (∏ i : Fin N, ∏ j ∈ Iio i, ‖unitPoint (θ i) - unitPoint (θ j)‖^4) =
      (circularWeight 2 θ)^2 := by
  have hIio (i : Fin N) : Iio i = univ.filter (fun j => j < i) := by ext; simp
  unfold circularWeight pairProduct
  simp only [hIio, Finset.prod_filter, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have h2 (u : ℝ) : (u^(2 : ℝ))^2 = u^4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, ← pow_mul]
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, norm_sub_rev (unitPoint (θ j)) (unitPoint (θ i))]
    exact (h2 _).symm
  · simp [hij]

private theorem abs_division_of_moment_eq {J W V s P h B : ℝ} {n : ℕ}
    (hW : 0 < W) (hs : 0 < s) (hP : 0 < P) (hh : 0 < h)
    (hB : B = 2^n*s^(2*n+1)*h*P^2)
    (hDet : W * V = s^(n+1)*P*h)
    (hEq : W * V^2 = J * B) :
    J = s*h/(2^n*W) := by
  have hBV : 0 < B := by rw [hB]; positivity
  have hVV : V = (s^(n+1)*P*h)/W := (eq_div_iff hW.ne').mpr ((mul_comm V W).trans hDet)
  have hPow : (s^(n+1))^2 = s^(2*n+1)*s := by
    rw [← pow_mul, show (n+1)*2 = (2*n+1)+1 by omega, pow_succ]
  apply mul_right_cancel₀ hBV.ne'
  rw [← hEq, hVV, hB, div_pow, mul_pow, mul_pow, hPow]
  field_simp [hW.ne', show (2:ℝ)^n ≠ 0 by positivity]

/-- The real absolute Jacobian of the forward spectral chart. The formula
uses raw weights, with the total mass retained as an independent coordinate. -/
theorem abs_det_fderiv_knSpectralToCoefficient_of_locally_eq {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n)
    (hDiff : DifferentiableAt ℝ knSpectralToCoefficient x)
    (hLocal : knCoefficientLaurentMoments ∘ knSpectralToCoefficient =ᶠ[𝓝 x]
      knSpectralLaurentMoments) :
    |(fderiv ℝ knSpectralToCoefficient x).det| =
      spectralGammaJacobianFactor (∑ i, knChartWeight x i) (knChartWeight x)
        (fun j : Fin n => knChartVerblunsky x j.val) := by
  let w := knChartWeight x
  let θ := knChartAngle x
  let z := knChartNode x
  let s := ∑ i, w i
  let a := knChartCoefficient (knSpectralToCoefficient x)
  let h := szegoNormProduct a
  have hα (j : ℕ) (hj : j ≤ n) : a j = finiteVerblunsky z w j :=
    knChartCoefficient_of_spectral_eq x hx.1 (knSortedSpectralChart_node_injective hx) hj
  have hResid (j : ℕ) (hj : j < n) : 0 < 1 - ‖a j‖^2 := by
    rw [hα j hj.le]
    have hLt := norm_finiteVerblunsky_lt_one (knChartNode_norm x)
      (knSortedSpectralChart_node_injective hx) hx.1 (show j + 1 < n+1 by omega)
    nlinarith [norm_nonneg (finiteVerblunsky z w j)]
  have hPos (j : ℕ) (hj : j ≤ n) : 0 < h j := by
    apply Finset.prod_pos
    intro k hk
    exact hResid k ((Finset.mem_range.mp hk).trans_le hj)
  have hs : 0 < s := Finset.sum_pos (fun i _ => hx.1 i) ⟨0, Finset.mem_univ _⟩
  have hW : 0 < ∏ i, w i := Finset.prod_pos fun i _ => hx.1 i
  have hGramNorm (j : ℕ) (hj : j ≤ n) :
      atomicPolynomialNormSq z w (finiteOPUCPolynomial z w j) = s * h j := by
    rw [finiteOPUC_normSq_eq_mass_mul_prod (knChartNode_norm x)
      (knSortedSpectralChart_node_injective hx) hx.1 j (by omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [hα k ((Finset.mem_range.mp hk).le.trans hj)]
  have hGram :
      (∏ i, w i) * circularWeight 2 θ =
        s^(n+1) * (∏ j : Fin n, h j.val) * h n := by
    have e1 := det_atomicMomentMatrix z w
    have e2 := det_atomicMomentMatrix_eq_opucNormSq_prod (knChartNode_norm x)
      (knSortedSpectralChart_node_injective hx) hx.1
    have e3 : (∏ i, w i) * pairProduct (fun i j => ‖z i-z j‖^2) =
        ∏ j : Fin (n+1), atomicPolynomialNormSq z w (finiteOPUCPolynomial z w j.val) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, ← e2, e1]
    have e4 : pairProduct (fun i j => ‖z i-z j‖^2) = circularWeight 2 θ := by
      simp only [z, θ, knChartNode, circularWeight, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast]
    rw [e4] at e3
    rw [e3]
    calc
      _ = ∏ j : Fin (n+1), s * h j.val :=
        Finset.prod_congr rfl (fun j _ => hGramNorm j.val (by omega))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, mul_assoc]
  have hF : knMomentDifferential (knCoefficientLaurentMoments ∘ knSpectralToCoefficient) x =
      knMomentDifferential knSpectralLaurentMoments x := by
    unfold knMomentDifferential
    rw [hLocal.fderiv_eq]
  have hEq := norm_det_knMomentDifferential_comp
    ((differentiable_knCoefficientLaurentMoments n).differentiableAt) hDiff
  rw [hF, norm_det_knMomentDifferential_spectral, vandermonde_fourth_eq_circularWeight_sq,
    norm_det_knMomentDifferential_coefficient _ (by simpa only [knSpectralToCoefficient_mass] using hs.le)
      (hPos n le_rfl).le, knSpectralToCoefficient_mass] at hEq
  simp only [abs_of_pos (hx.1 _)] at hEq
  have hEq' : (∏ i, w i) * (circularWeight 2 θ)^2 =
      |(fderiv ℝ knSpectralToCoefficient x).det| *
        ((2 : ℝ)^n*s^(2*n+1)*h n*(∏ j : Fin n, h j.val)^2) := by
    simpa only [w, θ, a, h, s, Finset.prod_pow] using hEq
  have hJ := abs_division_of_moment_eq hW hs
    (Finset.prod_pos (fun j _ => hPos j.val j.isLt.le)) (hPos n le_rfl) rfl hGram hEq'
  rw [hJ]
  unfold spectralGammaJacobianFactor
  congr 2
  unfold h szegoNormProduct spectralGammaResidual
  rw [Fin.prod_univ_eq_prod_range (fun j => 1 - ‖knChartVerblunsky x j‖^2)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [hα j ((Finset.mem_range.mp hj).le)]
  rfl

end SineBetaMom

end
