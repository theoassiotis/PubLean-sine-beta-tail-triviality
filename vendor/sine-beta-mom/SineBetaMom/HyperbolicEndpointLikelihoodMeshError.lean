module

public import SineBetaMom.HyperbolicEndpointLikelihoodRemainder
public import SineBetaMom.BrownianUniformMeshPerturbation
public import SineBetaMom.BrownianPredictableTiltMesh
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace SineBetaMom

noncomputable def hyperbolicEndpointShift (q δ x y : ℝ) : ℝ × ℝ :=
  (hyperbolicEndpointThetaX q δ x y, hyperbolicEndpointThetaY q δ x y)

noncomputable def brownianLogTiltScore (dt : ℝ) (θ z : ℝ × ℝ) : ℝ :=
  θ.1*z.1 + θ.2*z.2 - (θ.1^2+θ.2^2)*dt/2

theorem gaussianPlanarTilt_eq_exp_logTiltScore (dt : ℝ≥0) (θ z : ℝ × ℝ) :
    gaussianPlanarTilt dt θ z = ENNReal.ofReal (Real.exp (brownianLogTiltScore dt θ z)) := by
  unfold gaussianPlanarTilt brownianLogTiltScore
  congr 2
  ring

theorem toReal_brownianPredictableTiltDensity_eq_exp {P : PhaseModel} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (θ : ℕ → P.Sample → ℝ × ℝ) (n : ℕ) (ω : P.Sample) :
    (brownianPredictableTiltDensity P τ θ n ω).toReal = Real.exp (∑ j ∈ Finset.range n,
      brownianLogTiltScore (τ (j+1)-τ j) (θ j ω) (noiseIncrement P (τ j) (τ (j+1)) ω)) := by
  unfold brownianPredictableTiltDensity
  rw [Real.exp_sum]
  simp only [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [gaussianPlanarTilt_eq_exp_logTiltScore, Real.coe_toNNReal _ (sub_nonneg.mpr (hτ (Nat.le_succ j))),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The exact one-step likelihood split into the discrete exponential score,
the centered quadratic features and the errors from the frozen horizontal step. -/
theorem abs_hyperbolicEndpointLikelihoodStep_error_le {δ R : ℝ} (hR : 0 ≤ R)
    (hRem : ∀ (q x y a v : ℝ), 0 < y →
      |Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp v) /
        hyperbolicEndpointWeight q δ x y) -
          hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤ R*(|a|+|v|)^3)
    {q x y : ℝ} (hy : 0 < y) (w v e : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    let c := δ+1/2
    let θ := hyperbolicEndpointShift q δ x y
    let S := |w|+|v|
    let D := |e|+|c| * dt
    |Real.log (hyperbolicEndpointWeight q δ (x+y*(w+e)) (y*Real.exp (v-c*dt)) /
      hyperbolicEndpointWeight q δ x y) -
       (brownianLogTiltScore dt θ (w,v) + θ.1*e +
        ∑ i : Fin 3, hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y i *
          brownianQuadraticFeature i dt (w,v))| ≤
        R*(S+D)^3+3*hyperbolicEndpointLikelihoodCoeffBound δ*(2*S+D)*D := by
  intro c θ S D
  let a := w+e
  let d := -(c*dt)
  let L := Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp (v-c*dt)) /
    hyperbolicEndpointWeight q δ x y)
  let B := brownianLogTiltScore dt θ (w,v) + θ.1*e + ∑ i : Fin 3,
    hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y i * brownianQuadraticFeature i dt (w,v)
  let C := hyperbolicEndpointStepLogHeightPolynomial q δ x y a (v-c*dt)
  let K := hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y
  let M := hyperbolicEndpointLikelihoodCoeffBound δ
  have hM : 0 < M := hyperbolicEndpointLikelihoodCoeffBound_pos δ
  have hAbsD : |d| = |c| * dt := by rw [show d = -(c*dt) from rfl, abs_neg, abs_mul, abs_of_nonneg hdt]
  have hRadius : |a|+|v-c*dt| ≤ S+D := by
    calc
      _ ≤ (|w|+|e|)+(|v|+|d|) := add_le_add (abs_add_le w e) (by
        simpa only [d, sub_eq_add_neg] using abs_add_le v d)
      _ = _ := by dsimp only [S,D]; rw [hAbsD]; ring
  have hLC : |L-C| ≤ R*(S+D)^3 :=
    (hRem q x y a (v-c*dt) hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hRadius 3) hR)
  have hEq : C-B = ∑ i : Fin 3, K i *
      (brownianQuadraticFeature i 0 (w+e,v+d)-brownianQuadraticFeature i 0 (w,v)) := by
    dsimp only [C,B,a]
    rw [hyperbolicEndpointStepLogHeightPolynomial_split hy]
    have hv : v-(δ+1/2)*dt = v+d := by simp [d,c,sub_eq_add_neg]
    rw [hv]
    dsimp only [brownianLogTiltScore, θ, hyperbolicEndpointShift, K]
    ring
  have hErr : |C-B| ≤ 3*M*(2*S+D)*D := by
    rw [hEq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, M*((2*S+D)*D) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        apply mul_le_mul (abs_hyperbolicEndpointLikelihoodQuadraticCoeff_le hy i) _
          (abs_nonneg _) hM.le
        simpa only [S,D,hAbsD] using abs_brownianQuadraticFeature_zero_add_sub_le i w v e d
      _ = _ := by simp [mul_assoc]
  change |L-B| ≤ _
  rw [show L-B = (L-C)+(C-B) by ring]
  exact (abs_add_le _ _).trans (add_le_add hLC hErr)

end SineBetaMom

end
