module

public import SineBetaMom.BrownianNoiseExistenceScalar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SineBetaMom

/-- The finite absolute even moment of a standard real Gaussian. -/
noncomputable def brownianEvenMoment (p : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (2*p)) ∂gaussianReal 0 1

theorem brownianEvenMoment_ne_top (p : ℕ) : brownianEvenMoment p ≠ ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1)
    (2*p : ℕ)).integrable_norm_pow' (p := 2*p)
  have h' : Integrable (fun x : ℝ => |x| ^ (2*p)) (gaussianReal 0 1) := h
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : ℝ =>
    pow_nonneg (abs_nonneg x) _)).mp h'.hasFiniteIntegral).ne

private theorem brownianEvenMoment_scaled (p : ℕ) (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (2*p)) ∂gaussianReal 0 v) =
      brownianEvenMoment p * ENNReal.ofReal ((v : ℝ)^p) := by
  let s := Real.sqrt (v : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hv : (⟨s^2, sq_nonneg s⟩ : ℝ≥0) = v := NNReal.eq hs2
  have hLaw : (gaussianReal 0 1).map (fun x => s * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul s, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hv
  rw [← hLaw, lintegral_map (by fun_prop) (by fun_prop)]
  have hMul (x : ℝ) :
      ENNReal.ofReal (|s*x| ^ (2*p)) =
        ENNReal.ofReal ((v : ℝ)^p) * ENNReal.ofReal (|x| ^ (2*p)) := by
    rw [abs_mul, abs_of_nonneg hs, mul_pow,
      show s ^ (2*p) = (v : ℝ)^p by rw [pow_mul, hs2],
      ENNReal.ofReal_mul (pow_nonneg v.coe_nonneg _)]
  simp_rw [hMul]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]
  rfl

/-- An even-moment tail bound for an arbitrary pair of times of a real Brownian law. -/
theorem measure_brownianIncrement_tail {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {p : ℕ} (hp : 0 < p) (s t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ dist (ω t) (ω s)} ≤
      brownianEvenMoment p * ENNReal.ofReal ((dist t s)^p / ε^(2*p)) := by
  let f (x : ℝ) := ENNReal.ofReal (|x| ^ (2*p))
  let Z (ω : OneSidedRealPath) := ω t - ω s
  have hf : Measurable f := by unfold f; fun_prop
  have hZ : Measurable Z := (ContinuousMap.measurable_eval t).sub
    (ContinuousMap.measurable_eval s)
  have hA : {ω : OneSidedRealPath | ε ≤ dist (ω t) (ω s)} =
      {ω | ENNReal.ofReal (ε ^ (2*p)) ≤ f (Z ω)} := by
    ext ω
    simp only [mem_ofPred_eq, Real.dist_eq, f, Z, ENNReal.ofReal_le_ofReal_iff
      (pow_nonneg (abs_nonneg _) _)]
    exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by omega : (2*p) ≠ 0)).symm
  have hεp : 0 < ε ^ (2*p) := pow_pos hε _
  have hD : ENNReal.ofReal (ε ^ (2*p)) ≠ 0 := (ENNReal.ofReal_pos.mpr hεp).ne'
  rw [hA]
  refine (meas_ge_le_lintegral_div (hf.comp hZ).aemeasurable hD ENNReal.ofReal_ne_top).trans_eq ?_
  change (∫⁻ ω, f (Z ω) ∂μ) / _ = _
  rw [show (∫⁻ ω, f (Z ω) ∂μ) = ∫⁻ x, f x ∂μ.map Z from (lintegral_map hf hZ).symm]
  have hMap : μ.map Z = gaussianReal 0 (nndist (t : ℝ) (s : ℝ)) := (hW.hasLaw_sub t s).map_eq
  rw [hMap, show (∫⁻ x, f x ∂gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) = _ from
    brownianEvenMoment_scaled p (nndist (t : ℝ) (s : ℝ)),
    ENNReal.ofReal_div_of_pos hεp]
  simp only [div_eq_mul_inv, mul_assoc]
  rfl

end SineBetaMom

end
