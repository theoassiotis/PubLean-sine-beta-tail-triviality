module

public import SineBetaMom.Processes
public import SineBetaMom.HaarCircleMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

/-- The terminal-angle density in equation (7) has mass one for all real
nonnegative tilts, including the Sineβ case. -/
theorem terminalLaw_isProbabilityMeasure {δ : ℝ} (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (terminalLaw δ) := by
  constructor
  let f (x : ℝ) := ‖(1:ℂ)-unitPoint x‖^(2*δ)
  let C := (2*Real.pi)⁻¹ * (Real.Gamma (1+δ))^2 / Real.Gamma (1+2*δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : Measurable f := by unfold f unitPoint; fun_prop
  have hfper : Function.Periodic f (2*Real.pi) := by
    intro t
    have h : unitPoint (2*Real.pi) = 1 := by
      unfold unitPoint
      rw [show Complex.I * ((2*Real.pi : ℝ):ℂ) = 2*Real.pi*Complex.I by push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    simp only [f, unitPoint_add, h, mul_one]
  have hI := integral_uniformUnitPoint_norm_one_sub_rpow hδ
  have hG : Measurable (fun z : ℂ => ‖(1:ℂ)-z‖^(2*δ)) := by fun_prop
  rw [uniformUnitPoint, integral_map continuous_unitPoint.measurable.aemeasurable hG.aestronglyMeasurable,
    uniformAngle, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi), smul_eq_mul] at hI
  change (2*Real.pi)⁻¹ * (∫ t in angleInterval, f t) = _ at hI
  have hShift : (∫ t in Ico (0:ℝ) (2*Real.pi), f t) = ∫ t in angleInterval, f t := by
    rw [angleInterval, integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simpa only [zero_add, show -Real.pi+2*Real.pi = Real.pi by ring] using hfper.intervalIntegral_add_eq 0 (-Real.pi)
  unfold terminalLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply (ENNReal.toReal_eq_one_iff _).mp
  change (∫⁻ x in Ico (0:ℝ) (2*Real.pi), ENNReal.ofReal (C*f x)).toReal = 1
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
    (hf.const_mul _).aestronglyMeasurable, integral_const_mul, hShift]
  dsimp [C]
  have hδ₁ : 0 < Real.Gamma (1+δ) := Real.Gamma_pos_of_pos (by positivity)
  have hδ₂ : 0 < Real.Gamma (1+2*δ) := Real.Gamma_pos_of_pos (by positivity)
  rw [show (2*Real.pi)⁻¹ * (Real.Gamma (1+δ))^2 / Real.Gamma (1+2*δ) *
      (∫ t in angleInterval, f t) =
      ((2*Real.pi)⁻¹ * (∫ t in angleInterval, f t)) *
        ((Real.Gamma (1+δ))^2 / Real.Gamma (1+2*δ)) by ring, hI]
  field_simp [hδ₁.ne',hδ₂.ne']

/-- The spectral drift in equation (6) is the derivative of the time change
in Li–Valkó Theorem 18. -/
theorem hasDerivAt_phaseTimeChange (β t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (β*s/4))
      (β/4*Real.exp (β*t/4)) t := by
  exact (((hasDerivAt_id t).const_mul β).div_const 4).exp.congr_deriv (by simp; ring)

theorem integral_phaseSpectralDrift (β spectral : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, spectral*(β/4)*Real.exp (β*t/4)) =
      spectral*(Real.exp (β*b/4)-Real.exp (β*a/4)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hD (t : ℝ) : HasDerivAt (fun s : ℝ => spectral*Real.exp (β*s/4))
      (spectral*(β/4)*Real.exp (β*t/4)) t := by
    exact ((hasDerivAt_phaseTimeChange β t).const_mul spectral).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- Under Li–Valkó's logarithmic time change the deterministic variance
integral of each Brownian coordinate is the elapsed real time. -/
theorem integral_phaseTimeChange_variance {β : ℝ} (hβ : 0 < β) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Real.exp (β*a/4)..Real.exp (β*b/4), 4/(β*u)) = b-a := by
  let l := Real.exp (β*a/4)
  let r := Real.exp (β*b/4)
  have hl : 0 < l := Real.exp_pos _
  have hlr : l ≤ r := Real.exp_le_exp.mpr (by gcongr)
  have hpos (u : ℝ) (hu : u ∈ uIcc l r) : 0 < u := by
    rw [uIcc_of_le hlr] at hu
    exact hl.trans_le hu.1
  have hD (u : ℝ) (hu : u ∈ uIcc l r) :
      HasDerivAt (fun v => (4/β)*Real.log v) (4/(β*u)) u := by
    apply ((Real.hasDerivAt_log (hpos u hu).ne').const_mul (4/β)).congr_deriv
    field_simp [hβ.ne', (hpos u hu).ne']
  have hInt : IntervalIntegrable (fun u : ℝ => 4/(β*u)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div ((continuous_const.mul continuous_id).continuousOn)
      (fun u hu => mul_ne_zero hβ.ne' (hpos u hu).ne')
  change (∫ u in l..r, 4/(β*u)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt]
  dsimp only [l, r]
  rw [Real.log_exp, Real.log_exp]
  field_simp [hβ.ne']

/-- The real and imaginary coefficients in the transformed complex phase
equation give the two Itô terms and the drift in equation (6). -/
theorem phase_complexCoefficient_re (p x y δ : ℝ) :
    ((Complex.exp (-(p : ℂ)*Complex.I) - 1) *
      ((x : ℂ) + Complex.I*(y : ℂ) - Complex.I*(δ : ℂ))).re =
      (Real.cos p-1)*x + Real.sin p*y - δ*Real.sin p := by
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
  ring

end SineBetaMom

end
