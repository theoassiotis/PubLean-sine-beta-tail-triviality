module

public import SineBetaMom.CJHyperbolicCoefficientTerminal
public import SineBetaMom.PhaseNormalization
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The real boundary coordinate in the phase convention of the pinned paper. -/
noncomputable def cjTerminalPhase (v : ℝ) : ℝ := Real.pi + 2 * Real.arctan v

theorem continuous_cjTerminalPhase : Continuous cjTerminalPhase :=
  continuous_const.add (Real.continuous_arctan.const_mul 2)

theorem cjTerminalPhase_mem (v : ℝ) : cjTerminalPhase v ∈ Ioo 0 (2*Real.pi) := by
  constructor
  · dsimp [cjTerminalPhase]; linarith [Real.neg_pi_div_two_lt_arctan v]
  · dsimp [cjTerminalPhase]; linarith [Real.arctan_lt_pi_div_two v]

theorem unitPoint_cjTerminalPhase (v : ℝ) : unitPoint (cjTerminalPhase v) = cjTerminalInverse v := by
  have hπ : unitPoint Real.pi = -1 := by rw [unitPoint, mul_comm, Complex.exp_pi_mul_I]
  rw [cjTerminalPhase, unitPoint_add, hπ, neg_one_mul, cjTerminalInverse_eq_unitPoint]

private theorem image_cjTerminalPhase : cjTerminalPhase '' univ = Ioo 0 (2*Real.pi) := by
  ext u
  constructor
  · rintro ⟨v, _, rfl⟩
    exact cjTerminalPhase_mem v
  · intro hu
    have h : u-Real.pi ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← image_cjTerminalAngle] at h
    obtain ⟨v, hv, hEq⟩ := h
    refine ⟨v,hv,?_⟩
    unfold cjTerminalPhase
    linarith

private theorem lintegral_cjTerminalPhase (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo 0 (2*Real.pi), f u) =
      ∫⁻ v : ℝ, ENNReal.ofReal (2 / (1 + v^2)) * f (cjTerminalPhase v) := by
  rw [← image_cjTerminalPhase]
  unfold cjTerminalPhase
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun v _ => ((hasDerivAt_cjTerminalAngle v).const_add _).hasDerivWithinAt)
      (fun x _ y _ hxy => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.arctan_mono hxy) (by norm_num)))]
  rw [Measure.restrict_univ]

/-- A real-skew Pearson boundary gives the exact tilted Haar terminal phase,
on the phase branch `[0,2π)`. This applies at zero tilt as well. -/
theorem measurePreserving_cjTerminalPhase (δ : ℝ) :
    MeasurePreserving cjTerminalPhase (cjPearsonLaw (δ+1)) (terminalLaw δ) := by
  refine ⟨continuous_cjTerminalPhase.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  let p := (2*Real.pi)⁻¹
  let C := cjThetaTerminalConstant δ
  let w (u : ℝ) := p*C*‖1-unitPoint u‖^(2*δ)
  have hw : Measurable (fun u => ENNReal.ofReal (w u)) := by dsimp [w]; fun_prop
  have hP : Measurable (fun v => ENNReal.ofReal (cjPearsonDensity (δ+1) v)) := by
    unfold cjPearsonDensity
    fun_prop
  rw [lintegral_map hf continuous_cjTerminalPhase.measurable, cjPearsonLaw,
    lintegral_withDensity_eq_lintegral_mul _ hP (show Measurable (fun v => f (cjTerminalPhase v)) from
      hf.comp continuous_cjTerminalPhase.measurable)]
  have he : terminalLaw δ = (volume.restrict (Ico 0 (2*Real.pi))).withDensity
      (fun u => ENNReal.ofReal (w u)) := by
    unfold terminalLaw w p C cjThetaTerminalConstant
    congr 1
    ext u
    congr 1
    ring
  rw [he, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    ← setLIntegral_congr (μ := volume) Ioo_ae_eq_Ico, lintegral_cjTerminalPhase]
  apply lintegral_congr
  intro v
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/(1+v^2))]
  congr 2
  have hJac := cjThetaTerminalDensity_inverse_mul_jacobian δ v
  dsimp [w,p,C]
  rw [unitPoint_cjTerminalPhase]
  rw [← hJac]
  ring

end SineBetaMom

end
