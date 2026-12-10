module

public import SineBetaMom.HaarCircleMoment
public import SineBetaMom.OnePointAsymptotic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace SineBetaMom

private theorem integral_paraorthogonal_rpow_eq {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (θ r : ℝ) (hr : 0 ≤ r) :
    (∫ w : (ℕ → ℂ) × ℂ, ‖paraorthogonal w.1 n w.2 (unitPoint θ)‖^(2*r) ∂szegoLaw β hβ) =
      (∫ α, ‖szegoRev α n (unitPoint θ)‖^(2*r) ∂verblunskySequence β hβ) *
        (Real.Gamma (1+2*r) / Real.Gamma (1+r)^2) := by
  let P := verblunskySequence β hβ
  let F (α : ℕ → ℂ) := ‖szegoRev α n (unitPoint θ)‖^(2*r)
  let f (w : (ℕ → ℂ) × ℂ) := ‖paraorthogonal w.1 n w.2 (unitPoint θ)‖^(2*r)
  let g (η : ℂ) := ‖1-η‖^(2*r)
  have hg : Measurable g := by unfold g; fun_prop
  have hF : Integrable F P := by
    simpa [F, szegoJointPower] using
      (integrable_szegoJointPower β hβ n (r := fun _ : Fin 1 => 2*r)
        (fun _ => mul_nonneg two_pos.le hr) (fun _ => θ))
  have hf : Measurable f := by
    unfold f paraorthogonal
    apply Measurable.pow_const
    apply Measurable.norm
    have hm := (measurable_szegoPair_past n (unitPoint θ)).mono (verblunskyPast_le n) le_rfl
    exact (hm.snd.comp measurable_fst).sub ((measurable_snd.const_mul _).mul (hm.fst.comp measurable_fst))
  have hInt : Integrable f (szegoLaw β hβ) := by
    have hF' := (measurePreserving_fst (μ := P) (ν := uniformUnitPoint)).integrable_comp_of_integrable hF
    refine (hF'.const_mul ((2:ℝ)^(2*r))).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_szegoLaw_terminal_norm β hβ] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    change ‖paraorthogonal w.1 n w.2 (unitPoint θ)‖^(2*r) ≤ (2:ℝ)^(2*r)*F w.1
    rw [← Real.mul_rpow two_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_paraorthogonal_le w.1 n hw (norm_unitPoint θ)) (mul_nonneg two_pos.le hr)
  change (∫ w, f w ∂P.prod uniformUnitPoint) = _
  rw [integral_prod f hInt]
  calc
    _ = ∫ α, F α * (Real.Gamma (1+2*r) / Real.Gamma (1+r)^2) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
      let u := szegoPhasor α n (unitPoint θ)
      have hR := szegoRev_ne_zero_on_circle α hα (norm_unitPoint θ) n
      have hu : ‖u‖ = 1 := norm_szegoPhasor α (norm_unitPoint θ) hR
      have hfact (η : ℂ) : paraorthogonal α n η (unitPoint θ) =
          szegoRev α n (unitPoint θ)*(1-η*u) := by
        unfold paraorthogonal u szegoPhasor
        field_simp [hR]
      have hV (η : ℂ) : f (α,η) = F α*g (η*u) := by
        dsimp [f, F, g]
        rw [hfact, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      simp_rw [hV, integral_const_mul]
      have hRot := measurePreserving_uniformUnitPoint_mul hu
      have hMap := integral_map (μ := uniformUnitPoint) hRot.measurable.aemeasurable hg.aestronglyMeasurable
      rw [hRot.map_eq] at hMap
      rw [← hMap]
      exact congrArg (F α * ·) (integral_uniformUnitPoint_norm_one_sub_rpow hr)
    _ = _ := integral_mul_const _ _

/-- The Morris product can also be derived from the finite Killip–Nenciu law and
the real specialization of the mixed single-coefficient transform. -/
theorem circularMorrisIntegral_of_killipNenciu_mixedTransform (hKN : KillipNenciuFiniteEvaluations)
    (hT : VerblunskyMixedTransform) : CircularMorrisIntegral := by
  intro β r hβ hr N
  cases N with
  | zero =>
    let := circularLaw_isProbabilityMeasure hβ.le 0
    simp [onePointMoment, morrisProduct, characteristic]
  | succ n =>
    let F (z : Fin 1 → ℂ) := ‖z 0‖^(2*r)
    have hF : Measurable F := (measurable_pi_apply 0).norm.pow_const (2*r)
    have h := ((hKN β hβ (n+1) (Nat.succ_pos _) 1 (fun _ => 0)).comp hF).integral_eq
    simp only [F, Function.comp_apply, unitPoint_zero, Nat.add_sub_cancel] at h
    have h' : onePointMoment β r (n+1) =
        (∫ w, ‖paraorthogonal w.1 n w.2 (unitPoint 0)‖^(2*r) ∂szegoLaw β hβ) := by
      simpa only [onePointMoment, unitPoint_zero] using h
    rw [h', integral_paraorthogonal_rpow_eq hβ n 0 r hr,
      integral_szegoRev_rpow_eq_prod β hβ n 0 (2*r) (by positivity)]
    rw [morrisProduct, Finset.prod_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.Gamma_one, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [integral_verblunsky_norm_rpow_eq_of_mixedTransform hT hβ j (by positivity)]
    let a := 1+β*((j:ℝ)+1)/2
    have ha : a = 1+β/2*((j:ℝ)+1) := by dsimp [a]; ring
    simp only [coefficientGammaTransform, Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
    change (Complex.Gamma a * Complex.Gamma ((a:ℂ)+((2*r:ℝ):ℂ)) /
      (Complex.Gamma ((a:ℂ)+((2*r:ℝ):ℂ)/2) * Complex.Gamma ((a:ℂ)+((2*r:ℝ):ℂ)/2))).re = _
    rw [show ((2*r:ℝ):ℂ)/2 = (r:ℂ) by push_cast; ring]
    simp only [← Complex.ofReal_add, Complex.Gamma_ofReal, ← pow_two, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, Nat.cast_add, Nat.cast_one, ha]
    ring_nf

end SineBetaMom

end
