module

public import SineBetaMom.SecularCartwright
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private theorem log_norm_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} (hc : f c ≠ 0) {R : ℝ} (hR : 0 < R) :
    Real.log ‖f c‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) c R := by
  let U := closedBall c |R|
  have hAnalytic : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  rw [hAnalytic.circleAverage_log_norm hR.ne' hc]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ U
  · have hD : 0 ≤ MeromorphicOn.divisor f U u := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAnalytic u
    apply mul_nonneg (by exact_mod_cast hD)
    by_cases hcu : c = u
    · simp [hcu]
    have hdist : ‖c - u‖ ≤ R := by
      have hh := mem_closedBall.mp hu
      rw [abs_of_pos hR, dist_comm, dist_eq_norm] at hh
      exact hh
    have hn : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcu)
    exact Real.log_nonneg (by
      rw [← div_eq_mul_inv, le_div_iff₀ hn, one_mul]
      exact hdist)
  · have hzero : MeromorphicOn.divisor f U u = 0 := by
      by_contra! h
      exact hu ((MeromorphicOn.divisor f U).supportWithinDomain h)
    simp [U, hzero]

private theorem circleAverage_eq_setAverage {f : ℂ → ℝ} (c : ℂ) (R : ℝ) :
    Real.circleAverage f c R = ⨍ t in Ioc 0 (2 * Real.pi), f (circleMap c R t) := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    average_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]

private theorem normPower_circleAverage_nonneg {f : ℂ → ℂ} (r : ℝ) (c : ℂ) (R : ℝ) :
    0 ≤ Real.circleAverage (fun z => ‖f z‖ ^ r) c R := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- The power mean inequality for an entire function, from Jensen's formula
and Jensen's inequality for the exponential. -/
theorem norm_rpow_le_circleAverage_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (c : ℂ) :
    ‖f c‖ ^ r ≤ Real.circleAverage (fun z => ‖f z‖ ^ r) c R := by
  by_cases hc : f c = 0
  · simpa only [hc, norm_zero, Real.zero_rpow hr.ne'] using normPower_circleAverage_nonneg (f := f) r c R
  let g (z : ℂ) := r * Real.log ‖f z‖
  have hAnalytic : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hNearly : ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≠ 0 := by
    rcases hAnalytic.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact (hc (h (mem_univ c))).elim
    · exact h.filter_mono (Filter.codiscreteWithin_mono (subset_univ _))
  have hEq : Real.exp ∘ g =ᶠ[codiscreteWithin (sphere c |R|)] (fun z => ‖f z‖ ^ r) := by
    filter_upwards [hNearly] with z hz
    change Real.exp (r * Real.log ‖f z‖) = ‖f z‖ ^ r
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]
  have hG : CircleIntegrable g c R := by
    have hlog := ((hAnalytic.mono (subset_univ (sphere c |R|))).meromorphicOn).circleIntegrable_log_norm
    exact hlog.const_mul r
  have hExpG : CircleIntegrable (Real.exp ∘ g) c R := by
    apply CircleIntegrable.congr_codiscreteWithin hEq.symm
    exact ((hf.continuous.norm.rpow_const (fun _ => Or.inr hr.le)).comp
      (continuous_circleMap c R)).intervalIntegrable _ _
  have hJensen : Real.exp (Real.circleAverage g c R) ≤ Real.circleAverage (Real.exp ∘ g) c R := by
    rw [circleAverage_eq_setAverage, circleAverage_eq_setAverage]
    have hvol : (volume : Measure ℝ) (Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
      rw [Real.volume_Ioc, sub_zero]
    exact convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
      (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
      (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun _ => mem_univ _) hG.1 hExpG.1
  calc
    ‖f c‖ ^ r = Real.exp (r * Real.log ‖f c‖) := by rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hc), mul_comm]
    _ ≤ Real.exp (r * Real.circleAverage (fun z => Real.log ‖f z‖) c R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_norm_le_circleAverage hf hc hR) hr.le)
    _ = Real.exp (Real.circleAverage g c R) := by
      congr 1
      change r • Real.circleAverage (fun z => Real.log ‖f z‖) c R = Real.circleAverage
        (r • fun z => Real.log ‖f z‖) c R
      rw [Real.circleAverage_smul]
    _ ≤ Real.circleAverage (Real.exp ∘ g) c R := hJensen
    _ = _ := Real.circleAverage_congr_codiscreteWithin hEq hR.ne'

private theorem ofReal_circleAverage_eq_lintegral {g : ℂ → ℝ} (hg : Continuous g)
    (hg₀ : ∀ z, 0 ≤ g z) (c : ℂ) (R : ℝ) :
    ENNReal.ofReal (Real.circleAverage g c R) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (g (circleMap c R t)) := by
  rw [Real.circleAverage_eq_integral_add (η := -Real.pi),
    intervalIntegral.integral_comp_add_right (f := fun t => g (circleMap c R t)),
    zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hInt : IntegrableOn (fun θ => g (circleMap c R θ)) (Ioo (-Real.pi) Real.pi) :=
    ((hg.comp (continuous_circleMap c R)).continuousOn.integrableOn_compact
      (K := Icc (-Real.pi) Real.pi) isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => hg₀ _)]

private theorem lintegral_unitBall_polarCoord {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in ball (0 : ℂ) 1, f z) =
      ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal R *
        ∫⁻ t in Ioo (-Real.pi) Real.pi, f (circleMap 0 R t) := by
  let T := Complex.polarCoord.target
  let S := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hT : MeasurableSet T := by
    dsimp only [T]
    rw [Complex.polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S ⊆ T := by
    simp only [S, T, Complex.polarCoord_target]
    exact Set.prod_mono Ioo_subset_Ioi_self subset_rfl
  have hmap (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
    simp
  let G (p : ℝ × ℝ) := ENNReal.ofReal p.1 * f (circleMap 0 p.1 p.2)
  have hG : Measurable G := by
    have hCircle : Measurable (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap
      fun_prop
    exact measurable_fst.ennreal_ofReal.mul (hf.comp hCircle)
  calc
    _ = ∫⁻ p in T, ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) := by
      rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
      rfl
    _ = ∫⁻ p in S, G p := by
      rw [← inter_eq_left.mpr hST, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT] with p hp
      have hP : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := by
        simpa only [T, Complex.polarCoord_target, mem_prod, mem_Ioi] using hp
      have hMem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 ↔ p ∈ S := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hP.1]
        simp [S, hP.1, hP.2]
      by_cases hpS : p ∈ S
      · rw [indicator_of_mem hpS, indicator_of_mem (hMem.mpr hpS), smul_eq_mul, hmap]
      · rw [indicator_of_notMem hpS, indicator_of_notMem (fun h => hpS (hMem.mp h)), smul_zero]
    _ = _ := by
      dsimp only [S]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hG.aemeasurable]
      apply lintegral_congr fun R => ?_
      have hMeas : Measurable (fun t => f (circleMap 0 R t)) := hf.comp (continuous_circleMap 0 R).measurable
      change (∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal R * f (circleMap 0 R t)) = _
      exact lintegral_const_mul (ENNReal.ofReal R) hMeas

private theorem lintegral_id_Ioo_zero_one :
    (∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal R) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : IntegrableOn (fun R : ℝ => R) (Ioc 0 1) :=
    (continuous_id.continuousOn.integrableOn_compact (K := Icc (0 : ℝ) 1) isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hh : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)] fun R => R :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hh, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

/-- The disk mean form of the subharmonic inequality needed for exponential type. -/
theorem norm_rpow_le_diskAverage_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (c : ℂ) :
    ENNReal.ofReal Real.pi * ENNReal.ofReal (‖f c‖ ^ r) ≤
      ∫⁻ z in ball c 1, ENNReal.ofReal (‖f z‖ ^ r) := by
  let g (z : ℂ) := ‖f z‖ ^ r
  have hCont : Continuous g := hf.continuous.norm.rpow_const (fun _ => Or.inr hr.le)
  have hNonneg (z : ℂ) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  let F (z : ℂ) := ENNReal.ofReal (g z)
  have hF : Measurable F := hCont.measurable.ennreal_ofReal
  have hTranslate := (measurePreserving_add_left (volume : Measure ℂ) c).setLIntegral_comp_preimage
    (measurableSet_ball : MeasurableSet (ball c 1)) hF
  have hPreimage : (fun z : ℂ => c + z) ⁻¹' ball c 1 = ball 0 1 := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rw [hPreimage] at hTranslate
  let a := ENNReal.ofReal (2 * Real.pi)
  have hCircle (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) :
      a * F c ≤ ∫⁻ t in Ioo (-Real.pi) Real.pi, F (c + circleMap 0 R t) := by
    have hMean := ENNReal.ofReal_le_ofReal (norm_rpow_le_circleAverage_of_entire hf hr hR.1 c)
    have hMean' : a * F c ≤ a * ENNReal.ofReal (Real.circleAverage g c R) := by gcongr
    have hCancel : a * ENNReal.ofReal (2 * Real.pi)⁻¹ = 1 := by
      dsimp only [a]
      rw [← ENNReal.ofReal_mul Real.two_pi_pos.le, mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
    rw [ofReal_circleAverage_eq_lintegral hCont hNonneg, ← mul_assoc, hCancel, one_mul] at hMean'
    simpa only [circleMap, zero_add, F] using hMean'
  have hLower : (∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal R * (a * F c)) ≤
      ∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal R *
        ∫⁻ t in Ioo (-Real.pi) Real.pi, F (c + circleMap 0 R t) := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro R hR
    have h := hCircle R hR
    gcongr
  have hLowerEq : (∫⁻ R in Ioo (0 : ℝ) 1, ENNReal.ofReal R * (a * F c)) =
      ENNReal.ofReal Real.pi * F c := by
    have hm : Measurable (fun R : ℝ => ENNReal.ofReal R) := measurable_id.ennreal_ofReal
    rw [lintegral_mul_const _ hm, lintegral_id_Ioo_zero_one,
      ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 2
    ring
  have hPolar := lintegral_unitBall_polarCoord (f := fun z => F (c + z))
    (hF.comp (measurable_const.add measurable_id))
  rw [← hPolar, hLowerEq, hTranslate] at hLower
  exact hLower

/-- The area mean form of the growth argument removes the general Poisson
premise. Balls of radius one centred at points in the radius-k disk lie inside
the radius-(k+1) disk, whose expected power integral has a summable Markov tail. -/
theorem ae_cartwrightExponentialBound_of_disk_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ξ : Ω → ℂ → ℂ} (hm : Measurable (Function.uncurry ξ))
    (hentire : ∀ᵐ ω ∂μ, Differentiable ℂ (ξ ω)) {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hMoment : ∀ z : ℂ, (∫⁻ ω, ENNReal.ofReal (‖ξ ω z‖ ^ r) ∂μ) ≤
      ENNReal.ofReal (D * Real.exp (r * ‖z‖ / 2))) :
    ∀ᵐ ω ∂μ, CartwrightExponentialBound (ξ ω) := by
  let R (k : ℕ) := (k : ℝ) + 1
  let G (ω : Ω) (z : ℂ) := ENNReal.ofReal (‖ξ ω z‖ ^ r)
  let B (k : ℕ) (ω : Ω) := ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in ball (0 : ℂ) (R k), G ω z
  have hG : Measurable (Function.uncurry G) := (hm.norm.pow_const r).ennreal_ofReal
  have hInt (k : ℕ) : Measurable (fun ω => ∫⁻ z in ball (0 : ℂ) (R k), G ω z) := hG.lintegral_prod_right'
  have hB (k : ℕ) : Measurable (B k) := (hInt k).const_mul _
  refine ae_cartwrightExponentialBound_of_moment_majorants hr hD hB (fun k => ?_) ?_
  · dsimp only [B]
    rw [lintegral_const_mul _ (hInt k), lintegral_lintegral_swap hG.aemeasurable]
    calc
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in ball (0 : ℂ) (R k),
          ENNReal.ofReal (D * Real.exp (r * R k / 2)) := by
        have h : (∫⁻ z in ball (0 : ℂ) (R k), ∫⁻ ω, G ω z ∂μ) ≤
            ∫⁻ z in ball (0 : ℂ) (R k), ENNReal.ofReal (D * Real.exp (r * R k / 2)) := by
          apply setLIntegral_mono' measurableSet_ball
          intro z hz
          have hzR : ‖z‖ ≤ R k := (mem_ball_zero_iff.mp hz).le
          refine (hMoment z).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hr.le) (by norm_num))) hD.le
        gcongr
      _ = _ := by
        have hR : 0 ≤ R k := by dsimp [R]; positivity
        have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
          rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
        rw [lintegral_const, Measure.restrict_apply_univ, Complex.volume_ball, hpi,
          ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR _),
          ← ENNReal.ofReal_mul (mul_nonneg hD.le (Real.exp_nonneg _)),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
        congr 1
        dsimp only [R]
        field_simp [Real.pi_ne_zero]
  · filter_upwards [hentire] with ω hω k z hz
    have hSubset : ball z 1 ⊆ ball (0 : ℂ) (R k) := by
      intro w hw
      have hdist := dist_triangle w z (0 : ℂ)
      rw [dist_zero_right, dist_zero_right] at hdist
      exact mem_ball_zero_iff.mpr (hdist.trans_lt (by
        dsimp only [R]
        linarith [mem_ball.mp hw]))
    have hLin : (∫⁻ w in ball z 1, G ω w) ≤ ∫⁻ w in ball (0 : ℂ) (R k), G ω w :=
      lintegral_mono' (Measure.restrict_mono_set _ hSubset) le_rfl
    calc
      ENNReal.ofReal (‖ξ ω z‖ ^ r) = ENNReal.ofReal Real.pi⁻¹ *
          (ENNReal.ofReal Real.pi * ENNReal.ofReal (‖ξ ω z‖ ^ r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ B k ω := by
        have h := (norm_rpow_le_diskAverage_of_entire hω hr z).trans hLin
        dsimp only [B]
        gcongr

/-- Proposition 2.10 under the pre-product compact-uniform coupling and the sharp moment bound. -/
theorem proposition2_10_of_coupling_disk_mean {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hP : IsPhaseModel P β δ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) : ∀ᵐ ω ∂P.law, IsCartwright (ξ ω) := by
  have := hP.1
  obtain ⟨D, hD, hMoment⟩ := secular_complex_moment_bound C hsharp hβ hδ hδ (by linarith : δ ≤ 2 * δ)
  refine C.entire.and ?_
  exact (ae_cartwrightExponentialBound_of_disk_mean C.jointlyMeasurable C.entire hδ hD hMoment).and
    (secular_weighted_log_lintegral_lt_top C hP hsharp hβ hδ)

end SineBetaMom

end
