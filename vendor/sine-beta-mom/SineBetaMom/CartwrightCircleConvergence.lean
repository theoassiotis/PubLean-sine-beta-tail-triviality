module

public import SineBetaMom.CartwrightPoissonArea
public import SineBetaMom.CartwrightGoodSelection
public import SineBetaMom.CartwrightTauberian
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace SineBetaMom

private theorem conj_entire_of_real_ofReal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hR : ∀ t : ℝ, (f (t : ℂ)).im = 0) (z : ℂ) : f (conj z) = conj (f z) := by
  let g : ℂ → ℂ := conj ∘ f ∘ conj
  have hg : Differentiable ℂ g := fun z => by
    have h := (hf (conj z)).conj_conj
    rwa [Complex.conj_conj] at h
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
  have hLocal : ∃ᶠ w : ℂ in 𝓝[≠] 0, f w = g w :=
    hT.frequently (Eventually.of_forall fun t : ℝ => by
      change f (t : ℂ) = conj (f (conj (t : ℂ)))
      rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hR t)]).frequently
  have hEq : f = g := AnalyticOnNhd.eq_of_frequently_eq (fun w _ => hf.analyticAt w)
    (fun w _ => hg.analyticAt w) hLocal
  have h := congrFun hEq (conj z)
  simpa only [g, Function.comp_apply, Complex.conj_conj] using h

private theorem circleMap_two_pi_sub (R θ : ℝ) :
    circleMap 0 R (2 * Real.pi - θ) = conj (circleMap 0 R θ) := by
  rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 R (-θ),
    circleMap_zero, circleMap_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private noncomputable def upperCircleError (f : ℂ → ℂ) (σ R : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal
    (abs (Real.log ‖f (circleMap 0 R θ)‖ - σ * |(circleMap 0 R θ).im|) / R)

private theorem upperCircleError_eq_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hReal : ∀ t : ℝ, (f (t : ℂ)).im = 0) (σ : ℝ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.circleAverage (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R) =
      ENNReal.ofReal Real.pi⁻¹ * upperCircleError f σ R := by
  let u (z : ℂ) := abs (Real.log ‖f z‖ - σ * |z.im|) / R
  let v (θ : ℝ) := u (circleMap 0 R θ)
  have hLog : CircleIntegrable (fun z => Real.log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)
  have hLine : CircleIntegrable (fun z => σ * |z.im|) 0 R :=
    (show Continuous (fun θ : ℝ => σ * |(circleMap 0 R θ).im|) by fun_prop).intervalIntegrable ..
  have hU : CircleIntegrable u 0 R := (hLog.sub hLine).abs.div_const R
  have hV : IntervalIntegrable v volume 0 (2 * Real.pi) := hU
  have hSide : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hV₁ : IntervalIntegrable v volume 0 Real.pi := hV.mono_set
    (by rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_right hSide)
  have hV₂ : IntervalIntegrable v volume Real.pi (2 * Real.pi) := hV.mono_set
    (by rw [uIcc_of_le hSide, uIcc_of_le Real.two_pi_pos.le]; exact Icc_subset_Icc_left Real.pi_pos.le)
  have hReflect (θ : ℝ) : v (2 * Real.pi - θ) = v θ := by
    rw [show v (2 * Real.pi - θ) = u (circleMap 0 R (2 * Real.pi - θ)) from rfl, circleMap_two_pi_sub]
    dsimp [u, v]
    rw [conj_entire_of_real_ofReal hf hReal, Complex.norm_conj, abs_neg]
  have hEq : (∫ θ in Real.pi..2 * Real.pi, v θ) = ∫ θ in (0 : ℝ)..Real.pi, v θ := by
    have h := intervalIntegral.integral_comp_sub_left (f := v) (a := 0) (b := Real.pi) (2 * Real.pi)
    simp_rw [hReflect, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    exact h.symm
  have hSum := intervalIntegral.integral_add_adjacent_intervals hV₁ hV₂
  rw [hEq] at hSum
  have hN (θ : ℝ) : 0 ≤ v θ := div_nonneg (abs_nonneg _) hR.le
  have hAv : Real.circleAverage u 0 R = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, v θ := by
    rw [Real.circleAverage_def, smul_eq_mul]
    change (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, v θ) = _
    rw [← hSum]
    field_simp
    ring
  change ENNReal.ofReal (Real.circleAverage u 0 R) = _
  rw [hAv, ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact (show Integrable v (volume.restrict (Ioc 0 Real.pi)) from hV₁.1).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  · exact Eventually.of_forall hN

private theorem measurable_circleErrorTerms {f : ℂ → ℂ} (hf : Continuous f) (σ R : ℝ) :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
      (abs (Real.log ‖f (circleMap 0 (R * p.1) p.2)‖ -
        σ * |(circleMap 0 (R * p.1) p.2).im|) / (R * p.1))) := by
  have hc : Continuous (fun p : ℝ × ℝ => circleMap 0 (R * p.1) p.2) := by
    simp only [circleMap_zero]
    fun_prop
  have hL := Real.measurable_log.comp (hf.comp hc).norm.measurable
  have hI := ((continuous_const.mul (Complex.continuous_im.comp hc).abs) :
    Continuous (fun p : ℝ × ℝ => σ * |(circleMap 0 (R * p.1) p.2).im|)).measurable
  exact ((continuous_abs.measurable.comp (hL.sub hI)).div
    (continuous_const.mul continuous_fst).measurable).ennreal_ofReal

private theorem lintegral_upperCircleError_le_area {f : ℂ → ℂ} (hf : Continuous f)
    (σ : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Icc (1 / 2 : ℝ) 1, upperCircleError f σ (R * r)) ≤
      4 * cartwrightUpperAreaError (fun z => Real.log ‖f z‖) σ R := by
  let e := Complex.measurableEquivRealProd
  let box : Set ℂ := e ⁻¹' cartwrightUpperRectangle
  let err := fun z : ℂ => ENNReal.ofReal |Real.log ‖f ((R : ℂ) * z)‖ / R - σ * z.im|
  let F := box.indicator err
  have hArea : (∫⁻ z : ℂ, F z) = cartwrightUpperAreaError (fun z => Real.log ‖f z‖) σ R := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hE : F ∘ e.symm = cartwrightUpperRectangle.indicator (fun p => err (e.symm p)) := by
      funext p
      by_cases hp : p ∈ cartwrightUpperRectangle
      · have hpB : e.symm p ∈ box := by simpa [box] using hp
        simp [F, hp, hpB]
      · have hpB : e.symm p ∉ box := by simpa [box] using hp
        simp [F, hp, hpB]
    change (∫⁻ p, (F ∘ e.symm) p) = _
    rw [hE, lintegral_indicator measurableSet_cartwrightUpperRectangle]
    rfl
  let P := _root_.polarCoord.target
  let W := Icc (1 / 2 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi
  have hSub : W ⊆ P := by
    intro p hp
    rw [show P = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from
      Complex.polarCoord_target]
    exact ⟨lt_of_lt_of_le (by norm_num) hp.1.1,
      ⟨(neg_lt_zero.mpr Real.pi_pos).trans hp.2.1, hp.2.2⟩⟩
  let H (p : ℝ × ℝ) := ENNReal.ofReal
    (abs (Real.log ‖f (circleMap 0 (R * p.1) p.2)‖ -
      σ * |(circleMap 0 (R * p.1) p.2).im|) / (R * p.1))
  have hMH : Measurable H := measurable_circleErrorTerms hf σ R
  have hW : (∫⁻ r in Icc (1 / 2 : ℝ) 1, upperCircleError f σ (R * r)) = ∫⁻ p in W, H p := by
    change _ = ∫⁻ p in Icc (1 / 2 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, H p ∂(volume.prod volume)
    rw [← Measure.prod_restrict, lintegral_prod _ hMH.aemeasurable]
    rfl
  let A (p : ℝ × ℝ) := ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)
  have hPA : (∫⁻ p in P, A p) = ∫⁻ z : ℂ, F z := Complex.lintegral_comp_polarCoord_symm F
  rw [hW, ← hArea, ← hPA]
  calc
    _ ≤ ∫⁻ p in W, 4 * A p := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc.prod measurableSet_Ioo : MeasurableSet W)]
        with p hp
      let z := Complex.polarCoord.symm p
      have hSin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
      have hr : 0 < p.1 := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hp.1.1
      have hi : z.im = p.1 * Real.sin p.2 := by
        simp only [z, Complex.polarCoord_symm_apply, Complex.mul_im, Complex.add_im,
          Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, zero_mul, mul_zero, mul_one, add_zero, zero_add]
      have he : z.re = p.1 * Real.cos p.2 := by
        simp only [z, Complex.polarCoord_symm_apply, Complex.mul_re, Complex.add_re,
          Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
      have hZim : 0 < z.im := hi.symm ▸ mul_pos hr hSin
      have hB : z ∈ box := by
        have hR₁ : |z.re| ≤ 1 := by
          rw [he, abs_mul, abs_of_pos hr]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr.le).trans (by simpa using hp.1.2)
        have hI₁ : z.im ≤ 1 := by
          rw [hi]
          exact (mul_le_mul_of_nonneg_left (Real.sin_le_one _) hr.le).trans (by simpa using hp.1.2)
        have hR₂ : |z.re| ≤ 2 := hR₁.trans (by norm_num)
        exact ⟨abs_le.mp hR₂, ⟨hZim, hI₁.trans_lt (by norm_num)⟩⟩
      have hMap : circleMap 0 (R * p.1) p.2 = (R : ℂ) * z := by
        dsimp only [z]
        rw [circleMap_zero, Complex.exp_mul_I, Complex.polarCoord_symm_apply,
          Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      have hIm : ((R : ℂ) * z).im = R * z.im := by simp [Complex.mul_im]
      have h2 : 1 ≤ 4 * p.1 ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (show 1 / 2 ≤ p.1 from hp.1.1) 2
        nlinarith
      let l := |Real.log ‖f ((R : ℂ) * z)‖ / R - σ * z.im|
      have hNorm : abs (Real.log ‖f ((R : ℂ) * z)‖ - σ * |((R : ℂ) * z).im|) / (R * p.1) = l / p.1 := by
        rw [hIm, abs_of_pos (mul_pos hR hZim)]
        have hE : Real.log ‖f ((R : ℂ) * z)‖ - σ * (R * z.im) =
            R * (Real.log ‖f ((R : ℂ) * z)‖ / R - σ * z.im) := by field_simp
        rw [hE, abs_mul, abs_of_pos hR]
        change R * l / (R * p.1) = _
        field_simp
      have hl : 0 ≤ l := abs_nonneg _
      have hL : l / p.1 ≤ 4 * p.1 * l := by
        refine (div_le_iff₀ hr).mpr ?_
        nlinarith [mul_le_mul_of_nonneg_right h2 hl]
      dsimp [H]
      rw [hMap, hNorm]
      change ENNReal.ofReal (l / p.1) ≤ 4 * (ENNReal.ofReal p.1 * F z)
      rw [show F z = ENNReal.ofReal l by exact indicator_of_mem hB _,
        ← ENNReal.ofReal_mul hr.le, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ∫⁻ p in P, 4 * A p := lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _ = _ := lintegral_const_mul' 4 _ (by norm_num)

private theorem countable_realPoints_of_localFiniteness {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) :
    points.Countable := by
  apply (Set.countable_iUnion (fun n : ℕ => (hLocal n).countable)).mono
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨n, hx, abs_le.mp hn⟩

/-- The real-zero Cartwright circle error vanishes along nearby regular
radii. Poisson representation gives area convergence up to the boundary.
In polar coordinates this gives small relative radial averages, and the
countable zero radii can be excluded from the good set. -/
theorem realZeroCartwrightIndicatorAsymptotics_checked : RealZeroCartwrightIndicatorAsymptotics := by
  intro f points hf h₀ hReal hLocal hZeros hSimple
  have hF (z : ℂ) (hz : 0 < z.im) : f z ≠ 0 := by
    intro h
    obtain ⟨t, _, rfl⟩ := hZeros ▸ (show z ∈ f ⁻¹' {0} from h)
    simp only [Complex.ofReal_im, lt_irrefl] at hz
  obtain ⟨σ, hArea⟩ := tendsto_cartwrightUpperAreaError_of_logNorm hf hF
  let e := upperCircleError f σ
  have hFour := ENNReal.Tendsto.const_mul (a := 4) hArea (Or.inr (by norm_num))
  rw [mul_zero] at hFour
  have hAve : Tendsto (fun R : ℝ => ∫⁻ r in Icc (1 / 2 : ℝ) 1, e (R * r)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFour (Eventually.of_forall fun _ => zero_le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR => lintegral_upperCircleError_le_area hf.1.continuous σ hR)
  let bad := abs '' points
  have hBad : bad.Countable := (countable_realPoints_of_localFiniteness hLocal).image _
  obtain ⟨good, hReg, hNear, hE⟩ := exists_nearbyGoodRadii_of_radial_average hBad hAve
  have hgReg : good ⊆ regularZeroRadii points := by
    intro R hR
    obtain ⟨hR₀, hNot⟩ := hReg hR
    exact ⟨hR₀, fun x hx h => hNot ⟨x, hx, h⟩⟩
  refine ⟨σ, good, hgReg, hNear, ?_⟩
  have hU := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Real.pi⁻¹) hE (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hU
  have hRealT := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hU
  rw [ENNReal.toReal_zero] at hRealT
  refine hRealT.congr' ?_
  filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun R hR => hgReg hR)] with R hR
  change (ENNReal.ofReal Real.pi⁻¹ * upperCircleError f σ R).toReal =
    Real.circleAverage (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R
  rw [← upperCircleError_eq_circleAverage hf.1 hReal σ hR.1, ENNReal.toReal_ofReal]
  exact Real.circleAverage_nonneg_of_nonneg fun z _ => div_nonneg (abs_nonneg _) hR.1.le

/-- Levin's real, simple-zero Cartwright factorization as used in
Proposition 2.8, using the proved deterministic indicator asymptotics. -/
theorem realZeroCartwrightFactorization_checked : RealZeroCartwrightFactorization :=
  realZeroCartwrightFactorization_of_indicator realZeroCartwrightIndicatorAsymptotics_checked

end SineBetaMom

end
