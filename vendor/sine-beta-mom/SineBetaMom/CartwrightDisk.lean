module

public import SineBetaMom.SecularProducts
public import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The real first Fourier coefficient of the boundary log modulus, with
the radius scaling in the differentiated disk formula. -/
noncomputable def cartwrightBoundaryCoefficient (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  (Real.circleAverage (fun z => (2 / z) * (Real.log ‖f z‖ : ℂ)) 0 R).re

private theorem hasDerivAt_log_norm_real_of_complex {f : ℂ → ℂ} {a : ℂ} {x : ℝ}
    (hf : HasDerivAt f a (x : ℂ)) (hx : f (x : ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f (t : ℂ)‖) (a / f (x : ℂ)).re x := by
  let g : ℂ → ℂ := fun z => f z / f (x : ℂ)
  have hg : HasDerivAt g (a / f (x : ℂ)) (x : ℂ) := hf.div_const _
  have h1 : g (x : ℂ) = 1 := div_self hx
  have hLog := (Complex.hasDerivAt_log (h1 ▸ Complex.one_mem_slitPlane)).comp (x : ℂ) hg
  rw [h1, inv_one, one_mul] at hLog
  apply (hLog.real_of_complex.add_const (Real.log ‖f (x : ℂ)‖)).congr_of_eventuallyEq
  filter_upwards [(continuous_ofReal.continuousAt.tendsto (x := x)).eventually
    (hf.continuousAt.eventually_ne hx)] with t ht
  change Real.log ‖f (t : ℂ)‖ = (Complex.log (g (t : ℂ))).re + Real.log ‖f (x : ℂ)‖
  rw [Complex.log_re, show g (t : ℂ) = f (t : ℂ) / f (x : ℂ) from rfl,
    norm_div, Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hx)]
  ring

private theorem circleIntegrable_log_norm_of_analytic {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |R|)) :
    CircleIntegrable (fun z => Real.log ‖f z‖) 0 R :=
  (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm

private theorem hasDerivAt_log_norm_real_of_harmonic {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hA : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) R))
    (hN : ∀ z ∈ closedBall (0 : ℂ) R, h z ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖h (t : ℂ)‖) (cartwrightBoundaryCoefficient h R) 0 := by
  let v : ℂ → ℝ := fun z => Real.log ‖h z‖
  let vC : ℂ → ℂ := fun z => (v z : ℂ)
  have hvA : InnerProductSpace.HarmonicOnNhd v (closedBall (0 : ℂ) R) :=
    fun z hz => (hA z hz).harmonicAt_log_norm (hN z hz)
  have hvI : CircleIntegrable v 0 R := circleIntegrable_log_norm_of_analytic (by rwa [abs_of_pos hR])
  have hvIC : CircleIntegrable vC 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hvI ⊢
    exact Complex.ofRealCLM.integrable_comp hvI
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) |R| := by simpa only [mem_sphere, dist_self, abs_of_pos hR] using hR.ne
  have hDer := (hasDerivAt_circleAverage_herglotzRieszKernel_smul hvIC h0).real_of_complex
    (z := 0)
  have hCoeff : (Real.circleAverage (fun z => (2 * z / (z - 0) ^ 2) • vC z) 0 R).re =
      cartwrightBoundaryCoefficient h R := by
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz₀ : z ≠ 0 := fun hz0 => h0 (hz0 ▸ hz)
    simp only [sub_zero, smul_eq_mul, vC, v]
    congr 1
    field_simp
  rw [hCoeff] at hDer
  apply hDer.congr_of_eventuallyEq
  filter_upwards [(continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).eventually
    (ball_mem_nhds (0 : ℂ) hR)] with t ht
  have ht' : (t : ℂ) ∈ ball (0 : ℂ) R := by simpa only [mem_ball, ofReal_zero] using ht
  have ht₀ : (t : ℂ) ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    exact (mem_ball.mp ht').ne
  change v (t : ℂ) = (Real.circleAverage
    (fun ζ => herglotzRieszKernel 0 (t : ℂ) ζ • (v ζ : ℂ)) 0 R).re
  rw [re_circleAverage_herglotzRieszKernel_smul hvI ht₀,
    hvA.circleAverage_re_herglotzRieszKernel_smul ht']

/-- For a zero-free analytic function on the closed disk, the scaled
boundary coefficient is the real logarithmic derivative at the centre. -/
theorem cartwrightBoundaryCoefficient_eq_logDeriv_of_zero_free {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hA : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) R))
    (hN : ∀ z ∈ closedBall (0 : ℂ) R, h z ≠ 0) :
    cartwrightBoundaryCoefficient h R = (deriv h 0 / h 0).re := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  exact (hasDerivAt_log_norm_real_of_harmonic hR hA hN).unique
    (hasDerivAt_log_norm_real_of_complex (by simpa only [ofReal_zero] using
      (hA 0 h0).differentiableAt.hasDerivAt) (by simpa only [ofReal_zero] using hN 0 h0))

/-- A locally finite real set has precisely its points of absolute value
strictly below the truncation radius in the finite symmetric window. -/
theorem mem_symmetricTruncation_of_finite {points : Set ℝ} {R x : ℝ}
    (hLocal : (points ∩ Icc (-R) R).Finite) :
    x ∈ symmetricTruncation points R ↔ x ∈ points ∧ |x| < R := by
  have hF : (points ∩ {x : ℝ | |x| < R}).Finite := hLocal.subset fun _ hx =>
    ⟨hx.1, abs_le.mp (le_of_lt hx.2)⟩
  rw [symmetricTruncation, dite_eq_left hF]
  exact hF.mem_toFinset

private theorem meromorphicOrderAt_eq_zero_of_entire_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) : meromorphicOrderAt f z = 0 :=
  (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz

/-- For a radius avoiding the zeros, multiplying by the finite canonical
factors yields a holomorphic zero-free correction on the closed disk. -/
theorem exists_cartwright_disk_correction {f : ℂ → ℂ} {points : Set ℝ} {R : ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0) (hR : 0 < R)
    (hLocal : (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) (hBoundary : ∀ x ∈ points, |x| ≠ R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0 : ℂ) R) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, g z ≠ 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0 →
        g z = (∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z) * f z := by
  classical
  let e : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  let s := (symmetricTruncation points R).map e
  let A := closedBall (0 : ℂ) R
  have hA : AnalyticOnNhd ℂ f A := fun z _ => hf.analyticAt z
  have hOrd : ∀ z : A, meromorphicOrderAt f z ≠ ⊤ := by
    rw [← hA.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall (Metric.isConnected_closedBall hR.le)]
    exact ⟨⟨0, mem_closedBall_self hR.le⟩, by
      simp [meromorphicOrderAt_eq_zero_of_entire_ne_zero hf hf₀]⟩
  have hZero (z : ℂ) : f z = 0 ↔ z ∈ Complex.ofReal '' points := by
    rw [← hZeros, mem_preimage, mem_singleton_iff]
  have hMem (z : ℂ) : z ∈ s ↔ f z = 0 ∧ z ∈ ball 0 R := by
    rw [hZero, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxP, hxr⟩ := (mem_symmetricTruncation_of_finite hLocal).mp hx
      exact ⟨⟨x, hxP, rfl⟩, by simpa [e, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hxr⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxB⟩
      refine ⟨x, (mem_symmetricTruncation_of_finite hLocal).mpr ⟨hx, ?_⟩, rfl⟩
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hxB
  have hS (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : f z ≠ 0 := by
    intro hfz
    obtain ⟨x, hx, rfl⟩ := (hZero z).mp hfz
    exact hBoundary x hx (by simpa [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hz)
  have hD (z : ℂ) : MeromorphicOn.divisor f (ball (0 : ℂ) R) z = if z ∈ s then 1 else 0 := by
    by_cases hz : z ∈ ball (0 : ℂ) R
    · have hOn : MeromorphicOn f (ball (0 : ℂ) R) := fun z _ => (hf.analyticAt z).meromorphicAt
      rw [hOn.divisor_apply hz]
      by_cases hz₀ : f z = 0
      · rw [ite_eq_left ((hMem z).mpr ⟨hz₀, hz⟩)]
        have hSimple' : deriv f z ≠ 0 := by
          obtain ⟨x, hx, rfl⟩ := (hZero z).mp hz₀
          exact hSimple x hx
        rw [(hf.analyticAt z).meromorphicOrderAt_eq,
          (hf.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz₀ hSimple']
        simp
      · rw [ite_eq_right (fun hs => hz₀ ((hMem z).mp hs).1),
          meromorphicOrderAt_eq_zero_of_entire_ne_zero hf hz₀]
        simp
    · rw [ite_eq_right (fun hs => hz ((hMem z).mp hs).2),
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  have hB (z : ℂ) : MeromorphicOn.divisor f (sphere (0 : ℂ) R) z = 0 := by
    by_cases hz : z ∈ sphere (0 : ℂ) R
    · have hOn : MeromorphicOn f (sphere (0 : ℂ) R) := fun z _ => (hf.analyticAt z).meromorphicAt
      rw [hOn.divisor_apply hz, meromorphicOrderAt_eq_zero_of_entire_ne_zero hf (hS z hz)]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
  obtain ⟨g, hg⟩ := hA.meromorphicOn.exists_ecanonicalDecomp hOrd
  refine ⟨g, hg.analyticOnNhd, hg.ne_zero, fun z hz hz₀ => ?_⟩
  have hP : (∏ᶠ i : ℂ, canonicalFactor R i z ^ MeromorphicOn.divisor f (ball (0 : ℂ) R) i) =
      ∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z := by
    simp_rw [hD]
    rw [finprod_eq_prod_of_mulSupport_subset (s := s) _ (fun i hi => by
      by_contra h
      change i ∉ s at h
      exact hi (by simp [h]))]
    rw [show s = (symmetricTruncation points R).map e from rfl, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro x hx
    rw [ite_eq_left (Finset.mem_map.mpr ⟨x, hx, rfl⟩), zpow_one]
    rfl
  rw [hg.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt hz
    (meromorphicOrderAt_eq_zero_of_entire_ne_zero hf hz₀) hR,
    (hf.analyticAt z).meromorphicTrailingCoeffAt_of_ne_zero hz₀, hP]
  simp [hB]

private theorem logDeriv_canonicalFactor_real_zero {R x : ℝ} (hR : 0 < R) (hx : x ≠ 0) :
    logDeriv (canonicalFactor R (x : ℂ)) 0 = ((x⁻¹ - x / R ^ 2 : ℝ) : ℂ) := by
  let a : ℂ → ℂ := fun z => (R : ℂ) ^ 2 - (x : ℂ) * z
  let b : ℂ → ℂ := fun z => (R : ℂ) * (z - (x : ℂ))
  have hA : HasDerivAt a (-(x : ℂ)) 0 := by
    simpa [a] using ((hasDerivAt_id' (0 : ℂ)).const_mul (x : ℂ)).const_sub ((R : ℂ) ^ 2)
  have hB : HasDerivAt b (R : ℂ) 0 := by
    simpa [b] using ((hasDerivAt_id' (0 : ℂ)).sub_const (x : ℂ)).const_mul (R : ℂ)
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have ha₀ : a 0 ≠ 0 := by simpa [a] using pow_ne_zero 2 hR₀
  have hb₀ : b 0 ≠ 0 := by simpa [b] using mul_ne_zero hR₀ (neg_ne_zero.mpr hx₀)
  rw [show canonicalFactor R (x : ℂ) = a / b from by
    funext z
    simp [canonicalFactor_apply, a, b]]
  rw [logDeriv_div 0 ha₀ hb₀ hA.differentiableAt hB.differentiableAt]
  simp only [logDeriv_apply, hA.deriv, hB.deriv, a, b, mul_zero, sub_zero, zero_sub]
  push_cast
  field_simp
  ring

/-- Levin §17.2 equation (8) for simple real zeros and a circle avoiding the
zero set. Mathlib's finite canonical decomposition removes the disk zeros. -/
theorem cartwright_logDeriv_eq_boundaryCoefficient {f : ℂ → ℂ} {points : Set ℝ} {R : ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0) (hR : 0 < R)
    (hLocal : (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) (hBoundary : ∀ x ∈ points, |x| ≠ R) :
    (deriv f 0 / f 0).re = cartwrightBoundaryCoefficient f R -
      (∑ x ∈ symmetricTruncation points R, x⁻¹) + (∑ x ∈ symmetricTruncation points R, x) / R ^ 2 := by
  obtain ⟨g, hgA, hgN, hg⟩ := exists_cartwright_disk_correction hf hf₀ hR hLocal hZeros hSimple hBoundary
  let s := symmetricTruncation points R
  let K : ℝ → ℂ → ℂ := fun x => canonicalFactor R (x : ℂ)
  let Q : ℂ → ℂ := fun z => ∏ x ∈ s, K x z
  have hxP (x : ℝ) (hx : x ∈ s) : x ∈ points := ((mem_symmetricTruncation_of_finite hLocal).mp hx).1
  have hxf (x : ℝ) (hx : x ∈ points) : f (x : ℂ) = 0 := by
    change (x : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨x, hx, rfl⟩
  have hx0 (x : ℝ) (hx : x ∈ s) : x ≠ 0 := by
    rintro rfl
    exact hf₀ (by simpa only [ofReal_zero] using hxf 0 (hxP 0 hx))
  have hxB (x : ℝ) (hx : x ∈ s) : (x : ℂ) ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
      ((mem_symmetricTruncation_of_finite hLocal).mp hx).2
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hK0 (x : ℝ) (hx : x ∈ s) : K x 0 ≠ 0 :=
    canonicalFactor_ne_zero (hxB x hx) h0 (Complex.ofReal_ne_zero.mpr (hx0 x hx)).symm
  have hKd (x : ℝ) (hx : x ∈ s) : DifferentiableAt ℂ (K x) 0 := by
    have hN : (0 : ℂ) ∈ ({(x : ℂ)} : Set ℂ)ᶜ :=
      (Complex.ofReal_ne_zero.mpr (hx0 x hx)).symm
    exact (analyticOnNhd_canonicalFactor R (x : ℂ) 0 hN).differentiableAt
  have hQ₀ : Q 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr hK0
  have hQd : DifferentiableAt ℂ Q 0 := DifferentiableAt.fun_finsetProd hKd
  have hEq : g =ᶠ[𝓝 (0 : ℂ)] Q * f := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hR, (hf.continuous.continuousAt (x := (0 : ℂ))).eventually_ne hf₀]
      with z hz hz₀
    exact hg z (ball_subset_closedBall hz) hz₀
  have hDer : logDeriv g 0 = logDeriv Q 0 + logDeriv f 0 :=
    (logDeriv_congr_nhds hEq).eq_of_nhds.trans (logDeriv_mul 0 hQ₀ hf₀ hQd (hf 0))
  have hQ : logDeriv Q 0 = ((∑ x ∈ s, (x⁻¹ - x / R ^ 2)) : ℝ) := by
    rw [show logDeriv Q 0 = ∑ x ∈ s, logDeriv (K x) 0 from logDeriv_fun_prod hK0 hKd,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x hx => logDeriv_canonicalFactor_real_zero hR (hx0 x hx)
  have hC : cartwrightBoundaryCoefficient g R = cartwrightBoundaryCoefficient f R := by
    unfold cartwrightBoundaryCoefficient
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hR] at hz
    have hz₀ : f z ≠ 0 := by
      intro h
      have hm : z ∈ f ⁻¹' {0} := h
      rw [hZeros] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      exact hBoundary x hx (by simpa [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hz)
    have hQN : ‖Q z‖ = 1 := by
      dsimp only [Q]
      rw [norm_prod]
      exact Finset.prod_eq_one fun x hx => norm_canonicalFactor_eval_circle_eq_one (hxB x hx) hz
    change (2 / z) * (Real.log ‖g z‖ : ℂ) = (2 / z) * (Real.log ‖f z‖ : ℂ)
    rw [hg z (sphere_subset_closedBall hz) hz₀, norm_mul, show
      ‖∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z‖ = 1 from hQN, one_mul]
  have he := congrArg Complex.re hDer
  rw [Complex.add_re, hQ, Complex.ofReal_re, logDeriv_apply, ← cartwrightBoundaryCoefficient_eq_logDeriv_of_zero_free
    hR hgA hgN, hC, Finset.sum_sub_distrib, ← Finset.sum_div] at he
  change (logDeriv f 0).re = cartwrightBoundaryCoefficient f R - (∑ x ∈ s, x⁻¹) +
    (∑ x ∈ s, x) / R ^ 2
  linarith

end SineBetaMom

end
