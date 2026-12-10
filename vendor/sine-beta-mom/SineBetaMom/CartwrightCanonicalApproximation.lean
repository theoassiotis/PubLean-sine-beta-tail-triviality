module

public import SineBetaMom.CartwrightIndicator
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem circleIntegrable_entireLog {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ) :
    CircleIntegrable (fun z => Real.log ‖f z‖) 0 R :=
  MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)

/-- Jensen's formula and exponential type bound the entire boundary log in
L¹, including its negative part. -/
theorem circleAverage_abs_log_norm_le_exponential_type {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h₀ : f 0 = 1) {Δ R : ℝ} (hΔ : 1 < Δ) (hR : 1 ≤ R)
    (hGrow : ∀ z, ‖f z‖ ≤ Δ ^ (1 + ‖z‖)) :
    Real.circleAverage (fun z => |Real.log ‖f z‖|) 0 R ≤ 2 * (1 + R) * Real.log Δ := by
  let B := (1 + R) * Real.log Δ
  let v := fun z => Real.log ‖f z‖
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hΔ₀ : 0 < Δ := zero_lt_one.trans hΔ
  have hB : 0 ≤ B := mul_nonneg (by linarith) (Real.log_nonneg hΔ.le)
  have hA : AnalyticOnNhd ℂ f (univ : Set ℂ) := fun z _ => hf.analyticAt z
  have hP : 0 ≤ Function.locallyFinsuppWithin.logCounting (MeromorphicOn.divisor f univ) R :=
    Function.locallyFinsuppWithin.logCounting_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA) hR
  rw [Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const
    (fun z => (hf.analyticAt z).meromorphicAt) hR₀.ne',
    (hf.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero (by rw [h₀]; exact one_ne_zero),
    h₀, norm_one, Real.log_one, sub_zero] at hP
  have hv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |R|) : v z ≤ B := by
    have hzN : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right, abs_of_pos hR₀] using hz
    by_cases h : f z = 0
    · simpa [v, h] using hB
    · have hBound := Real.log_le_log (norm_pos_iff.mpr h) (hGrow z)
      simpa [v, B, hzN, Real.log_rpow hΔ₀] using hBound
  have hI := circleIntegrable_entireLog hf R
  have hJ : CircleIntegrable (fun z => 2 * B - v z) 0 R := intervalIntegrable_const.sub hI
  calc
    _ ≤ Real.circleAverage (fun z => 2 * B - v z) 0 R :=
      Real.circleAverage_mono hI.abs hJ fun z hz => abs_le.mpr ⟨by linarith, by linarith [hv z hz]⟩
    _ = 2 * B - Real.circleAverage v 0 R := by
      rw [Real.circleAverage_fun_sub (by exact intervalIntegrable_const) hI, Real.circleAverage_const]
    _ ≤ 2 * (1 + R) * Real.log Δ := by calc
      _ ≤ 2 * B := sub_le_self _ hP
      _ = _ := by dsimp [B]; ring

private theorem herglotz_re_remainder_le {R t : ℝ} {z : ℂ}
    (hR : 0 < R) (ht : |t| ≤ R / 2) (hz : ‖z‖ = R) :
    |(herglotzRieszKernel 0 (t : ℂ) z).re - 1 - t * (2 / z).re| ≤ 4 * t ^ 2 / R ^ 2 := by
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hR.ne')
  have hT : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hZt : R / 2 ≤ ‖z - (t : ℂ)‖ := by
    have h := norm_sub_norm_le z (t : ℂ)
    rw [hz, hT] at h
    linarith
  have hzt₀ : z - (t : ℂ) ≠ 0 := norm_ne_zero_iff.mp ((half_pos hR).trans_le hZt).ne'
  have hK : herglotzRieszKernel 0 (t : ℂ) z - 1 - (t : ℂ) * (2 / z) =
      2 * (t : ℂ) ^ 2 / (z * (z - (t : ℂ))) := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero]
    field_simp
    ring
  have hIm := congrArg Complex.re hK
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hIm
  rw [hIm]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, hT, sq_abs, hz]
  have hPos : 0 < R * (R / 2) := mul_pos hR (half_pos hR)
  refine (div_le_div_of_nonneg_left (by positivity) hPos (mul_le_mul_of_nonneg_left hZt hR.le)).trans_eq ?_
  field_simp
  ring

private theorem log_norm_correction_eq_boundary {f g : ℂ → ℂ} {points : Set ℝ} {R : ℝ}
    (hR : 0 < R) (hLocal : (points ∩ Icc (-R) R).Finite)
    (hA : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) R))
    (hN : ∀ z ∈ closedBall (0 : ℂ) R, g z ≠ 0)
    (hE : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0 →
      g z = (∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z) * f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    Real.log ‖g w‖ = Real.circleAverage (fun z => (herglotzRieszKernel 0 w z).re * Real.log ‖f z‖) 0 R := by
  have hH : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall (0 : ℂ) R) :=
    fun z hz => (hA z hz).harmonicAt_log_norm (hN z hz)
  rw [← hH.circleAverage_re_herglotzRieszKernel_smul hw]
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [abs_of_pos hR] at hz
  have hQ : ‖∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro x hx
    have hxB : (x : ℂ) ∈ ball (0 : ℂ) R := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
        ((mem_symmetricTruncation_of_finite hLocal).mp hx).2
    exact norm_canonicalFactor_eval_circle_eq_one hxB hz
  change (herglotzRieszKernel 0 w z).re * Real.log ‖g z‖ = _
  rw [hE z (sphere_subset_closedBall hz) (hB z hz), norm_mul, hQ, one_mul]

private theorem log_norm_correction_remainder_le {f g : ℂ → ℂ} {points : Set ℝ} {R t : ℝ}
    (hf : Differentiable ℂ f) (hR : 0 < R) (ht : |t| ≤ R / 2) (hLocal : (points ∩ Icc (-R) R).Finite)
    (hA : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) R))
    (hN : ∀ z ∈ closedBall (0 : ℂ) R, g z ≠ 0)
    (hE : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0 →
      g z = (∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z) * f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) :
    |Real.log ‖g (t : ℂ)‖ - Real.log ‖g 0‖ - t * cartwrightBoundaryCoefficient f R| ≤
      (4 * t ^ 2 / R ^ 2) * Real.circleAverage (fun z => |Real.log ‖f z‖|) 0 R := by
  let v := fun z => Real.log ‖f z‖
  let K : ℂ → ℝ := fun z => (herglotzRieszKernel 0 (t : ℂ) z).re
  let a : ℂ → ℝ := fun z => (2 / z).re
  let b := 4 * t ^ 2 / R ^ 2
  have htB : (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact ht.trans_lt (half_lt_self hR)
  have hz₀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |R|) : z ≠ 0 := by
    rintro rfl
    exact hR.ne (by simpa only [mem_sphere, dist_self, abs_of_pos hR] using hz)
  have hI : CircleIntegrable v 0 R := circleIntegrable_entireLog hf R
  have hKn : (t : ℂ) ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    exact (mem_ball.mp htB).ne
  have hK : ContinuousOn K (sphere (0 : ℂ) |R|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hKn)
  have ha : ContinuousOn a (sphere (0 : ℂ) |R|) := by
    refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div continuousOn_const continuousOn_id ?_)
    exact hz₀
  have hV : Real.log ‖g 0‖ = Real.circleAverage v 0 R := by
    rw [log_norm_correction_eq_boundary hR hLocal hA hN hE hB (mem_ball_self hR)]
    apply Real.circleAverage_congr_sphere
    intro z hz
    change (herglotzRieszKernel 0 0 z).re * v z = v z
    rw [herglotzRieszKernel_def, sub_zero, sub_self, add_zero, sub_zero, div_self (hz₀ z hz), one_re, one_mul]
  have hC := log_norm_correction_eq_boundary hR hLocal hA hN hE hB htB
  have hEq : Real.log ‖g (t : ℂ)‖ - Real.log ‖g 0‖ - t * cartwrightBoundaryCoefficient f R =
      Real.circleAverage (fun z => (K z - 1 - t * a z) * v z) 0 R := by
    rw [hV, hC, cartwrightBoundaryCoefficient_eq_real_average hf hR]
    change Real.circleAverage (fun z => K z * v z) 0 R - Real.circleAverage v 0 R -
      t * Real.circleAverage (fun z => a z * v z) 0 R = _
    have hKv : CircleIntegrable (fun z => K z * v z) 0 R := hI.continuousOn_smul hK
    have hAv : CircleIntegrable (fun z => a z * v z) 0 R := hI.continuousOn_smul ha
    have hAv' : CircleIntegrable (fun z => t • (a z * v z)) 0 R := hAv.const_mul t
    have hKm : CircleIntegrable (fun z => K z * v z - v z) 0 R := hKv.sub hI
    rw [← Real.circleAverage_fun_sub hKv hI, ← smul_eq_mul, ← Real.circleAverage_fun_smul,
      ← Real.circleAverage_fun_sub hKm hAv']
    congr 1
    funext z
    simp only [smul_eq_mul]
    ring
  rw [hEq]
  have hBnd : ContinuousOn (fun z => K z - 1 - t * a z) (sphere (0 : ℂ) |R|) :=
    (hK.sub continuousOn_const).sub (ha.const_mul _)
  have hM : CircleIntegrable (fun z => (K z - 1 - t * a z) * v z) 0 R := hI.continuousOn_smul hBnd
  calc
    _ ≤ Real.circleAverage (fun z => |(K z - 1 - t * a z) * v z|) 0 R :=
      Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ Real.circleAverage (fun z => b * |v z|) 0 R := by
      have hV' : CircleIntegrable (fun z => b * |v z|) 0 R := hI.abs.const_mul b
      apply Real.circleAverage_mono hM.abs hV'
      intro z hz
      change |(K z - 1 - t * a z) * v z| ≤ b * |v z|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (herglotz_re_remainder_le hR ht
        (by simpa [mem_sphere, dist_zero_right, abs_of_pos hR] using hz)) (abs_nonneg _)
    _ = _ := by
      change Real.circleAverage (fun z => b • |v z|) 0 R = b • Real.circleAverage (fun z => |v z|) 0 R
      exact Real.circleAverage_fun_smul

private theorem abs_reflection_argument_le {R t x : ℝ} (hR : 0 < R) (ht : |t| ≤ R / 2)
    (hx : |x| ≤ R) : |x * t / R ^ 2| ≤ 1 / 2 := by
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hR), div_le_iff₀ (sq_pos_of_pos hR)]
  have h := mul_le_mul hx ht (abs_nonneg _) hR.le
  nlinarith

private theorem reflectedLogTaylor_le {R t x : ℝ} (hR : 0 < R) (ht : |t| ≤ R / 2)
    (hx : |x| ≤ R) : |Real.log (1 - x * t / R ^ 2) + x * t / R ^ 2| ≤ 2 * t ^ 2 / R ^ 2 := by
  let a := x * t / R ^ 2
  have ha : |a| ≤ 1 / 2 := abs_reflection_argument_le hR ht hx
  have hn : |a| < 1 := ha.trans_lt (by norm_num)
  have hExp := Real.abs_log_sub_add_sum_range_le hn 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, Nat.reduceAdd] at hExp
  rw [add_comm] at hExp
  change |Real.log (1 - a) + a| ≤ _
  refine hExp.trans ?_
  have hδ : 1 / 2 ≤ 1 - |a| := by linarith
  have hw : |a| ≤ |t| / R := by
    dsimp [a]
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (sq_nonneg R)).trans_eq (by field_simp)
  calc
    _ ≤ |a| ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hδ
    _ ≤ (|t| / R) ^ 2 / (1 / 2) := by gcongr
    _ = _ := by rw [div_pow, sq_abs]; ring

private theorem log_norm_finite_product {ι : Type*} (s : Finset ι) (F : ι → ℂ)
    (hF : ∀ x ∈ s, F x ≠ 0) : Real.log ‖∏ x ∈ s, F x‖ = ∑ x ∈ s, Real.log ‖F x‖ := by
  rw [norm_prod, Real.log_prod fun x hx => norm_ne_zero_iff.mpr (hF x hx)]

private theorem real_originFactor_ne_zero {t x : ℝ} (hx : x ≠ 0) (ht : t ≠ x) :
    1 - t / x ≠ 0 := sub_ne_zero.mpr (fun h => ht (by simpa using (div_eq_iff hx).mp h.symm))

private theorem canonicalFactor_log_ratio {R t x : ℝ} (hR : 0 < R) (ht : |t| ≤ R / 2)
    (hx : |x| < R) (hx₀ : x ≠ 0) (htx : t ≠ x) :
    Real.log ‖canonicalFactor R (x : ℂ) (t : ℂ)‖ - Real.log ‖canonicalFactor R (x : ℂ) 0‖ =
      Real.log (1 - x * t / R ^ 2) - Real.log |1 - t / x| := by
  have hPos : 0 < 1 - x * t / R ^ 2 := by
    have h := (le_abs_self _).trans (abs_reflection_argument_le hR ht hx.le)
    linarith
  have hF := real_originFactor_ne_zero hx₀ htx
  have hz₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀
  have hR₀ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hSub : (t : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => htx (Complex.ofReal_injective h))
  have hSub' : (x : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => htx (Complex.ofReal_injective h.symm))
  have hFac : 1 - (t : ℂ) / (x : ℂ) ≠ 0 := by exact_mod_cast hF
  have hE : canonicalFactor R (x : ℂ) (t : ℂ) = canonicalFactor R (x : ℂ) 0 *
      (((1 - x * t / R ^ 2) / (1 - t / x) : ℝ) : ℂ) := by
    simp only [canonicalFactor_apply, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, mul_zero, sub_zero, zero_sub]
    field_simp [hR₀, hz₀, hSub, hSub', hFac]
    ring
  have hxB : (x : ℂ) ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
  have hZ := canonicalFactor_ne_zero hxB (mem_closedBall_self hR.le) hz₀.symm
  rw [hE, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hZ)
    (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (div_ne_zero hPos.ne' hF))),
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hPos,
    Real.log_div hPos.ne' (abs_ne_zero.mpr hF)]
  ring

private theorem log_norm_genusOne_truncation {points : Set ℝ} {t R : ℝ}
    (hX : ∀ x ∈ symmetricTruncation points R, x ≠ 0 ∧ t ≠ x) :
    Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖ =
      (∑ x ∈ symmetricTruncation points R, Real.log |1 - t / x|) +
      t * (∑ x ∈ symmetricTruncation points R, x⁻¹) := by
  let s := symmetricTruncation points R
  let F : ℝ → ℂ := fun x => (1 - (t : ℂ) / (x : ℂ)) * Complex.exp ((t : ℂ) / (x : ℂ))
  have hN (x : ℝ) (hx : x ∈ s) : (1 : ℂ) - (t : ℂ) / (x : ℂ) ≠ 0 := by
    exact_mod_cast real_originFactor_ne_zero (hX x hx).1 (hX x hx).2
  have hF (x : ℝ) (hx : x ∈ s) : F x ≠ 0 := mul_ne_zero (hN x hx) (Complex.exp_ne_zero _)
  rw [normalizedGenusOneProduct, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    log_norm_finite_product s F hF, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show F x = (1 - (t : ℂ) / (x : ℂ)) * Complex.exp ((t : ℂ) / (x : ℂ)) from rfl,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hN x hx)) (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),
    Complex.norm_exp, Real.log_exp, Complex.div_ofReal_re, Complex.ofReal_re,
    show (1 : ℂ) - (t : ℂ) / (x : ℂ) = ((1 - t / x : ℝ) : ℂ) from by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]

/-- Second-order finite-disk approximation to the logarithm of the genus-one
product at a nonzero real test value. Both the harmonic boundary term and
the reflected factors have errors of order `R⁻²` times a linear quantity. -/
theorem log_norm_sub_log_genusOne_truncation_le {f : ℂ → ℂ} {points : Set ℝ} {R t : ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 = 1) (hR : R ∈ regularZeroRadii points)
    (hLocal : (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) (ht : |t| ≤ R / 2) (hft : f (t : ℂ) ≠ 0) :
    |Real.log ‖f (t : ℂ)‖ - Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖ -
      t * (deriv f 0).re| ≤
      (4 * t ^ 2 / R ^ 2) * Real.circleAverage (fun z => |Real.log ‖f z‖|) 0 R +
      (2 * t ^ 2 / R ^ 2) * (symmetricTruncation points R).card := by
  have h₀ : f 0 ≠ 0 := hf₀ ▸ one_ne_zero
  obtain ⟨g, hgA, hgN, hg⟩ := exists_cartwright_disk_correction hf h₀ hR.1 hLocal hZeros hSimple hR.2
  let s := symmetricTruncation points R
  let K := fun (x : ℝ) (z : ℂ) => canonicalFactor R (x : ℂ) z
  have hxF (x : ℝ) (hx : x ∈ s) : f (x : ℂ) = 0 := by
    change (x : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨x, ((mem_symmetricTruncation_of_finite hLocal).mp hx).1, rfl⟩
  have hX (x : ℝ) (hx : x ∈ s) : x ≠ 0 ∧ t ≠ x := by
    refine ⟨?_, fun h => hft (h ▸ hxF x hx)⟩
    rintro rfl
    exact h₀ (by simpa only [Complex.ofReal_zero] using hxF 0 hx)
  have hB (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : f z ≠ 0 := by
    intro h
    have hzF : z ∈ f ⁻¹' {0} := h
    rw [hZeros] at hzF
    obtain ⟨x, hx, rfl⟩ := hzF
    exact hR.2 x hx (by simpa [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hz)
  have hRem := log_norm_correction_remainder_le hf hR.1 ht hLocal hgA hgN hg hB
  have hLg (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) (hzf : f z ≠ 0) :
      Real.log ‖g z‖ = (∑ x ∈ s, Real.log ‖K x z‖) + Real.log ‖f z‖ := by
    have hN (x : ℝ) (hx : x ∈ s) : K x z ≠ 0 := by
      have hxB : (x : ℂ) ∈ ball (0 : ℂ) R := by
        simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
          ((mem_symmetricTruncation_of_finite hLocal).mp hx).2
      have hne : z ≠ (x : ℂ) := by
        rintro rfl
        exact hzf (hxF x hx)
      exact canonicalFactor_ne_zero hxB hz hne
    rw [hg z hz hzf, norm_mul, Real.log_mul
      (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr hN)) (norm_ne_zero_iff.mpr hzf)]
    rw [log_norm_finite_product s (K · z) hN]
  have htR : (t : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact ht.trans (half_le_self hR.1.le)
  have hG : Real.log ‖g (t : ℂ)‖ - Real.log ‖g 0‖ = Real.log ‖f (t : ℂ)‖ +
      (∑ x ∈ s, Real.log (1 - x * t / R ^ 2)) - (∑ x ∈ s, Real.log |1 - t / x|) := by
    rw [hLg (t : ℂ) htR hft, hLg _ (mem_closedBall_self hR.1.le) h₀, hf₀, norm_one, Real.log_one, add_zero]
    have hE : (∑ x ∈ s, (Real.log ‖K x (t : ℂ)‖ - Real.log ‖K x 0‖)) =
        ∑ x ∈ s, (Real.log (1 - x * t / R ^ 2) - Real.log |1 - t / x|) :=
      Finset.sum_congr rfl fun x hx => canonicalFactor_log_ratio hR.1 ht
        ((mem_symmetricTruncation_of_finite hLocal).mp hx).2 (hX x hx).1 (hX x hx).2
    simp_rw [Finset.sum_sub_distrib] at hE
    linarith
  have hP := log_norm_genusOne_truncation hX
  have hD := cartwright_logDeriv_eq_boundaryCoefficient hf h₀ hR.1 hLocal hZeros hSimple hR.2
  rw [hf₀, div_one] at hD
  let E := ∑ x ∈ s, (Real.log (1 - x * t / R ^ 2) + x * t / R ^ 2)
  have hET : E = (∑ x ∈ s, Real.log (1 - x * t / R ^ 2)) +
      t * ((∑ x ∈ s, x) / R ^ 2) := by
    dsimp [E]
    rw [Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm t x]
  have hE : |E| ≤ (2 * t ^ 2 / R ^ 2) * s.card := by
    calc
      _ ≤ ∑ x ∈ s, |Real.log (1 - x * t / R ^ 2) + x * t / R ^ 2| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ ∈ s, (2 * t ^ 2 / R ^ 2) := Finset.sum_le_sum fun x hx =>
        reflectedLogTaylor_le hR.1 ht ((mem_symmetricTruncation_of_finite hLocal).mp hx).2.le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hTotal : Real.log ‖f (t : ℂ)‖ - Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖ -
      t * (deriv f 0).re = (Real.log ‖g (t : ℂ)‖ - Real.log ‖g 0‖ - t * cartwrightBoundaryCoefficient f R) - E := by
    rw [hP, hD, hG, hET]
    ring
  rw [hTotal]
  exact (abs_sub _ _).trans (add_le_add hRem hE)

end SineBetaMom

end
