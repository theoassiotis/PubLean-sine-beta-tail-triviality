module

public import SineBetaDLR.PeriodicElectricCompatibilityFactor
public import SineBetaDLR.PeriodicElectricCompatibilityHarmonic
public import SineBetaDLR.SmearedDivergence
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # Circle means of the periodic truncated scalar potential -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped BigOperators Topology Interval

namespace SineBetaDLR

noncomputable section

/-- The cutoff circles are disjoint and lie strictly inside the chosen
fundamental cell. This event holds for all sufficiently small positive cutoffs
for every distinct tuple strictly inside the cell. -/
structure PeriodicElectricSmallCutoff {N : ℕ} (u : Fin N → ℝ) (ε : ℝ) : Prop where
  positive : 0 < ε
  left : ∀ i, ε < u i
  right : ∀ i, u i + ε < (N : ℝ)
  separated : ∀ i j, i ≠ j → 2 * ε < |u i - u j|

                                                                   
                                                                          
                                     
def periodicElectricCellTruncatedPotential {N : ℕ} (u : Fin N → ℝ) (ε : ℝ) (X : Plane) : ℝ :=
  periodicElectricPotential u (planeToComplex X) -
    ∑ i, truncationPotential ε (X - onAxis (u i))

private theorem planeToComplex_planePolar_add_onAxis (ε θ x : ℝ) :
    planeToComplex (planePolar ε θ + onAxis x) = circleMap (x : ℂ) ε θ := by
  rw [map_add, planeToComplex_onAxis, planePolar, map_smul, planeUnitCircle]
  unfold planeToComplex
  rw [LinearIsometryEquiv.symm_apply_apply, circleMap, Complex.real_smul,
    Complex.exp_mul_I, add_comm ((x : ℂ)), ← Complex.ofReal_cos, ← Complex.ofReal_sin]

                                                                       
                                                             
theorem smearedChargeTest_eq_complexCircleAverage (ε : ℝ) (φ : Plane → ℝ) (x : ℝ) :
    smearedChargeTest ε φ x =
      Real.circleAverage (fun z => φ (planeToComplex.symm z)) (x : ℂ) ε := by
  unfold smearedChargeTest planeCircleAverage
  rw [Real.circleAverage_def, smul_eq_mul]
  have he (θ : ℝ) : φ (planePolar ε θ + onAxis x) = φ (planeToComplex.symm (circleMap (x : ℂ) ε θ)) := by
    rw [← planeToComplex_planePolar_add_onAxis, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [he]
  have hp : Function.Periodic (fun θ => φ (planeToComplex.symm (circleMap (x : ℂ) ε θ)))
      (2 * Real.pi) := by
    intro θ
    change φ (planeToComplex.symm (circleMap (x : ℂ) ε (θ + 2 * Real.pi))) = _
    rw [periodic_circleMap]
  have h := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  rw [h]

private theorem integral_abs_sin_period : (∫ θ in 0..2 * Real.pi, |Real.sin θ|) = 4 := by
  have h0 : (∫ θ in 0..Real.pi, |Real.sin θ|) = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) (fun θ hθ => ?_), integral_sin]
    · norm_num
    · have hθ' : θ ∈ Icc 0 Real.pi := by rwa [uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 hθ'.2)
  have hper : Function.Periodic (fun θ => |Real.sin θ|) Real.pi := fun θ => by simp [Real.sin_add_pi]
  have h1 := hper.intervalIntegral_add_eq Real.pi 0
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring, zero_add] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi), h0, h1, h0]
  · norm_num
  · exact Real.continuous_sin.abs.intervalIntegrable _ _
  · exact Real.continuous_sin.abs.intervalIntegrable _ _

private theorem circleAverage_electric_background (x ε : ℝ) (hε : 0 < ε) :
    Real.circleAverage (fun z => Real.pi * |z.im|) (x : ℂ) ε = 2 * ε := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have he (θ : ℝ) : Real.pi * |(circleMap (x : ℂ) ε θ).im| =
      (Real.pi * ε) * |Real.sin θ| := by
    simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im,
      abs_mul, abs_of_nonneg hε.le, mul_assoc]
  simp_rw [he, intervalIntegral.integral_const_mul, integral_abs_sin_period]
  field_simp
  norm_num

theorem re_mem_cell_of_mem_particle_disk {N : ℕ} {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) {z : ℂ}
    (hz : z ∈ Metric.closedBall (u i : ℂ) |ε|) : z.re ∈ Ioo 0 (N : ℝ) := by
  have hNorm : ‖z - (u i : ℂ)‖ ≤ ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hε.positive] using hz
  have h := (Complex.abs_re_le_norm (z - (u i : ℂ))).trans hNorm
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  exact ⟨by linarith [hε.left i], by linarith [hε.right i]⟩

theorem periodicParticleSineFactor_ne_zero_in_cell {p x : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioo 0 p) {z : ℂ} (hz : z.re ∈ Ioo 0 p) (hne : z ≠ (x : ℂ)) :
    periodicParticleSineFactor p x z ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp x z).mp h
  have hzre : z.re = x + (k : ℝ) * p := by rw [hk, Complex.ofReal_re]
  rcases lt_trichotomy k 0 with hneg | hzero | hpos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hp' := mul_le_mul_of_nonneg_right hk' hp.le
    linarith [hz.1, hx.2]
  · subst k
    exact hne (by simpa using hk)
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hp' := mul_le_mul_of_nonneg_right hk' hp.le
    linarith [hz.2, hx.1]

theorem norm_sub_particle_of_circle {N : ℕ} {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i j : Fin N) {z : ℂ}
    (hz : z ∈ Metric.sphere (u i : ℂ) |ε|) : ε ≤ ‖z - (u j : ℂ)‖ := by
  have hi : dist z (u i : ℂ) = ε := by simpa only [Metric.mem_sphere, abs_of_pos hε.positive] using hz
  by_cases hji : j = i
  · rw [hji, ← dist_eq_norm, hi]
  · have hsep : 2 * ε < dist (u i : ℂ) (u j : ℂ) := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hε.separated i j (Ne.symm hji)
    have htri := dist_triangle (u i : ℂ) z (u j : ℂ)
    rw [dist_comm (u i : ℂ) z, hi] at htri
    rw [← dist_eq_norm]
    linarith

private theorem periodicRegularKernel_harmonic_on_disk {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) :
    HarmonicOnNhd (fun z : ℂ => periodicRegularKernel (N : ℝ) (z - (u i : ℂ)))
      (Metric.closedBall (u i : ℂ) |ε|) := by
  intro z hz
  have hA : AnalyticAt ℂ (fun w : ℂ => periodicSineRegularFactor (N : ℝ) (w - (u i : ℂ))) z := by
    simpa only [sub_add_cancel] using (analyticAt_periodicSineRegularFactor (N : ℝ)
      (z - (u i : ℂ))).comp_sub (u i : ℂ)
  have hNe : periodicSineRegularFactor (N : ℝ) (z - (u i : ℂ)) ≠ 0 := by
    by_cases hc : z = (u i : ℂ)
    · rw [hc, sub_self, periodicSineRegularFactor_zero]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    · have hi : u i ∈ Ioo 0 (N : ℝ) := ⟨hε.positive.trans (hε.left i), by linarith [hε.right i, hε.positive]⟩
      have hn := periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN) hi
        (re_mem_cell_of_mem_particle_disk hε i hz) hc
      change periodicSineFactor (N : ℝ) (z - (u i : ℂ)) ≠ 0 at hn
      rw [periodicSineFactor_eq_mul_regular, mul_ne_zero_iff] at hn
      exact hn.2
  exact (hA.harmonicAt_log_norm hNe).neg

private theorem periodicOtherParticle_harmonic_on_disk {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) {i j : Fin N} (hij : i ≠ j) :
    HarmonicOnNhd (fun z : ℂ => periodicComplexKernel (N : ℝ) (z - (u j : ℂ)))
      (Metric.closedBall (u i : ℂ) |ε|) := by
  intro z hz
  have hA := analyticAt_periodicParticleSineFactor (N : ℝ) (u j) z
  have hj : u j ∈ Ioo 0 (N : ℝ) := ⟨hε.positive.trans (hε.left j), by linarith [hε.right j, hε.positive]⟩
  have hne : z ≠ (u j : ℂ) := by
    intro h
    rw [h] at hz
    have hz' : |u j - u i| ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε.positive] using hz
    linarith [hε.separated j i hij.symm, hε.positive]
  exact (hA.harmonicAt_log_norm (periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN)
    hj (re_mem_cell_of_mem_particle_disk hε i hz) hne)).neg

private theorem periodicParticle_circleIntegrable {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) (i j : Fin N) :
    CircleIntegrable (fun z : ℂ => periodicComplexKernel (N : ℝ) (z - (u j : ℂ))) (u i : ℂ) ε := by
  apply ContinuousOn.circleIntegrable'
  intro z hz
  have hj : u j ∈ Ioo 0 (N : ℝ) := ⟨hε.positive.trans (hε.left j), by linarith [hε.right j, hε.positive]⟩
  have hne : z ≠ (u j : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp
    (hε.positive.trans_le (norm_sub_particle_of_circle hε i j hz)))
  have hf := analyticAt_periodicParticleSineFactor (N : ℝ) (u j) z
  have hF := (hf.harmonicAt_log_norm (periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN)
    hj (re_mem_cell_of_mem_particle_disk hε i (Metric.sphere_subset_closedBall hz)) hne)).neg
  exact hF.1.continuousAt.continuousWithinAt

private theorem periodicSelfParticle_circleAverage {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) :
    Real.circleAverage (fun z : ℂ => periodicComplexKernel (N : ℝ) (z - (u i : ℂ))) (u i : ℂ) ε =
      -Real.log ε + periodicNormalization (N : ℝ) := by
  have hR := periodicRegularKernel_harmonic_on_disk hN hε i
  have he : Set.EqOn (fun z : ℂ => periodicComplexKernel (N : ℝ) (z - (u i : ℂ)))
      (fun z : ℂ => -Real.log ε + periodicRegularKernel (N : ℝ) (z - (u i : ℂ)))
      (Metric.sphere (u i : ℂ) |ε|) := by
    intro z hz
    have hd : ‖z - (u i : ℂ)‖ = ε := by
      simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hε.positive] using hz
    have hne : z ≠ (u i : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp (hd.symm ▸ hε.positive))
    have hi : u i ∈ Ioo 0 (N : ℝ) := ⟨hε.positive.trans (hε.left i), by linarith [hε.right i, hε.positive]⟩
    have hn := periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN) hi
      (re_mem_cell_of_mem_particle_disk hε i (Metric.sphere_subset_closedBall hz)) hne
    change periodicSineFactor (N : ℝ) (z - (u i : ℂ)) ≠ 0 at hn
    exact (periodicComplexKernel_eq_log_add_regular hn).trans (by rw [hd])
  rw [Real.circleAverage_congr_sphere he,
    Real.circleAverage_fun_add (circleIntegrable_const _ _ _)
      ((hR.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'),
    Real.circleAverage_const, hR.circleAverage_eq, sub_self,
    periodicRegularKernel_zero (Nat.cast_pos.mpr hN)]

/-- The candidate's value on its own cutoff circle sees the regular self
constant, the other distinct pole values at the centre, and `2 ε` from the
axis background. -/
theorem periodicElectricPotential_circleAverage {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) :
    Real.circleAverage (periodicElectricPotential u) (u i : ℂ) ε =
      -Real.log ε + periodicNormalization (N : ℝ) +
        (∑ j : Fin N, if j = i then 0 else periodicLogSineKernel (N : ℝ) (u i - u j)) + 2 * ε := by
  have hB : CircleIntegrable (fun z : ℂ => Real.pi * |z.im|) (u i : ℂ) ε :=
    (show Continuous (fun z : ℂ => Real.pi * |z.im|) from
      continuous_const.mul Complex.continuous_im.abs).continuousOn.circleIntegrable'
  have hP : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      CircleIntegrable (fun z : ℂ => periodicComplexKernel (N : ℝ) (z-(u j : ℂ))) (u i : ℂ) ε :=
    fun j _ => periodicParticle_circleIntegrable hN hε i j
  unfold periodicElectricPotential
  rw [Real.circleAverage_fun_add (CircleIntegrable.fun_sum Finset.univ hP) hB,
    Real.circleAverage_fun_sum hP, circleAverage_electric_background _ _ hε.positive]
  have hEach (j : Fin N) :
      Real.circleAverage (fun z : ℂ => periodicComplexKernel (N : ℝ) (z - (u j : ℂ))) (u i : ℂ) ε =
        (if j = i then -Real.log ε + periodicNormalization (N : ℝ) else 0) +
          (if j = i then 0 else periodicLogSineKernel (N : ℝ) (u i - u j)) := by
    by_cases hji : j = i
    · subst j
      simp [periodicSelfParticle_circleAverage hN hε]
    · rw [(periodicOtherParticle_harmonic_on_disk hN hε (Ne.symm hji)).circleAverage_eq]
      simp [hji, ← Complex.ofReal_sub, periodicComplexKernel_on_axis]
  simp_rw [hEach, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- All cutoff subtractions vanish on every selected cutoff circle. Hence the
smeared charge sees exactly the computed circle mean. -/
theorem periodicElectricCellTruncatedPotential_smeared {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) :
    smearedChargeTest ε (periodicElectricCellTruncatedPotential u ε) (u i) =
      -Real.log ε + periodicNormalization (N : ℝ) +
        (∑ j : Fin N, if j = i then 0 else periodicLogSineKernel (N : ℝ) (u i - u j)) + 2 * ε := by
  rw [smearedChargeTest_eq_complexCircleAverage, ← periodicElectricPotential_circleAverage hN hε i]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hzero (j : Fin N) : truncationPotential ε (planeToComplex.symm z - onAxis (u j)) = 0 := by
    apply truncationPotential_eq_zero_of_le hε.positive
    rw [← planeToComplex.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, planeToComplex_onAxis]
    exact norm_sub_particle_of_circle hε i j hz
  simp [periodicElectricCellTruncatedPotential, hzero]

end

end SineBetaDLR

end
