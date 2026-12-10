module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Real angles parameterizing the boundary of the unit disk. -/
abbrev CartwrightBoundaryCircle := AddCircle (2 * Real.pi)

/-- The point on the circle of radius `r` parameterized by a boundary angle. -/
noncomputable def cartwrightCircularPoint (r : ℝ) (t : CartwrightBoundaryCircle) : ℂ :=
  (r : ℂ) * (AddCircle.toCircle t : ℂ)

theorem norm_cartwrightCircularPoint (r : ℝ) (t : CartwrightBoundaryCircle) :
    ‖cartwrightCircularPoint r t‖ = |r| := by
  simp [cartwrightCircularPoint, Complex.norm_real, Real.norm_eq_abs]

private theorem cartwrightCircularPoint_coe (r t : ℝ) :
    cartwrightCircularPoint r (t : CartwrightBoundaryCircle) = circleMap (0 : ℂ) r t := by
  rw [cartwrightCircularPoint, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul]
  simp [circleMap, Circle.coe_exp, mul_comm]

theorem continuous_cartwrightCircularPoint_fixed (r : ℝ) : Continuous (cartwrightCircularPoint r) :=
  continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)

private theorem integral_circleHaar_eq_average (v : ℂ → ℝ) (r : ℝ) :
    (∫ t : CartwrightBoundaryCircle, v (cartwrightCircularPoint r t) ∂AddCircle.haarAddCircle) =
      Real.circleAverage v 0 r := by
  rw [AddCircle.integral_haarAddCircle, Real.circleAverage_def, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  simp only [zero_add, cartwrightCircularPoint_coe]

private theorem continuous_radialValues {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun t : CartwrightBoundaryCircle => u (cartwrightCircularPoint r t)) := by
  refine hu.continuousOn.comp_continuous (continuous_cartwrightCircularPoint_fixed r) ?_
  intro t
  rw [mem_ball, dist_zero_right, norm_cartwrightCircularPoint, abs_of_pos hr.1]
  exact hr.2

private theorem nonneg_radialValues {u : ℂ → ℝ} (hu : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : CartwrightBoundaryCircle) :
    0 ≤ u (cartwrightCircularPoint r t) := by
  apply hu
  rw [mem_ball, dist_zero_right, norm_cartwrightCircularPoint, abs_of_pos hr.1]
  exact hr.2

private noncomputable def radialHarmonicWeight (u : ℂ → ℝ) (r : ℝ) (t : CartwrightBoundaryCircle) : ℝ≥0 :=
  Real.toNNReal (u (cartwrightCircularPoint r t) / u 0)

private noncomputable def radialHarmonicProbability (u : ℂ → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hN : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z) (h₀ : 0 < u 0)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ProbabilityMeasure CartwrightBoundaryCircle := by
  let v : CartwrightBoundaryCircle → ℝ := fun t => u (cartwrightCircularPoint r t) / u 0
  let μ : Measure CartwrightBoundaryCircle := AddCircle.haarAddCircle.withDensity
    (fun t => (radialHarmonicWeight u r t : ℝ≥0∞))
  have hV : Continuous v := (continuous_radialValues hu hr).div_const _
  have hV₀ (t : CartwrightBoundaryCircle) : 0 ≤ v t := div_nonneg (nonneg_radialValues hN hr t) h₀.le
  have hInt : Integrable v AddCircle.haarAddCircle := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDisk : InnerProductSpace.HarmonicOnNhd u (closedBall (0 : ℂ) |r|) :=
    hu.mono (closedBall_subset_ball (by simpa [abs_of_pos hr.1] using hr.2))
  refine ⟨μ, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ t, ENNReal.ofReal (v t) ∂AddCircle.haarAddCircle) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hV₀)]
  change ENNReal.ofReal (∫ t : CartwrightBoundaryCircle,
    (fun z : ℂ => u z / u 0) (cartwrightCircularPoint r t) ∂AddCircle.haarAddCircle) = 1
  rw [integral_circleHaar_eq_average (fun z : ℂ => u z / u 0) r]
  have he : (fun z : ℂ => u z / u 0) = fun z => (u 0)⁻¹ • u z := by
    funext z
    rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  change ENNReal.ofReal (Real.circleAverage (fun z => u z / u 0) 0 r) = 1
  rw [he, Real.circleAverage_fun_smul, hDisk.circleAverage_eq, smul_eq_mul,
    inv_mul_cancel₀ h₀.ne', ENNReal.ofReal_one]

private theorem harmonic_eq_integral_radialProbability {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hN : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z) (h₀ : 0 < u 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    u w = u 0 * ∫ t : CartwrightBoundaryCircle, poissonKernel 0 w (cartwrightCircularPoint r t)
      ∂(radialHarmonicProbability u hu hN h₀ r hr : Measure CartwrightBoundaryCircle) := by
  let K : CartwrightBoundaryCircle → ℝ := fun t => poissonKernel 0 w (cartwrightCircularPoint r t)
  let v : CartwrightBoundaryCircle → ℝ := fun t => u (cartwrightCircularPoint r t)
  let g := radialHarmonicWeight u r
  have hV : Continuous v := continuous_radialValues hu hr
  have hW : Measurable g := (hV.div_const _).measurable.real_toNNReal
  have hD : InnerProductSpace.HarmonicOnNhd u (closedBall (0 : ℂ) r) :=
    hu.mono (closedBall_subset_ball hr.2)
  have hμ : (radialHarmonicProbability u hu hN h₀ r hr : Measure CartwrightBoundaryCircle) =
      AddCircle.haarAddCircle.withDensity (fun t => (g t : ℝ≥0∞)) := by
    unfold radialHarmonicProbability
    rfl
  rw [hμ]
  change u w = u 0 * ∫ t, K t ∂AddCircle.haarAddCircle.withDensity (fun t => (g t : ℝ≥0∞))
  rw [integral_withDensity_eq_integral_smul hW]
  have he : (fun t => g t • K t) = fun t => (u 0)⁻¹ * (K t * v t) := by
    funext t
    have hv₀ : 0 ≤ v t / u 0 := div_nonneg (nonneg_radialValues hN hr t) h₀.le
    change Real.toNNReal (v t / u 0) • K t = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ hv₀, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he, integral_const_mul]
  change u w = u 0 * ((u 0)⁻¹ *
    ∫ t : CartwrightBoundaryCircle, (fun z => poissonKernel 0 w z * u z) (cartwrightCircularPoint r t)
      ∂AddCircle.haarAddCircle)
  rw [integral_circleHaar_eq_average (fun z : ℂ => poissonKernel 0 w z * u z) r]
  change u w = u 0 * ((u 0)⁻¹ * Real.circleAverage (poissonKernel 0 w • u) 0 r)
  rw [hD.circleAverage_poissonKernel_smul hw, ← mul_assoc, mul_inv_cancel₀ h₀.ne', one_mul]

private theorem continuousOn_radialPoissonKernel {w : ℂ} {r₀ : ℝ} (hr₀ : ‖w‖ < r₀) :
    ContinuousOn (fun p : ℝ × CartwrightBoundaryCircle => poissonKernel 0 w (cartwrightCircularPoint p.1 p.2))
      (Icc r₀ 1 ×ˢ (univ : Set CartwrightBoundaryCircle)) := by
  let H : ℝ × CartwrightBoundaryCircle → ℂ := fun p => cartwrightCircularPoint p.1 p.2
  have hH : Continuous H := by
    have h₁ : Continuous (fun p : ℝ × CartwrightBoundaryCircle => (p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have h₂ : Continuous (fun p : ℝ × CartwrightBoundaryCircle => (AddCircle.toCircle p.2 : ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    exact h₁.mul h₂
  have hne (p : ℝ × CartwrightBoundaryCircle) (hp : p ∈ Icc r₀ 1 ×ˢ (univ : Set CartwrightBoundaryCircle)) :
      H p - w ≠ 0 := by
    intro he
    have he' : ‖H p‖ = ‖w‖ := congrArg norm (sub_eq_zero.mp he)
    have hp₁ : 0 < p.1 := ((norm_nonneg w).trans_lt hr₀).trans_le hp.1.1
    change ‖cartwrightCircularPoint p.1 p.2‖ = ‖w‖ at he'
    rw [norm_cartwrightCircularPoint, abs_of_pos hp₁] at he'
    linarith [hp.1.1]
  simp only [poissonKernel_def, sub_zero]
  change ContinuousOn (fun p => (‖H p‖ ^ 2 - ‖w‖ ^ 2) / ‖H p - w‖ ^ 2) _
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne p hp))

private theorem continuous_unitPoissonKernel {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous (fun t : CartwrightBoundaryCircle => poissonKernel 0 w (cartwrightCircularPoint 1 t)) := by
  let H : CartwrightBoundaryCircle → ℂ := cartwrightCircularPoint 1
  have hH : Continuous H := continuous_cartwrightCircularPoint_fixed _
  simp only [poissonKernel_def, sub_zero]
  change Continuous (fun t => (‖H t‖ ^ 2 - ‖w‖ ^ 2) / ‖H t - w‖ ^ 2)
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  apply pow_ne_zero _
  apply norm_ne_zero_iff.mpr
  intro he
  have he' : ‖H t‖ = ‖w‖ := congrArg norm (sub_eq_zero.mp he)
  change ‖cartwrightCircularPoint 1 t‖ = ‖w‖ at he'
  rw [norm_cartwrightCircularPoint, abs_one] at he'
  exact hw.ne he'.symm

private noncomputable def radialApproximation (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

private theorem radialApproximation_mem (n : ℕ) : radialApproximation n ∈ Ioo (0 : ℝ) 1 := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h : 1 < (n : ℝ) + 2 := by linarith
  exact ⟨sub_pos.mpr ((inv_lt_one₀ (zero_lt_one.trans h)).mpr h),
    sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans h))⟩

private theorem tendsto_radialApproximation : Tendsto radialApproximation atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold radialApproximation
  simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h)

private theorem tendstoUniformly_radialPoissonKernel {w : ℂ} (hw : ‖w‖ < 1) :
    TendstoUniformly (fun n : ℕ => fun t : CartwrightBoundaryCircle =>
      poissonKernel 0 w (cartwrightCircularPoint (radialApproximation n) t))
      (fun t => poissonKernel 0 w (cartwrightCircularPoint 1 t)) atTop := by
  let r₀ := (‖w‖ + 1) / 2
  have h₁ : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have h₂ : r₀ < 1 := by dsimp [r₀]; linarith
  have hU := (isCompact_Icc (a := r₀) (b := (1 : ℝ))).prod
    (isCompact_univ : IsCompact (univ : Set CartwrightBoundaryCircle)) |>.uniformContinuousOn_of_continuous
    (continuousOn_radialPoissonKernel h₁)
  rw [Metric.uniformContinuousOn_iff] at hU
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := hU ε hε
  filter_upwards [tendsto_radialApproximation.eventually (Ioi_mem_nhds h₂),
    Metric.tendsto_nhds.mp tendsto_radialApproximation δ hδ] with n hn hd t
  have ha : (radialApproximation n,t) ∈ Icc r₀ 1 ×ˢ (univ : Set CartwrightBoundaryCircle) :=
    ⟨⟨(show r₀ < radialApproximation n from hn).le, (radialApproximation_mem n).2.le⟩, mem_univ t⟩
  have hb : (1,t) ∈ Icc r₀ 1 ×ˢ (univ : Set CartwrightBoundaryCircle) := ⟨⟨h₂.le, le_rfl⟩, mem_univ t⟩
  refine hU _ hb _ ha ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
  exact hd

private theorem tendsto_radial_integral_sub_unit {w : ℂ} (hw : ‖w‖ < 1)
    (μ : ℕ → ProbabilityMeasure CartwrightBoundaryCircle) :
    Tendsto (fun n => (∫ t : CartwrightBoundaryCircle, poissonKernel 0 w
      (cartwrightCircularPoint (radialApproximation n) t) ∂(μ n : Measure CartwrightBoundaryCircle)) -
      ∫ t : CartwrightBoundaryCircle, poissonKernel 0 w (cartwrightCircularPoint 1 t)
        ∂(μ n : Measure CartwrightBoundaryCircle)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r₀ := (‖w‖ + 1) / 2
  have h₁ : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have h₂ : r₀ < 1 := by dsimp [r₀]; linarith
  have hU := Metric.tendstoUniformly_iff.mp (tendstoUniformly_radialPoissonKernel hw) (ε / 2) (half_pos hε)
  filter_upwards [hU, tendsto_radialApproximation.eventually (Ioi_mem_nhds h₂)] with n hn hr
  let A : CartwrightBoundaryCircle → ℝ := fun t => poissonKernel 0 w (cartwrightCircularPoint (radialApproximation n) t)
  let B : CartwrightBoundaryCircle → ℝ := fun t => poissonKernel 0 w (cartwrightCircularPoint 1 t)
  have hA : Continuous A := by
    refine (continuousOn_radialPoissonKernel h₁).comp_continuous (continuous_const.prodMk continuous_id) ?_
    intro t
    exact ⟨⟨(show r₀ < radialApproximation n from hr).le, (radialApproximation_mem n).2.le⟩, mem_univ t⟩
  have hB : Continuous B := continuous_unitPoissonKernel hw
  have hIA : Integrable A (μ n : Measure CartwrightBoundaryCircle) :=
    hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIB : Integrable B (μ n : Measure CartwrightBoundaryCircle) :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound : ∀ᵐ t ∂(μ n : Measure CartwrightBoundaryCircle), ‖A t - B t‖ ≤ ε / 2 :=
    Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hn t).le
  have h := norm_integral_le_of_norm_le_const hBound
  change dist ((∫ t, A t ∂(μ n : Measure CartwrightBoundaryCircle)) -
      ∫ t, B t ∂(μ n : Measure CartwrightBoundaryCircle)) 0 < ε
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, ← integral_sub hIA hIB]
  refine h.trans_lt ?_
  simpa [Measure.real] using half_lt_self hε

/-- Herglotz representation on the disk. A nonnegative harmonic function
with positive centre value is the Poisson transform of a probability law
on the boundary, multiplied by its centre value. -/
theorem harmonicUnitDisk_eq_poisson_integral {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hN : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z) (h₀ : 0 < u 0) :
    ∃ ν : ProbabilityMeasure CartwrightBoundaryCircle, ∀ w ∈ ball (0 : ℂ) 1,
      u w = u 0 * ∫ t : CartwrightBoundaryCircle, poissonKernel 0 w (cartwrightCircularPoint 1 t)
        ∂(ν : Measure CartwrightBoundaryCircle) := by
  let μ (n : ℕ) := radialHarmonicProbability u hu hN h₀ (radialApproximation n) (radialApproximation_mem n)
  obtain ⟨ν, _, hν⟩ := (isCompact_univ : IsCompact (univ : Set (ProbabilityMeasure CartwrightBoundaryCircle))).exists_mapClusterPt
    (f := atTop) (u := μ) (by rw [Filter.principal_univ]; exact le_top)
  let l := atTop ⊓ Filter.comap μ (𝓝 ν)
  have hC : (𝓝 ν ⊓ Filter.map μ atTop).NeBot := hν.clusterPt
  let _ : l.NeBot := neBot_inf_comap_iff_map.mpr (by rwa [inf_comm])
  have hT : Tendsto μ l (𝓝 ν) := tendsto_iff_comap.mpr inf_le_right
  refine ⟨ν, fun w hw => ?_⟩
  have hw₁ : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  let B : BoundedContinuousFunction CartwrightBoundaryCircle ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, continuous_unitPoissonKernel hw₁⟩
  have hWeak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hT) B
  have hVar : Tendsto (fun n => (∫ t : CartwrightBoundaryCircle, poissonKernel 0 w
      (cartwrightCircularPoint (radialApproximation n) t) ∂(μ n : Measure CartwrightBoundaryCircle)) -
      ∫ t : CartwrightBoundaryCircle, B t ∂(μ n : Measure CartwrightBoundaryCircle)) l (𝓝 0) :=
    (tendsto_radial_integral_sub_unit hw₁ μ).mono_left inf_le_left
  have hLim : Tendsto (fun n => ∫ t : CartwrightBoundaryCircle, poissonKernel 0 w
      (cartwrightCircularPoint (radialApproximation n) t) ∂(μ n : Measure CartwrightBoundaryCircle)) l
      (𝓝 (∫ t : CartwrightBoundaryCircle, B t ∂(ν : Measure CartwrightBoundaryCircle))) := by
    have h := hVar.add hWeak
    rw [zero_add] at h
    exact h.congr fun _ => sub_add_cancel ..
  have hEq : ∀ᶠ n in l, u w = u 0 * ∫ t : CartwrightBoundaryCircle, poissonKernel 0 w
      (cartwrightCircularPoint (radialApproximation n) t) ∂(μ n : Measure CartwrightBoundaryCircle) := by
    filter_upwards [(tendsto_radialApproximation.eventually (Ioi_mem_nhds hw₁)).filter_mono (inf_le_left : l ≤ atTop)]
      with n hn
    exact harmonic_eq_integral_radialProbability hu hN h₀ (radialApproximation_mem n)
      (by simpa only [mem_ball, dist_zero_right] using hn)
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hLim.const_mul _) hEq

end SineBetaMom

end
