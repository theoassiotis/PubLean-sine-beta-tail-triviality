module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set
open MeasureTheory.Measure
open scoped ENNReal NNReal Topology ContDiff

namespace SineBetaTailTriviality

/-- The L² inner product gives convergence of pairings with a fixed L² test function. -/
theorem tendsto_integral_mul_of_toLp_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → X → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
    {v g : X → ℝ} (hv : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v))) :
    Tendsto (fun n => ∫ x, g x * u n x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)) := by
  have he (f : X → ℝ) (hf : MemLp f 2 μ) :
      (∫ x, g x * f x ∂μ) = inner ℝ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x hxg hxf
    simp only [Real.inner_apply, hxg, hxf]
  have heU (n : ℕ) := he (u n) (hu n)
  simp_rw [heU]
  rw [he v hv]
  exact (tendsto_const_nhds (x := hg.toLp g)).inner hlim

section OpenChamber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- The exact test-limit implication behind derivative closability on an open chamber. -/
theorem ae_eq_zero_of_directional_test_limits {U : Set E} (hU : IsOpen U)
    {v : E → ℝ} (hv : LocallyIntegrableOn v U volume) {u d : ℕ → E → ℝ} (b : E)
    (hparts : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ n, (∫ x, g x * d n x) = -(∫ x, (fderiv ℝ g x b) * u n x))
    (hleft : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      Tendsto (fun n => ∫ x, g x * d n x) atTop (𝓝 (∫ x, g x * v x)))
    (hright : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      Tendsto (fun n => ∫ x, (fderiv ℝ g x b) * u n x) atTop (𝓝 0)) :
    ∀ᵐ x : E, x ∈ U → v x = 0 := by
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hv
  intro g hg hc hs
  have ht := (hright g hg hc hs).neg
  have he : (fun n => -(∫ x, fderiv ℝ g x b * u n x)) =
      (fun n => ∫ x, g x * d n x) := funext fun n => (hparts g hg hc hs n).symm
  rw [he] at ht
  have hz := tendsto_nhds_unique (hleft g hg hc hs) ht
  simpa only [smul_eq_mul, neg_zero] using hz

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_of_integrableOn_of_support_subset {U : Set E}
    (hU : MeasurableSet U) {f : E → ℝ} (hs : Function.support f ⊆ U)
    (hf : Integrable f (volume.restrict U)) : Integrable f := by
  have h := (integrable_indicator_iff hU).mpr hf
  rwa [Set.indicator_eq_self.mpr hs] at h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integral_restrict_eq_of_support_subset {U : Set E}
    (hU : MeasurableSet U) {f : E → ℝ} (hs : Function.support f ⊆ U) :
    (∫ x, f x ∂volume.restrict U) = ∫ x, f x := by
  rw [← integral_indicator hU, Set.indicator_eq_self.mpr hs]

/-- Directional differentiation is closable in L² on any open finite-dimensional chamber.
The functions are only required to be C¹ on the chamber; no boundary regularity is assumed. -/
theorem directional_derivative_closable_L2 [IsAddHaarMeasure (volume : Measure E)] {U : Set E} (hU : IsOpen U)
    {u : ℕ → E → ℝ} (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (b : E)
    (huLp : ∀ n, MemLp (u n) 2 (volume.restrict U))
    (hdLp : ∀ n, MemLp (fun x => fderiv ℝ (u n) x b) 2 (volume.restrict U))
    {v : E → ℝ} (hvLp : MemLp v 2 (volume.restrict U))
    (hlim : Tendsto (fun n => (huLp n).toLp (u n)) atTop (𝓝 0))
    (hdlim : Tendsto (fun n => (hdLp n).toLp (fun x => fderiv ℝ (u n) x b)) atTop (𝓝 (hvLp.toLp v))) :
    ∀ᵐ x : E, x ∈ U → v x = 0 := by
  have hvloc : LocallyIntegrableOn v U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hvLp.locallyIntegrable (by norm_num))
  apply ae_eq_zero_of_directional_test_limits (u := u)
    (d := fun n x => fderiv ℝ (u n) x b) hU hvloc b
  · intro g hg hc hs n
    have hdiff (x : E) (hx : x ∈ tsupport g) : DifferentiableAt ℝ (u n) x :=
      ((hu n).differentiableOn_one x (hs hx)).differentiableAt (hU.mem_nhds (hs hx))
    have hgLp : MemLp g 2 (volume.restrict U) := hg.continuous.memLp_of_hasCompactSupport hc
    have hgdcont : Continuous (fun x => fderiv ℝ g x b) :=
      (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have hgdLp : MemLp (fun x => fderiv ℝ g x b) 2 (volume.restrict U) :=
      hgdcont.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ b)
    have hsG : Function.support g ⊆ U := (subset_tsupport g).trans hs
    have hsD : Function.support (fun x => fderiv ℝ g x b) ⊆ U :=
      (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ b).trans hs)
    have hiDG : Integrable (fun x => fderiv ℝ (u n) x b * g x) :=
      integrable_of_integrableOn_of_support_subset hU.measurableSet
        (fun x hx => hsG (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((hdLp n).fun_mul hgLp))
    have hiGD : Integrable (fun x => u n x * fderiv ℝ g x b) :=
      integrable_of_integrableOn_of_support_subset hU.measurableSet
        (fun x hx => hsD (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((huLp n).fun_mul hgdLp))
    have hiG : Integrable (fun x => u n x * g x) :=
      integrable_of_integrableOn_of_support_subset hU.measurableSet
        (fun x hx => hsG (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((huLp n).fun_mul hgLp))
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hiDG hiGD hiG hdiff
      (fun x _ => (hg.differentiable (by simp)) x)
    simp only [mul_comm] at hp ⊢
    linarith
  · intro g hg hc hs
    have hgLp : MemLp g 2 (volume.restrict U) := hg.continuous.memLp_of_hasCompactSupport hc
    have ht := tendsto_integral_mul_of_toLp_tendsto hdLp hvLp hgLp hdlim
    have he (f : E → ℝ) : (∫ x, g x * f x ∂volume.restrict U) = ∫ x, g x * f x :=
      integral_restrict_eq_of_support_subset hU.measurableSet
        (fun x hx => hs (subset_tsupport g (by
          simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).1)))
    simpa only [he] using ht
  · intro g hg hc hs
    have hgdcont : Continuous (fun x => fderiv ℝ g x b) :=
      (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have hgdLp : MemLp (fun x => fderiv ℝ g x b) 2 (volume.restrict U) :=
      hgdcont.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ b)
    have hz : MemLp (0 : E → ℝ) 2 (volume.restrict U) := MemLp.zero
    have hlim' : Tendsto (fun n => (huLp n).toLp (u n)) atTop (𝓝 (hz.toLp 0)) := by
      simpa only [MemLp.toLp_zero] using hlim
    have ht := tendsto_integral_mul_of_toLp_tendsto huLp hz hgdLp hlim'
    have he (f : E → ℝ) : (∫ x, fderiv ℝ g x b * f x ∂volume.restrict U) =
        ∫ x, fderiv ℝ g x b * f x :=
      integral_restrict_eq_of_support_subset hU.measurableSet
        (fun x hx => hs ((tsupport_fderiv_apply_subset ℝ b) (subset_tsupport _ (by
          simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).1))))
    simpa only [he, Pi.zero_apply, mul_zero, integral_zero] using ht


/-- The compact-local L² formulation needed when a density may degenerate at the chamber
boundary. Convergence is required only on each compact subset of the open chamber. -/
theorem directional_derivative_closable_local_L2 [IsAddHaarMeasure (volume : Measure E)]
    {U : Set E} (hU : IsOpen U) {u : ℕ → E → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (b : E) {v : E → ℝ}
    (hlocal : ∀ (K : Set E), IsCompact K → K ⊆ U →
      ∃ (huLp : ∀ n, MemLp (u n) 2 (volume.restrict K))
        (hdLp : ∀ n, MemLp (fun x => fderiv ℝ (u n) x b) 2 (volume.restrict K))
        (hvLp : MemLp v 2 (volume.restrict K)),
        Tendsto (fun n => (huLp n).toLp (u n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (hdLp n).toLp (fun x => fderiv ℝ (u n) x b))
          atTop (𝓝 (hvLp.toLp v))) :
    ∀ᵐ x : E, x ∈ U → v x = 0 := by
  have hvloc : LocallyIntegrableOn v U volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    obtain ⟨_, _, hvK, _, _⟩ := hlocal K hK hKU
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
    exact MemLp.integrable (by norm_num) hvK
  apply ae_eq_zero_of_directional_test_limits (u := u)
    (d := fun n x => fderiv ℝ (u n) x b) hU hvloc b
  · intro g hg hc hs n
    obtain ⟨huLp, hdLp, hvLp, hlim, hdlim⟩ := hlocal (tsupport g) hc hs
    have hdiff (x : E) (hx : x ∈ tsupport g) : DifferentiableAt ℝ (u n) x :=
      ((hu n).differentiableOn_one x (hs hx)).differentiableAt (hU.mem_nhds (hs hx))
    have hgLp : MemLp g 2 (volume.restrict (tsupport g)) := hg.continuous.memLp_of_hasCompactSupport hc
    have hgdcont : Continuous (fun x => fderiv ℝ g x b) :=
      (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have hgdLp : MemLp (fun x => fderiv ℝ g x b) 2 (volume.restrict (tsupport g)) :=
      hgdcont.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ b)
    have hsG : Function.support g ⊆ tsupport g := subset_tsupport g
    have hsD : Function.support (fun x => fderiv ℝ g x b) ⊆ tsupport g :=
      (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ b)
    have hiDG : Integrable (fun x => fderiv ℝ (u n) x b * g x) :=
      integrable_of_integrableOn_of_support_subset (isClosed_tsupport g).measurableSet
        (fun x hx => hsG (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((hdLp n).fun_mul hgLp))
    have hiGD : Integrable (fun x => u n x * fderiv ℝ g x b) :=
      integrable_of_integrableOn_of_support_subset (isClosed_tsupport g).measurableSet
        (fun x hx => hsD (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((huLp n).fun_mul hgdLp))
    have hiG : Integrable (fun x => u n x * g x) :=
      integrable_of_integrableOn_of_support_subset (isClosed_tsupport g).measurableSet
        (fun x hx => hsG (by simpa only [Function.mem_support] using (mul_ne_zero_iff.mp hx).2))
        (memLp_one_iff_integrable.mp ((huLp n).fun_mul hgLp))
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hiDG hiGD hiG hdiff
      (fun x _ => (hg.differentiable (by simp)) x)
    simp only [mul_comm] at hp ⊢
    linarith
  · intro g hg hc hs
    obtain ⟨huLp, hdLp, hvLp, hlim, hdlim⟩ := hlocal (tsupport g) hc hs
    have hgLp : MemLp g 2 (volume.restrict (tsupport g)) := hg.continuous.memLp_of_hasCompactSupport hc
    have ht := tendsto_integral_mul_of_toLp_tendsto hdLp hvLp hgLp hdlim
    have he (f : E → ℝ) : (∫ x, g x * f x ∂volume.restrict (tsupport g)) = ∫ x, g x * f x := by
      apply integral_restrict_eq_of_support_subset (isClosed_tsupport g).measurableSet
      intro x hx
      exact subset_tsupport g (mul_ne_zero_iff.mp hx).1
    simpa only [he] using ht
  · intro g hg hc hs
    obtain ⟨huLp, hdLp, hvLp, hlim, hdlim⟩ := hlocal (tsupport g) hc hs
    have hgdcont : Continuous (fun x => fderiv ℝ g x b) :=
      (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have hgdLp : MemLp (fun x => fderiv ℝ g x b) 2 (volume.restrict (tsupport g)) :=
      hgdcont.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ b)
    have hz : MemLp (0 : E → ℝ) 2 (volume.restrict (tsupport g)) := MemLp.zero
    have hlim' : Tendsto (fun n => (huLp n).toLp (u n)) atTop (𝓝 (hz.toLp 0)) := by
      simpa only [MemLp.toLp_zero] using hlim
    have ht := tendsto_integral_mul_of_toLp_tendsto huLp hz hgdLp hlim'
    have he (f : E → ℝ) : (∫ x, fderiv ℝ g x b * f x ∂volume.restrict (tsupport g)) =
        ∫ x, fderiv ℝ g x b * f x := by
      apply integral_restrict_eq_of_support_subset (isClosed_tsupport g).measurableSet
      intro x hx
      exact (tsupport_fderiv_apply_subset ℝ b) (subset_tsupport _ (mul_ne_zero_iff.mp hx).1)
    simpa only [he, Pi.zero_apply, mul_zero, integral_zero] using ht

end OpenChamber

end SineBetaTailTriviality
end
