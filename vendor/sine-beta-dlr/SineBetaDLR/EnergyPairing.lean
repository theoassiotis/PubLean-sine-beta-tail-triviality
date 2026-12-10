module

public import SineBetaDLR.ElectricEnergy
public import SineBetaDLR.CountingIntegrals
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

theorem continuous_onAxis : Continuous onAxis := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const

@[simp] theorem norm_onAxis (x : ℝ) : ‖onAxis x‖ = |x| := by
  simp [onAxis, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- The restriction of a compactly supported test to the particle axis. -/
theorem hasCompactSupport_onAxis {φ : Plane → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ onAxis) := by
  obtain ⟨r, hr, hS⟩ := hφ.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) r)
  intro x hx
  have hax : onAxis x ∉ Metric.closedBall (0 : Plane) r := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_onAxis, Real.norm_eq_abs] using hx
  change φ (onAxis x) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hax (hS h))

/-- The charge pairings in the distributional equation are actual integrals. -/
theorem integrable_chargeTest (γ : Configuration) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) :
    Integrable (φ ∘ onAxis) γ.measure := by
  have ha := hasCompactSupport_onAxis hφ
  obtain ⟨r, _, hS⟩ := ha.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hS)).mp
    (γ.integrable_restrict_bounded measurableSet_closedBall Metric.isBounded_closedBall _)

theorem integrable_backgroundTest {φ : Plane → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (φ ∘ onAxis) := by
  exact (hφ.comp continuous_onAxis).integrable_of_hasCompactSupport (hasCompactSupport_onAxis hc)

/-- Local Lq fields, with q at least one, are locally integrable. -/
theorem LocallyLq.locallyIntegrable {q : ℝ} {E : Plane → Plane} (hq : 1 ≤ q)
    (hE : LocallyLq q E) : LocallyIntegrable E volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  let _ : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) r)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi := (MemLp.integrable hq' (hE r hr)).integrableOn (s := K)
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset hKr] at hi

/-- The field pairing in Definition 2.5 uses an integrable scalar function. -/
theorem integrable_divergencePairing {q : ℝ} {E : Plane → Plane} {φ : Plane → ℝ}
    (hq : 1 ≤ q) (hE : LocallyLq q E) (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun X => fderiv ℝ φ X (E X)) := by
  let K := tsupport φ
  let f := fun X => fderiv ℝ φ X (E X)
  have hK : IsCompact K := hc
  have hDeriv : Continuous (fderiv ℝ φ) := hd.continuous_fderiv (by norm_num)
  have hInt := (hE.locallyIntegrable hq).integrableOn_isCompact hK
  have hSupport : Function.support f ⊆ K := by
    intro X hX
    by_contra hn
    exact (Function.mem_support.mp hX) (by
      simp [f, fderiv_of_notMem_tsupport (𝕜 := ℝ) (show X ∉ tsupport φ from hn)])
  apply (integrableOn_iff_integrable_of_support_subset hSupport).mp
  have hMap : AEStronglyMeasurable f (volume.restrict K) :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      hInt.aestronglyMeasurable hDeriv.aestronglyMeasurable
  obtain ⟨C, hC⟩ := hK.bddAbove_image hDeriv.norm.continuousOn
  apply (hInt.norm.const_mul C).mono' hMap
  filter_upwards [ae_restrict_mem hK.measurableSet] with X hX
  exact ((fderiv ℝ φ X).le_opNorm (E X)).trans
    (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hX)) (norm_nonneg _))

/-- The weak equation depends only on the almost-everywhere field. -/
theorem DivergenceCompatible.congr_ae {γ : Configuration} {E F : Plane → Plane}
    (hE : DivergenceCompatible γ E) (hEF : E =ᵐ[volume] F) :
    DivergenceCompatible γ F := by
  intro φ hd hc
  rw [← integral_congr_ae (hEF.mono (fun X hX => congrArg (fderiv ℝ φ X) hX))]
  exact hE φ hd hc

theorem LocallyLq.congr_ae {q : ℝ} {E F : Plane → Plane}
    (hE : LocallyLq q E) (hEF : E =ᵐ[volume] F) : LocallyLq q F := by
  intro r hr
  exact (hE r hr).ae_eq (ae_restrict_of_ae hEF)

end

end SineBetaDLR

end
