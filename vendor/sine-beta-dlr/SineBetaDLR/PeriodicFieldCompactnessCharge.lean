module

public import SineBetaDLR.WeakFieldConstraints
public import SineBetaDLR.ConfigurationBorel

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

local instance periodicFieldCharge_configurationTopology : TopologicalSpace Configuration := Configuration.vagueTopology

theorem continuous_smearedChargeTest (ε : ℝ) {φ : Plane → ℝ} (hφ : Continuous φ) :
    Continuous (smearedChargeTest ε φ) := by
  let K := Metric.sphere (0 : Plane) |ε|
  let ν := truncationCircleMeasure ε
  have hKae : ∀ᵐ X ∂ν, X ∈ K := by
    filter_upwards [ae_truncationCircleMeasure_norm ε] with X hX
    simpa only [K, Metric.mem_sphere, dist_zero_right] using hX
  have hν : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem hKae
  rw [funext (smearedChargeTest_eq_integral ε hφ.measurable)]
  change Continuous (fun x => ∫ X, φ (X + onAxis x) ∂ν)
  rw [← hν]
  exact continuous_parametric_integral_of_continuous
    (μ := ν) (f := fun (x : ℝ) (X : Plane) => φ (X + onAxis x))
    (hφ.comp (continuous_snd.add (continuous_onAxis.comp continuous_fst)))
    (isCompact_sphere _ _)

theorem hasCompactSupport_smearedChargeTest {ε : ℝ} (hε : 0 < ε) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (smearedChargeTest ε φ) := by
  obtain ⟨R, _, hR⟩ := hφ.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(R + ε)) (R + ε)) isCompact_Icc
  intro x hx
  by_contra h
  exact hx (smearedChargeTest_eq_zero_of_outside hε
    (fun _ hX => image_eq_zero_of_notMem_tsupport (fun hY => hX (hR hY))) h)

theorem continuous_smearedChargeRHS {ε : ℝ} (hε : 0 < ε) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    Continuous (smearedChargeRHS ε φ) :=
  ((Configuration.continuous_integral_test _ (continuous_smearedChargeTest ε hφ)
    (hasCompactSupport_smearedChargeTest hε hcompact)).sub continuous_const).const_mul _

end

end SineBetaDLR

end
