module

public import SineBetaDLR.Vacuum
public import SineBetaDLR.EnergyPairing
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

@[simp] theorem truncatedField_empty (E : Plane → Plane) (ε : ℝ) (X : Plane) :
    truncatedField Configuration.empty E ε X = E X := by
  simp [truncatedField]

/-- In the vacuum the weak divergence identity contains only the background. -/
theorem DivergenceCompatible.vacuum_pairing {E : Plane → Plane}
    (hE : DivergenceCompatible Configuration.empty E)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ X, fderiv ℝ φ X (E X)) = -2*Real.pi * ∫ x, φ (onAxis x) := by
  have h := hE φ hφ hc
  simpa only [Configuration.empty_measure, integral_zero_measure, zero_sub, mul_neg, neg_mul] using h

/-- The fixed bump used in the divergence test. -/
def vacuumEnergyBump : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩

def vacuumEnergyTest (R : ℝ) (X : Plane) : ℝ := vacuumEnergyBump (R⁻¹ • X)

theorem vacuumEnergyTest_contDiff (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vacuumEnergyTest R) := by
  have hScale : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Plane => R⁻¹ • X) :=
    contDiff_const_smul R⁻¹
  exact vacuumEnergyBump.contDiff.comp hScale

theorem vacuumEnergyTest_compact {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (vacuumEnergyTest R) :=
  vacuumEnergyBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

theorem vacuumEnergyTest_nonneg (R : ℝ) (X : Plane) : 0 ≤ vacuumEnergyTest R X :=
  vacuumEnergyBump.nonneg

theorem vacuumEnergyTest_axis_one {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : |x| ≤ R) :
    vacuumEnergyTest R (onAxis x) = 1 := by
  apply vacuumEnergyBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), norm_onAxis]
  change R⁻¹ * |x| ≤ 1
  exact (inv_mul_le_one₀ hR).mpr hx

/-- The vacuum background is detected by a nonzero smooth compact test. -/
theorem zero_not_divergenceCompatible_empty :
    ¬ DivergenceCompatible Configuration.empty (0 : Plane → Plane) := by
  intro h
  let φ := vacuumEnergyTest 1
  have hc : Continuous (fun x => φ (onAxis x)) :=
    (vacuumEnergyTest_contDiff 1).continuous.comp continuous_onAxis
  have hs : HasCompactSupport (fun x => φ (onAxis x)) :=
    hasCompactSupport_onAxis (vacuumEnergyTest_compact (by norm_num))
  have hp : 0 < ∫ x, φ (onAxis x) := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) (x := 0) hs
    (fun x => vacuumEnergyTest_nonneg 1 (onAxis x))
    (by rw [show φ (onAxis 0) = 1 from vacuumEnergyTest_axis_one (by norm_num) (by norm_num)]
        norm_num)
  have hi := h.vacuum_pairing (vacuumEnergyTest_contDiff 1)
    (vacuumEnergyTest_compact (by norm_num))
  simp at hi
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos hp]

end
end SineBetaDLR
end
