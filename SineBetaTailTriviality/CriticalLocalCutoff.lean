module

public import SineBetaTailTriviality.CriticalGapCapacity
public import SineBetaTailTriviality.CriticalGapEnergy
public import SineBetaTailTriviality.CriticalSpatialCutoff
public import SineBetaTailTriviality.CollisionConsequences
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

local instance criticalLocalCutoffVagueTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- The local two-particle kernel with the spatial and logarithmic cutoffs of the source proof. -/
def criticalLocalPairKernel (R : ℝ) (n : ℕ) : ℝ → ℝ → ℝ :=
  collisionPairKernel (collisionSpatialBump R) (criticalCollisionProfile n)

theorem criticalLocalPairKernel_mem_of_ne_zero (R : ℝ) (n : ℕ) (x y : ℝ)
    (h : criticalLocalPairKernel R n x y ≠ 0) :
    x ∈ Ioo (-(R + 1)) (R + 1) ∧ y ∈ Ioo (-(R + 1)) (R + 1) := by
  constructor
  · by_contra hx
    exact h (by simp [criticalLocalPairKernel, collisionPairKernel, collisionSpatialBump_eq_zero_of_notMem hx])
  · by_contra hy
    exact h (by simp [criticalLocalPairKernel, collisionPairKernel, collisionSpatialBump_eq_zero_of_notMem hy])

theorem contDiff_criticalLocalPairKernel (R : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (criticalLocalPairKernel R n)) :=
  contDiff_collisionPairKernel (contDiff_collisionSpatialBump R) (contDiff_criticalCollisionProfile n)

theorem hasCompactSupport_criticalLocalPairKernel (R : ℝ) (n : ℕ) :
    HasCompactSupport (Function.uncurry (criticalLocalPairKernel R n)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod isCompact_Icc)
  intro p hp
  have h := criticalLocalPairKernel_mem_of_ne_zero R n p.1 p.2 hp
  exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩

def criticalLocalCollisionCutoff (R : ℝ) (n : ℕ) : Configuration → ℝ :=
  configurationCollisionPairCutoff (criticalLocalPairKernel R n)

/-- Each test gives an open half-superlevel neighborhood of all collisions in its closed box. -/
theorem criticalLocalCollisionCutoff_open_and_covers (R : ℝ) (n : ℕ) :
    IsOpen {γ | (1 / 2 : ℝ) < criticalLocalCollisionCutoff R n γ} ∧
    {γ : Configuration | ∃ x ∈ Icc (-R) R, 2 ≤ γ.measure {x}} ⊆
      {γ | (1 / 2 : ℝ) < criticalLocalCollisionCutoff R n γ} := by
  have hNonneg (x y : ℝ) : 0 ≤ criticalLocalPairKernel R n x y :=
    mul_nonneg (mul_nonneg (collisionSpatialBump_nonneg R x) (collisionSpatialBump_nonneg R y))
      (criticalLogCutoff_nonneg _ _ _)
  have hSub : Icc (-R) R ⊆ Ioo (-(R + 1)) (R + 1) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hDiag (x : ℝ) (hx : x ∈ Icc (-R) R) : criticalLocalPairKernel R n x x = 1 := by
    unfold criticalLocalPairKernel collisionPairKernel
    rw [collisionSpatialBump_eq_one hx, sub_self, criticalCollisionProfile_plateau
      (by rw [abs_zero]; exact (criticalCollisionInnerRadius_pos n).le), one_mul, one_mul]
  exact configurationCollisionPairCutoff_open_and_covers (contDiff_criticalLocalPairKernel R n).continuous
    (hasCompactSupport_criticalLocalPairKernel R n) hNonneg hSub measurableSet_Ioo (Metric.isBounded_Ioo _ _)
    (criticalLocalPairKernel_mem_of_ne_zero R n) hDiag

theorem smoothLocal_criticalLocalCollisionCutoff {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    SmoothLocal (criticalLocalCollisionCutoff R n) :=
  smoothLocal_configurationCollisionPairCutoff (contDiff_criticalLocalPairKernel R n)
    (hasCompactSupport_criticalLocalPairKernel R n) (r := R + 1) (by positivity)
    (criticalLocalPairKernel_mem_of_ne_zero R n)

/-- The zero-capacity branch from the remaining marked energy and mass
estimates for the explicit companion-paper test. -/
theorem collisionCapacity_eq_zero_of_criticalLocalCutoff_integrals (P : PointProcess)
    (hFinite : ∀ R n : ℕ, preEnergy P (criticalLocalCollisionCutoff R n) < ⊤)
    (hEnergy : ∀ R : ℕ, Tendsto (fun n => ∫⁻ γ, ∫⁻ x,
      ENNReal.ofReal (|particleGradient (criticalLocalCollisionCutoff R n) γ x| ^ 2) ∂γ.measure
        ∂(P : Measure Configuration)) atTop (𝓝 0))
    (hMass : ∀ R : ℕ, Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal (criticalLocalCollisionCutoff R n γ ^ 2)
       ∂(P : Measure Configuration)) atTop (𝓝 0)) :
    capacity P collisionSet = 0 := by
  rw [collisionSet_eq_iUnion]
  let F (R n : ℕ) : CoreFunction P :=
    configurationCollisionPairCore P (contDiff_criticalLocalPairKernel R n)
      (hasCompactSupport_criticalLocalPairKernel R n) (r := (R : ℝ) + 1) (by positivity)
      (criticalLocalPairKernel_mem_of_ne_zero R n) (hFinite R n)
  exact capacity_iUnion_eq_zero_of_vanishing_integral_core_superlevels _ F
    (fun R n => configurationCollisionPairCutoff_nonneg _)
    (fun R n => (criticalLocalCollisionCutoff_open_and_covers R n).1)
    (fun R n => (criticalLocalCollisionCutoff_open_and_covers R n).2)
    hEnergy hMass

end

end SineBetaTailTriviality

end
