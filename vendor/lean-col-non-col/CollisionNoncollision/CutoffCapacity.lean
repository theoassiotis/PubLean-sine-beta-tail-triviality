module

public import CollisionNoncollision.CapacityBasics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The factor four in the admissible cutoff estimate (2.14). -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem windowSquare_const_mul (c r : ℝ) (f : Configuration → ℝ) (θ : Configuration) :
    windowSquare r (fun ξ => c * f ξ) θ = ENNReal.ofReal (c ^ 2) * windowSquare r f θ := by
  let n := θ.count (window r)
  have hrep : sectorRep r θ (fun ξ => c * f ξ) (n := n) = c • sectorRep r θ f := rfl
  unfold windowSquare
  rw [hrep, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

theorem preEnergy_const_mul (μ : Law) (c : ℝ) (f : Configuration → ℝ) :
    preEnergy μ (fun ξ => c * f ξ) = ENNReal.ofReal (c ^ 2) * preEnergy μ f := by
  simp only [preEnergy, squareField, windowSquare_const_mul, ← ENNReal.mul_iSup]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem l2DistanceSq_const_mul_zero (μ : Law) (c : ℝ) {f : Configuration → ℝ}
    (hf : AEStronglyMeasurable f (μ : Measure Configuration)) :
    l2DistanceSq μ (fun ξ => c * f ξ) 0 = ENNReal.ofReal (c ^ 2) * l2DistanceSq μ f 0 := by
  have hcf : AEStronglyMeasurable (fun ξ => c * f ξ) (μ : Measure Configuration) :=
    aestronglyMeasurable_const.mul hf
  rw [l2DistanceSq_zero_eq_lintegral μ hcf, l2DistanceSq_zero_eq_lintegral μ hf]
  have hc : ‖c‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (c ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs]
  simp only [enorm_mul, mul_pow, hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem IsCore.const_mul {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f) (c : ℝ) :
    IsCore μ (fun ξ => c * f ξ) := by
  refine ⟨?_, hf.2.1.const_mul c, ?_⟩
  · obtain ⟨⟨r, hr, hM⟩, ⟨M, hbound⟩, hdiff⟩ := hf.1
    refine ⟨⟨r, hr, hM.const_mul c⟩, ⟨|c| * M, fun θ => ?_⟩, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound θ) (abs_nonneg _)
    · intro s hs η n
      exact ContDiffOn.const_smul c (hdiff s hs η n)
  rw [preEnergy_const_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2

/-- Equation (2.14): the open superlevel set of a continuous cutoff admits
twice that cutoff, so its capacity costs at most four times the original form norm. -/
theorem capacity_le_four_of_continuous_core {μ : Law} {A : Set Configuration} {f : Configuration → ℝ}
    (hf : IsCore μ f) (hc : Continuous f) (hA : ∀ θ ∈ A, f θ = 1) :
    capacity μ A ≤ 4 * (preEnergy μ f + l2DistanceSq μ f 0) := by
  let O : Set Configuration := {θ | 1 / 2 < f θ}
  have hO : IsOpen O := isOpen_lt continuous_const hc
  have hsub : A ⊆ O := fun θ hθ => by
    change 1 / 2 < f θ
    rw [hA θ hθ]
    norm_num
  have hadm : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ 2 * f θ := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with θ hθ
    change 1 / 2 < f θ at hθ
    linarith
  have hbound := capacity_le_core_test hO hsub (hf.const_mul 2) hadm
  rw [preEnergy_const_mul, l2DistanceSq_const_mul_zero μ 2 hf.2.1.aestronglyMeasurable] at hbound
  norm_num at hbound
  simpa [mul_add] using hbound

end

end CollisionNoncollision

end
