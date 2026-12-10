/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergDomain
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The two integration orders in Anderson's proof of Selberg's integral -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE

theorem setLIntegral_fiber_indicator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (A : Set X) (B : X → Set Y)
    (hA : MeasurableSet A) (hB : ∀ x, MeasurableSet (B x)) (F : X → Y → ℝ≥0∞) :
    (∫⁻ x in A, ∫⁻ y in B x, F x y ∂ν ∂μ) =
      ∫⁻ x, ∫⁻ y, (if x ∈ A ∧ y ∈ B x then F x y else 0) ∂ν ∂μ := by
  classical
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, ← lintegral_indicator (hB x)]
    apply lintegral_congr
    intro y
    simp only [indicator_apply, hx, true_and]
  · rw [indicator_of_notMem hx]
    simp only [hx, false_and, ite_false, lintegral_zero]

theorem isOpen_selberg_joint_domain (n : ℕ) :
    IsOpen {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
      p.1 ∈ orderedUnitRegion n ∧ p.2 ∈ interlacingBox (Continuous.edgeExtension p.1)} := by
  have he : {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
      p.1 ∈ orderedUnitRegion n ∧ p.2 ∈ interlacingBox (Continuous.edgeExtension p.1)} =
      (Prod.snd ⁻¹' orderedUnitRegion (n + 1)) ∩
        (⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) |
          p.2 i.succ < p.1 i ∧ p.1 i < p.2 i.castSucc}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact selberg_interlacing_domain_iff p.1 p.2
  rw [he]
  exact ((isOpen_orderedUnitRegion (n + 1)).preimage continuous_snd).inter
    (isOpen_iInter_of_finite fun i =>
      (isOpen_lt ((continuous_apply i.succ).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i.castSucc).comp continuous_snd)))

/-- Tonelli on the exact common domain; the source Selberg kernel will supply
measurability, and no integrability premise is required. -/
theorem selberg_lintegral_swap {n : ℕ}
    (F : (Fin n → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z in orderedUnitRegion n, ∫⁻ y in interlacingBox (Continuous.edgeExtension z), F z y) =
      ∫⁻ y in orderedUnitRegion (n + 1), ∫⁻ z in interlacingBox y, F z y := by
  classical
  have hG : Measurable (Function.uncurry (fun z y =>
      if z ∈ orderedUnitRegion n ∧ y ∈ interlacingBox (Continuous.edgeExtension z) then F z y else 0)) :=
    Measurable.ite (isOpen_selberg_joint_domain n).measurableSet hF measurable_const
  calc
    _ = ∫⁻ z, ∫⁻ y,
        if z ∈ orderedUnitRegion n ∧ y ∈ interlacingBox (Continuous.edgeExtension z) then F z y else 0 :=
      setLIntegral_fiber_indicator volume volume _ _ (isOpen_orderedUnitRegion n).measurableSet
        (fun z => (isOpen_interlacingBox (Continuous.edgeExtension z)).measurableSet) F
    _ = ∫⁻ y, ∫⁻ z,
        if z ∈ orderedUnitRegion n ∧ y ∈ interlacingBox (Continuous.edgeExtension z) then F z y else 0 :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ y, ∫⁻ z,
        if y ∈ orderedUnitRegion (n + 1) ∧ z ∈ interlacingBox y then F z y else 0 := by
      simp_rw [selberg_interlacing_domain_iff]
    _ = _ := (setLIntegral_fiber_indicator volume volume _ _
      (isOpen_orderedUnitRegion (n + 1)).measurableSet
      (fun y => (isOpen_interlacingBox y).measurableSet) (fun y z => F z y)).symm

end CBetaE

end
