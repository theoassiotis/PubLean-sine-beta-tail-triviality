/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Bounded integer moments determine every continuous test integral -/

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace CBetaE

theorem integrable_comp_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {mu : Measure Ω} [IsFiniteMeasure mu] {X : Ω → ℝ} (hX : Measurable X)
    (a b : ℝ) (hmem : ∀ᵐ w ∂mu, X w ∈ Icc a b) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun w => f (X w)) mu := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' (hf.measurable.comp hX).aestronglyMeasurable
    (hmem.mono (fun w hw => hC (X w) hw))

theorem integral_polynomial_eq_of_bounded_moments
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {mu : Measure Ω} {nu : Measure Ξ} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (a b : ℝ) (hmemX : ∀ᵐ w ∂mu, X w ∈ Icc a b) (hmemY : ∀ᵐ w ∂nu, Y w ∈ Icc a b)
    (hmom : ∀ m : ℕ, (∫ w, X w ^ m ∂mu) = ∫ w, Y w ^ m ∂nu) (P : Polynomial ℝ) :
    (∫ w, P.eval (X w) ∂mu) = ∫ w, P.eval (Y w) ∂nu := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add]
    rw [integral_add (integrable_comp_of_ae_mem_Icc hX a b hmemX _ P.continuous)
        (integrable_comp_of_ae_mem_Icc hX a b hmemX _ Q.continuous),
      integral_add (integrable_comp_of_ae_mem_Icc hY a b hmemY _ P.continuous)
        (integrable_comp_of_ae_mem_Icc hY a b hmemY _ Q.continuous), hP, hQ]
  | monomial m c =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, integral_const_mul, hmom m]

theorem integral_continuous_eq_of_bounded_moments
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {mu : Measure Ω} {nu : Measure Ξ} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (a b : ℝ) (hmemX : ∀ᵐ w ∂mu, X w ∈ Icc a b) (hmemY : ∀ᵐ w ∂nu, Y w ∈ Icc a b)
    (hmom : ∀ m : ℕ, (∫ w, X w ^ m ∂mu) = ∫ w, Y w ^ m ∂nu)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ w, f (X w) ∂mu) = ∫ w, f (Y w) ∂nu := by
  apply eq_of_forall_dist_le
  intro eps heps
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b f hf.continuousOn (eps / 2) (by positivity)
  have hiX := integrable_comp_of_ae_mem_Icc hX a b hmemX f hf
  have hiY := integrable_comp_of_ae_mem_Icc hY a b hmemY f hf
  have hiPX := integrable_comp_of_ae_mem_Icc hX a b hmemX (fun x => P.eval x) P.continuous
  have hiPY := integrable_comp_of_ae_mem_Icc hY a b hmemY (fun x => P.eval x) P.continuous
  have hbX : ‖(∫ w, f (X w) ∂mu) - ∫ w, P.eval (X w) ∂mu‖ ≤ eps / 2 := by
    rw [← integral_sub hiX hiPX]
    have hb := norm_integral_le_of_norm_le_const (hmemX.mono (fun w hw =>
      (show ‖f (X w) - P.eval (X w)‖ ≤ eps / 2 by
        simpa only [Real.norm_eq_abs, abs_sub_comm] using (hP (X w) hw).le)))
    simpa only [probReal_univ, mul_one] using hb
  have hbY : ‖(∫ w, f (Y w) ∂nu) - ∫ w, P.eval (Y w) ∂nu‖ ≤ eps / 2 := by
    rw [← integral_sub hiY hiPY]
    have hb := norm_integral_le_of_norm_le_const (hmemY.mono (fun w hw =>
      (show ‖f (Y w) - P.eval (Y w)‖ ≤ eps / 2 by
        simpa only [Real.norm_eq_abs, abs_sub_comm] using (hP (Y w) hw).le)))
    simpa only [probReal_univ, mul_one] using hb
  have heq := integral_polynomial_eq_of_bounded_moments hX hY a b hmemX hmemY hmom P
  have ht := dist_triangle (∫ w, f (X w) ∂mu) (∫ w, P.eval (X w) ∂mu) (∫ w, f (Y w) ∂nu)
  rw [heq, dist_comm (∫ w, P.eval (Y w) ∂nu)] at ht
  rw [heq] at hbX
  simp only [dist_eq_norm] at ht ⊢
  linarith

end CBetaE

end
