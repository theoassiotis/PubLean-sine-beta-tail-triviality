/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.NormalEndpointPowers

/-! # Ambient divergence from a positive-measure family of normal slices -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE.Continuous

theorem measurable_offEndpointProduct (k q : ℕ) (delta : ℝ) : Measurable (offEndpointProduct k q delta) := by
  unfold offEndpointProduct
  apply Finset.measurable_prod
  intro p _
  have hm := (continuous_restore_entry p.val).measurable
  exact (hm.mul (measurable_const.sub hm)).pow_const (delta - 1)

theorem measurable_joinBlockFace_fixed {k q : ℕ} (z : BlockFreeIndex k q → ℝ) : Measurable (joinBlockFace z) := by
  have he : (joinBlockFaceAffine z : (NormalFreeIndex k q → ℝ) → (FreeIndex k q → ℝ)) = joinBlockFace z :=
    funext (joinBlockFaceAffine_apply z)
  rw [← he]
  exact (joinBlockFaceAffine z).continuous_of_finiteDimensional.measurable

theorem normal_offEndpoint_integral_eq_top {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) {delta : ℝ}
    (hd' : delta ≤ 1) (hcrit : delta * (k * q ^ 2 : ℕ) ≤ 1)
    {z : BlockFreeIndex k q → ℝ} (hz : z ∈ faceParameterRegion k q) :
    (∫⁻ u in {u | joinBlockFace z u ∈ strictRegion k q},
      ENNReal.ofReal (offEndpointProduct k q delta (joinBlockFace z u))) = ⊤ := by
  have : Nonempty (NormalFreeIndex k q) := normalFreeIndex_nonempty hk hq
  have h := nonpositive_affine_integral_eq_top (normalEndpointGap z) (normalEndpointPower k q delta)
    (normalCentre k q) (normalFaceBase k q)
    ((normalEndpointGap_pos_iff z _).mpr hz)
    (normalEndpointGap_nonneg z _ (joinBlockFace_base_mem_region hq hz))
    (normalEndpointPower_nonpos k q hd') (normalEndpoint_bad_degree hq hk hcrit z)
  have hS : {u | ∀ a, 0 < normalEndpointGap z a u} = {u | joinBlockFace z u ∈ strictRegion k q} := by
    ext u
    exact normalEndpointGap_pos_iff z u
  rw [hS] at h
  have hmeas : MeasurableSet {u | joinBlockFace z u ∈ strictRegion k q} :=
    (isOpen_strictRegion k q).measurableSet.preimage (measurable_joinBlockFace_fixed z)
  have he : (∫⁻ u in {u | joinBlockFace z u ∈ strictRegion k q},
      ENNReal.ofReal (affinePowerProduct (normalEndpointGap z) (normalEndpointPower k q delta) u)) =
        ∫⁻ u in {u | joinBlockFace z u ∈ strictRegion k q},
          ENNReal.ofReal (offEndpointProduct k q delta (joinBlockFace z u)) := by
    apply setLIntegral_congr_fun hmeas
    intro u hu
    exact congrArg ENNReal.ofReal (normalEndpoint_product_eq delta z u hu)
  rw [he] at h
  exact h

/-- This is divergence in the ambient source free-coordinate measure. The set
of tangential parameters has strictly positive Lebesgue measure, and Tonelli
integrates the infinite normal slices over that entire set. -/
theorem offEndpoint_integral_eq_top {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) {delta : ℝ}
    (hd' : delta ≤ 1) (hcrit : delta * (k * q ^ 2 : ℕ) ≤ 1) :
    (∫⁻ x in strictRegion k q, ENNReal.ofReal (offEndpointProduct k q delta x)) = ⊤ := by
  have hF : Measurable (fun x => ENNReal.ofReal (offEndpointProduct k q delta x)) :=
    (measurable_offEndpointProduct k q delta).ennreal_ofReal
  rw [← lintegral_indicator (isOpen_strictRegion k q).measurableSet,
    lintegral_joinBlockFace k q _ (hF.indicator (isOpen_strictRegion k q).measurableSet)]
  have hlower (z : BlockFreeIndex k q → ℝ) :
      (faceParameterRegion k q).indicator (fun _ => (⊤ : ℝ≥0∞)) z ≤
        ∫⁻ u : NormalFreeIndex k q → ℝ,
          (strictRegion k q).indicator (fun x => ENNReal.ofReal (offEndpointProduct k q delta x)) (joinBlockFace z u) := by
    by_cases hz : z ∈ faceParameterRegion k q
    · rw [indicator_of_mem hz]
      have hS : MeasurableSet {u | joinBlockFace z u ∈ strictRegion k q} :=
        (isOpen_strictRegion k q).measurableSet.preimage (measurable_joinBlockFace_fixed z)
      have he : (∫⁻ u : NormalFreeIndex k q → ℝ,
          (strictRegion k q).indicator (fun x => ENNReal.ofReal (offEndpointProduct k q delta x)) (joinBlockFace z u)) =
          ∫⁻ u in {u | joinBlockFace z u ∈ strictRegion k q},
            ENNReal.ofReal (offEndpointProduct k q delta (joinBlockFace z u)) := by
        rw [← lintegral_indicator hS]
        rfl
      rw [he, normal_offEndpoint_integral_eq_top hk hq hd' hcrit hz]
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hle := lintegral_mono (μ := volume) hlower
  have hleft : (∫⁻ z : BlockFreeIndex k q → ℝ,
      (faceParameterRegion k q).indicator (fun _ => (⊤ : ℝ≥0∞)) z) = ⊤ := by
    rw [lintegral_indicator (isOpen_faceParameterRegion k q).measurableSet, setLIntegral_const]
    exact ENNReal.top_mul (volume_faceParameterRegion_pos k q).ne'
  rw [hleft] at hle
  exact top_le_iff.mp hle

end CBetaE.Continuous

end
