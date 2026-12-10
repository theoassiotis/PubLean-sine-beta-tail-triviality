module

public import SineBetaTailTriviality.FormConditionalConvergence
public import SineBetaTailTriviality.WeightedCollisionTrace
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

/-- Weighted squared approximation error of one one-sided gap slice. -/
noncomputable def collisionSliceSquaredError (β ε : ℝ) (f u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * (f t - u t) ^ 2)

/-- The raw weighted norm with no factor of one half in the derivative term. -/
noncomputable def collisionSliceEnergy (β ε : ℝ) (u u' : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * (u t ^ 2 + u' t ^ 2))

theorem collisionSliceEnergy_eq_ofReal_sqsum {β ε : ℝ} (hβ : 0 ≤ β)
    {u u' : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 ε))
    (hu' : ContinuousOn u' (Icc 0 ε)) :
    collisionSliceEnergy β ε u u' =
      ENNReal.ofReal (collisionWeightedSquare β ε u + collisionWeightedSquare β ε u') := by
  have hW : ContinuousOn (fun t : ℝ => t ^ β) (Icc 0 ε) :=
    (Real.continuous_rpow_const hβ).continuousOn
  have hI : IntegrableOn (fun t => t ^ β * (u t ^ 2 + u' t ^ 2)) (Icc 0 ε) :=
    (hW.mul ((hu.pow 2).add (hu'.pow 2))).integrableOn_compact isCompact_Icc
  have hPos : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 ε), 0 ≤ t ^ β * (u t ^ 2 + u' t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1 _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold collisionSliceEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal hI hPos]
  congr 1
  unfold collisionWeightedSquare
  simp_rw [mul_add]
  exact integral_add
    ((hW.mul (hu.pow 2)).integrableOn_compact isCompact_Icc)
    ((hW.mul (hu'.pow 2)).integrableOn_compact isCompact_Icc)

theorem measurable_collisionSliceSquaredError {X : Type*} [MeasurableSpace X]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) {f u : X → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun x => collisionSliceSquaredError β ε (f x) (u x)) := by
  have hW : Measurable (fun q : X × ℝ => q.2 ^ β) :=
    (Real.continuous_rpow_const hβ).measurable.comp measurable_snd
  have h : Measurable (fun q : X × ℝ =>
      ENNReal.ofReal (q.2 ^ β * (f q.1 q.2 - u q.1 q.2) ^ 2)) :=
    (hW.mul ((hf.sub hu).pow_const 2)).ennreal_ofReal
  exact h.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Icc 0 ε))

theorem measurable_collisionSliceEnergy {X : Type*} [MeasurableSpace X]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) {u u' : X → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (hu' : Measurable (Function.uncurry u')) :
    Measurable (fun x => collisionSliceEnergy β ε (u x) (u' x)) := by
  have hW : Measurable (fun q : X × ℝ => q.2 ^ β) :=
    (Real.continuous_rpow_const hβ).measurable.comp measurable_snd
  have h : Measurable (fun q : X × ℝ =>
      ENNReal.ofReal (q.2 ^ β * (u q.1 q.2 ^ 2 + u' q.1 q.2 ^ 2))) :=
    (hW.mul ((hu.pow_const 2).add (hu'.pow_const 2))).ennreal_ofReal
  exact h.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Icc 0 ε))

/-- Fatou lifts the one-dimensional trace bound once approximation holds
almost surely slice by slice. No common neighborhood radius is needed. -/
theorem lintegral_collisionSliceEnergy_liminf_of_ae_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {β ε : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε)
    {f : X → ℝ → ℝ} {u u' : ℕ → X → ℝ → ℝ}
    (hSmooth : ∀ᵐ x ∂μ, ∀ k,
      (∀ t ∈ Icc 0 ε, HasDerivAt (u k x) (u' k x t) t) ∧ ContinuousOn (u' k x) (Icc 0 ε))
    (hNear : ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
        (fun z => ENNReal.ofReal (z ^ β)), 1 ≤ f x t)
    (hErr : ∀ᵐ x ∂μ, Tendsto (fun k => collisionSliceSquaredError β ε (f x) (u k x))
      atTop (𝓝 0))
    (hMeas : ∀ k, AEMeasurable (fun x => collisionSliceEnergy β ε (u k x) (u' k x)) μ) :
    ENNReal.ofReal (1 / (4 * collisionSliceBound β ε)) * μ univ ≤
      liminf (fun k => ∫⁻ x, collisionSliceEnergy β ε (u k x) (u' k x) ∂μ) atTop := by
  let c := ENNReal.ofReal (1 / (4 * collisionSliceBound β ε))
  calc
    _ = ∫⁻ _ : X, c ∂μ := (lintegral_const c).symm
    _ ≤ ∫⁻ x, liminf (fun k => collisionSliceEnergy β ε (u k x) (u' k x)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hSmooth, hNear, hErr] with x hS hN hT
      obtain ⟨δ, hδ, hδε, hN⟩ := hN
      have hEv := eventually_weightedCollisionEnergy_lower_bound hβ₀ hβ₁ hε hδ hδε
        (fun k => (hS k).1) (fun k => (hS k).2) hN hT
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [hEv] with k hk
      have hC : ContinuousOn (u k x) (Icc 0 ε) := fun t ht =>
        ((hS k).1 t ht).continuousAt.continuousWithinAt
      rw [collisionSliceEnergy_eq_ofReal_sqsum hβ₀ hC (hS k).2]
      exact ENNReal.ofReal_le_ofReal hk
    _ ≤ _ := lintegral_liminf_le' hMeas

/-- Integrated subcritical slice lower bound, corresponding to the Fatou
step after equation (3.2) of Assiotis–Suzuki arXiv:2607.22333v1. The proof
extracts a subsequence realizing the original integrated lower limit, and
then uses a geometric subsequence to obtain almost-sure slice convergence. -/
theorem lintegral_collisionSliceEnergy_liminf_of_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {β ε : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε)
    {f : X → ℝ → ℝ} {u u' : ℕ → X → ℝ → ℝ}
    (hSmooth : ∀ᵐ x ∂μ, ∀ k,
      (∀ t ∈ Icc 0 ε, HasDerivAt (u k x) (u' k x t) t) ∧ ContinuousOn (u' k x) (Icc 0 ε))
    (hNear : ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
        (fun z => ENNReal.ofReal (z ^ β)), 1 ≤ f x t)
    (hErrMeas : ∀ k, AEMeasurable (fun x => collisionSliceSquaredError β ε (f x) (u k x)) μ)
    (hMeas : ∀ k, AEMeasurable (fun x => collisionSliceEnergy β ε (u k x) (u' k x)) μ)
    (hErr : Tendsto (fun k => ∫⁻ x, collisionSliceSquaredError β ε (f x) (u k x) ∂μ) atTop (𝓝 0)) :
    μ univ / ENNReal.ofReal (4 * collisionSliceBound β ε) ≤
      liminf (fun k => ∫⁻ x, collisionSliceEnergy β ε (u k x) (u' k x) ∂μ) atTop := by
  let E (k : ℕ) := ∫⁻ x, collisionSliceEnergy β ε (u k x) (u' k x) ∂μ
  let d (k : ℕ) (x : X) := collisionSliceSquaredError β ε (f x) (u k x)
  let L := liminf E atTop
  obtain ⟨s, hEL, hs⟩ :
      ∃ s : ℕ → ℕ, Tendsto (E ∘ s) atTop (𝓝 L) ∧ Tendsto s atTop atTop :=
    exists_seq_tendsto_liminf
  obtain ⟨r, hr, hrGeo⟩ := exists_strictMono_geometric_bound (hErr.comp hs)
  let σ := s ∘ r
  have hSum : (∫⁻ x, ∑' k, d (σ k) x ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun k => hErrMeas (σ k))]
    exact (ENNReal.tsum_le_tsum hrGeo).trans_lt (by rw [ENNReal.tsum_geometric_two]; norm_num)
  have hSlice : ∀ᵐ x ∂μ, Tendsto (fun k => d (σ k) x) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun k => hErrMeas (σ k))) hSum.ne] with x hx
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hBound := lintegral_collisionSliceEnergy_liminf_of_ae_tendsto μ hβ₀ hβ₁ hε
    (u := fun k => u (σ k)) (u' := fun k => u' (σ k))
    (hSmooth.mono fun _ hx k => hx (σ k)) hNear hSlice (fun k => hMeas (σ k))
  have hlim : Tendsto (E ∘ σ) atTop (𝓝 L) := hEL.comp hr.tendsto_atTop
  change ENNReal.ofReal (1 / (4 * collisionSliceBound β ε)) * μ univ ≤
    liminf (E ∘ σ) atTop at hBound
  rw [hlim.liminf_eq, ENNReal.ofReal_div_of_pos
    (mul_pos (by norm_num) (collisionSliceBound_pos hβ₀ hβ₁ hε)), ENNReal.ofReal_one,
    one_div, mul_comm] at hBound
  simpa only [div_eq_mul_inv, L] using hBound

end SineBetaTailTriviality

end
