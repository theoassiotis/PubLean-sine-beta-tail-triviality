module

public import SineBetaMom.PhaseEntranceSymmetry

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem eventually_t_mem_phaseEntranceWindow (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, t ∈ Icc (-(n:ℝ)) (n:ℝ) := by
  obtain ⟨R,hR⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop R] with n hn
  have h := hR.trans (Nat.cast_le.mpr hn)
  exact ⟨(neg_le_neg h).trans (neg_abs_le _),(le_abs_self _).trans h⟩

/-- The nonnegative finite-start order survives the entrance limit. -/
theorem ae_phaseEntranceLimit_order {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ x y : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ᵐ ω ∂P.law, ∀ t : ℝ,
    phaseEntranceLimit P β δ x t ω ≤ phaseEntranceLimit P β δ y t ω := by
  have hF : ∀ᵐ ω ∂P.law, ∀ n : ℕ, ∀ t ∈ Icc (-(n:ℝ)) (n:ℝ),
      phaseEntranceZeroStart P β δ x n t ω ≤ phaseEntranceZeroStart P β δ y n t ω := by
    apply ae_all_iff.mpr
    intro n
    exact ae_phaseEulerUniformLimit_le_of_le (δ := δ) hNoise hβ.le hxy (by simp)
      (x₀ := fun _ => 0) (y₀ := fun _ => 0) measurable_const measurable_const
      (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hF,ae_phaseEntranceLimit_tendsto hNoise hβ hδ hx,
    ae_phaseEntranceLimit_tendsto hNoise hβ hδ (hx.trans hxy)] with ω hω hxω hyω t
  exact le_of_tendsto_of_tendsto (hxω t) (hyω t)
    ((eventually_t_mem_phaseEntranceWindow t).mono fun n ht => hω n t ht)

private theorem ae_phaseEntranceLimit_nonneg {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ x : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, 0 ≤ phaseEntranceLimit P β δ x t ω := by
  filter_upwards [ae_phaseEntranceZeroStart_nonneg (δ := δ) hNoise hβ.le hx,
    ae_phaseEntranceLimit_tendsto hNoise hβ hδ hx] with ω hω hc t
  exact ge_of_tendsto (hc t) ((eventually_t_mem_phaseEntranceWindow t).mono fun n ht => hω n t ht)

/-- For each ordered pair of real spectral parameters, the two full
entrance paths are ordered on a single probability-one event. -/
theorem ae_phaseEntranceAllSpectra_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ x y : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hxy : x ≤ y) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ,
      phaseEntranceAllSpectra P β δ x t ω ≤ phaseEntranceAllSpectra P β δ y t ω := by
  by_cases hx : 0 ≤ x
  · simpa only [phaseEntranceAllSpectra, ite_eq_left hx, ite_eq_left (hx.trans hxy)] using
      ae_phaseEntranceLimit_order hNoise hβ hδ hx hxy
  · let R := phaseWithReflectedNoise P
    let : IsProbabilityMeasure R.law := ‹IsProbabilityMeasure P.law›
    have hR : IsBrownianNoise R := isBrownianNoise_phaseWithReflectedNoise hNoise
    have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    by_cases hy : 0 ≤ y
    · have hA : ∀ᵐ ω ∂P.law, ∀ t : ℝ, 0 ≤ phaseEntranceLimit R β δ (-x) t ω :=
        ae_phaseEntranceLimit_nonneg hR hβ hδ hx'
      filter_upwards [hA,ae_phaseEntranceLimit_nonneg hNoise hβ hδ hy] with ω hA hB t
      simp only [phaseEntranceAllSpectra, ite_eq_right hx, ite_eq_left hy]
      exact (neg_nonpos.mpr (hA t)).trans (hB t)
    · have h : ∀ᵐ ω ∂P.law, ∀ t : ℝ,
          phaseEntranceLimit R β δ (-y) t ω ≤ phaseEntranceLimit R β δ (-x) t ω :=
        ae_phaseEntranceLimit_order hR hβ hδ (neg_nonneg.mpr (le_of_not_ge hy)) (neg_le_neg hxy)
      filter_upwards [h] with ω hw t
      simpa only [phaseEntranceAllSpectra, ite_eq_right hx, ite_eq_right hy] using neg_le_neg (hw t)

/-- Countably many rational spectral values are ordered simultaneously,
with one event supporting every time. -/
theorem ae_phaseEntrance_rationalMonotone {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, Monotone (fun x : ℚ => phaseEntranceAllSpectra P β δ (x:ℝ) t ω) := by
  have h : ∀ᵐ ω ∂P.law, ∀ x y : ℚ, x ≤ y → ∀ t : ℝ,
      phaseEntranceAllSpectra P β δ (x:ℝ) t ω ≤ phaseEntranceAllSpectra P β δ (y:ℝ) t ω := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro y
    by_cases hxy : x ≤ y
    · exact (ae_phaseEntranceAllSpectra_le hNoise hβ hδ (show (x:ℝ) ≤ (y:ℝ) by exact_mod_cast hxy)).mono
        fun _ hv _ => hv
    · exact Eventually.of_forall fun _ h => (hxy h).elim
  exact h.mono fun _ hω t x y hxy => hω x y hxy t

end SineBetaMom

end
