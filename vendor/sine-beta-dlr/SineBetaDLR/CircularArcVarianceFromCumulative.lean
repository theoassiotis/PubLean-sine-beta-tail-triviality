module

public import SineBetaDLR.CircularPalmCountMoment
public import SineBetaDLR.CircularPeriodicErrorMoment

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR
noncomputable section

/-- Restriction to the half-open periodic cell preserves closed arc counts
when the discarded endpoint carries no particle. -/
theorem count_circularCenteredToUncentered_arc (N : ℕ) (γ : Configuration)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ (N : ℝ))
    (hAtom : γ.measure {(N : ℝ)/2} = 0) :
    (circularCenteredToUncentered N γ).count (Icc a b) =
      γ.count (Icc (a-(N : ℝ)/2) (b-(N : ℝ)/2)) := by
  have hf : Measurable (fun x : ℝ => x - (-(N : ℝ)/2)) := measurable_id.sub_const _
  have hpre : (fun x : ℝ => x - (-(N : ℝ)/2)) ⁻¹' Icc a b =
      Icc (a-(N : ℝ)/2) (b-(N : ℝ)/2) := by
    ext x
    change (a ≤ x - (-(N : ℝ)/2) ∧ x - (-(N : ℝ)/2) ≤ b) ↔
      (a-(N : ℝ)/2 ≤ x ∧ x ≤ b-(N : ℝ)/2)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsub : Icc (a-(N : ℝ)/2) (b-(N : ℝ)/2) ⊆
      Icc (-(N : ℝ)/2) ((N : ℝ)/2) := by
    apply Icc_subset_Icc <;> linarith
  have hrestrict : γ.measure.restrict (circularCell N) =
      γ.measure.restrict (Icc (-(N : ℝ)/2) ((N : ℝ)/2)) :=
    Measure.restrict_congr_set (Ico_ae_eq_Icc' hAtom)
  unfold Configuration.count
  change ⌊(((γ.measure.restrict (circularCell N)).map
    (fun x : ℝ => x - (-(N : ℝ)/2))) (Icc a b)).toReal⌋₊ = _
  rw [Measure.map_apply hf measurableSet_Icc, hpre, hrestrict,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub]

/-- An arc in the finite cell has the same discrepancy moment as an interval
of its length under the stationary periodic lift. Fixed endpoints are harmless. -/
theorem periodicGibbs_arcCount_secondMoment_eq_periodic {β : ℝ}
    (hβ : 0 < β) (N : ℕ) (hN : 0 < N) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
      ∂periodicGibbsConfigurationLaw β N) =
      countDiscrepancySecondMoment (periodicCircularProcess β hβ N hN) 0 (b-a) := by
  let P := periodicCircularProcess β hβ N hN
  have hm : Measurable (fun γ : Configuration =>
      ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)) :=
    ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const _).pow_const 2).ennreal_ofReal
  rw [periodicGibbsConfigurationLaw_eq_periodic_restrict_shift β N hN,
    lintegral_map hm (measurable_circularCenteredToUncentered N)]
  have he : (∫⁻ γ, ENNReal.ofReal
      ((((circularCenteredToUncentered N γ).count (Icc a b) : ℝ)-(b-a))^2)
      ∂periodicCircularLaw β N hN) =
      countDiscrepancySecondMoment P (a-(N : ℝ)/2) (b-(N : ℝ)/2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_measure_singleton_eq_zero
      (periodicCircularProcess_unitIntensity β hβ N hN) ((N : ℝ)/2)] with γ hγ
    rw [count_circularCenteredToUncentered_arc N γ ha hb hγ]
    congr 3
    ring
  rw [he]
  have h := countDiscrepancySecondMoment_translate
    (periodicCircularProcess_stationary β hβ N hN) (a-(N : ℝ)/2) (b-a)
  simpa only [show a-(N : ℝ)/2+(b-a) = b-(N : ℝ)/2 by ring] using h

/-- Circular rotation invariance transports the cumulative count moment to
every arc, including arcs touching either endpoint of the chosen cell. -/
theorem periodicGibbs_arcCount_secondMoment_eq_cumulative {β : ℝ}
    (hβ : 0 < β) (N : ℕ) (hN : 0 < N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
      ∂periodicGibbsConfigurationLaw β N) =
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 (b-a)) : ℝ)-(b-a))^2)
      ∂periodicGibbsConfigurationLaw β N) := by
  have h₁ := periodicGibbs_arcCount_secondMoment_eq_periodic hβ N hN ha hab hb
  have h₂ := periodicGibbs_arcCount_secondMoment_eq_periodic hβ N hN
    (a := 0) (b := b-a) le_rfl (sub_nonneg.mpr hab) (by linarith)
  simp only [sub_zero] at h₂
  exact h₁.trans h₂.symm

/-- The cumulative logarithmic variance profile already contains its linear
small-interval bound. Rotation invariance extends it to every circular arc. -/
theorem LogarithmicCircularCumulativeBound.linearCircularArcCountBound
    {β : ℝ} (hV : LogarithmicCircularCumulativeBound β) (hβ : 0 < β) :
    LinearCircularArcCountBound β := by
  obtain ⟨C, hC, hV⟩ := hV
  refine ⟨C, hC, fun N hN a b ha hab hb => ?_⟩
  rw [periodicGibbs_arcCount_secondMoment_eq_cumulative hβ N hN ha hab hb]
  apply (hV N hN (b-a) ⟨sub_nonneg.mpr hab, by linarith⟩).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  exact (min_le_left _ _).trans (min_le_left _ _)

end
end SineBetaDLR
end
