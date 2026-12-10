module

public import SineBetaDLR.Conditioning
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

theorem count_ae_eq_zero_of_volume_zero {P : PointProcess} (hI : UnitIntensity P)
    {Λ : Set ℝ} (hΛ : MeasurableSet Λ) (hB : Bornology.IsBounded Λ) (hzero : volume Λ = 0) :
    (fun γ : Configuration => γ.count Λ) =ᵐ[(P : Measure Configuration)] fun _ => 0 := by
  have hi : (∫⁻ γ, γ.measure Λ ∂(P : Measure Configuration)) = 0 :=
    (hI Λ hΛ hB).trans hzero
  have hz := (lintegral_eq_zero_iff' (Configuration.measurable_apply hΛ).aemeasurable).mp hi
  filter_upwards [hz] with γ hγ
  change γ.measure Λ = 0 at hγ
  rw [γ.measure_eq_count hΛ hB] at hγ
  exact_mod_cast hγ

/-- An exterior-Borel count version gives measurability in the paper's
ambient-law completion of the exterior sigma-field. -/
theorem completedExterior_measurable_count_of_borel_version {P : PointProcess}
    {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    {n : Configuration → ℕ} (hn : Measurable n)
    (he : (fun γ : Configuration => γ.count Λ) =ᵐ[(P : Measure Configuration)]
      fun γ => n (γ.restrict Λᶜ hΛ.compl)) :
    @Measurable Configuration ℕ (completedSigma P (exteriorSigma Λ) (exteriorSigma_le Λ))
      inferInstance (fun γ => γ.count Λ) := by
  have hm : @Measurable Configuration ℕ (exteriorSigma Λ) inferInstance
      (fun γ => n (γ.restrict Λᶜ hΛ.compl)) := by
    rw [exteriorSigma_eq_comap_restrict hΛ]
    exact hn.comp (comap_measurable _)
  intro S hS
  exact ⟨_, hm hS, he.preimage S⟩

/-- To recover the complete Proposition 2.7(a) interface, it suffices to
establish a Borel exterior count version on positive-volume bounded windows.
Unit intensity supplies the zero-volume case. -/
theorem numberRigid_of_positiveWindow_exterior_count {P : PointProcess} (hI : UnitIntensity P)
    (h : ∀ Λ : Window, ∃ n : Configuration → ℕ, Measurable n ∧
      (fun γ : Configuration => γ.count Λ.carrier) =ᵐ[(P : Measure Configuration)]
        fun γ => n (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :
    NumberRigid P := by
  intro Λ hΛ hB
  by_cases hzero : volume Λ = 0
  · exact completedExterior_measurable_count_of_borel_version hΛ (n := fun _ => 0)
      measurable_const (count_ae_eq_zero_of_volume_zero hI hΛ hB hzero)
  · let W : Window := ⟨Λ, hΛ, hB, pos_iff_ne_zero.mpr hzero⟩
    obtain ⟨n, hn, he⟩ := h W
    exact completedExterior_measurable_count_of_borel_version hΛ hn he

end
end SineBetaDLR
end
