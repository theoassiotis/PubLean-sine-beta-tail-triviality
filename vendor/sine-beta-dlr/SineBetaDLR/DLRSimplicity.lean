module

public import SineBetaDLR.BinomialLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Gluing an interior configuration to an exterior restriction recovers the
interior configuration when restricted back to the window. -/
theorem Configuration.restrict_glue {s : Set ℝ} (hs : MeasurableSet s)
    (η γ : Configuration) (hη : η ∈ Configuration.Inside s) :
    (η.add (γ.restrict sᶜ hs.compl)).restrict s hs = η := by
  apply Configuration.ext_measure
  change (η.measure + γ.measure.restrict sᶜ).restrict s = η.measure
  rw [Measure.restrict_add, Measure.restrict_restrict hs, inter_compl_self,
    Measure.restrict_empty, add_zero]
  exact Measure.restrict_eq_self_of_ae_mem hη

/-- The DLR identity forces the restriction to every admissible window to be
simple almost surely. This uses the bounded Borel indicator of nonsimplicity
as its test function. -/
theorem CanonicalDLR.ae_restrict_simple {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) :
    ∀ᵐ γ ∂(P : Measure Configuration), (γ.restrict Λ.carrier Λ.measurable).Simple := by
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, _hK, _hKm, hKA, hDLR⟩
  let bad : Set Configuration :=
    {γ | ¬(γ.restrict Λ.carrier Λ.measurable).Simple}
  have hbad : MeasurableSet bad :=
    (Configuration.measurableSet_simple.preimage
      (Configuration.measurable_restrict Λ.measurable)).compl
  let F : Configuration → ℝ := bad.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hbad
  have hFb : Bornology.IsBounded (range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro y ⟨γ, rfl⟩
    by_cases hγ : γ ∈ bad <;> simp [F, hγ]
  have hinner : (fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
      ∂K γ) =ᵐ[(P : Measure Configuration)] 0 := by
    filter_upwards [hPA] with γ hγ
    obtain ⟨M, _hM, _hpos, _hfin, hEq⟩ := hKA γ hγ
    have hgood : ∀ᵐ η ∂K γ, η ∈ Configuration.Inside Λ.carrier ∧ η.Simple := by
      rw [hEq]
      exact (ae_canonicalGibbs_inside β Λ γ M).and (ae_canonicalGibbs_simple β Λ γ M)
    calc
      (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ) =
          ∫ _η, (0 : ℝ) ∂K γ := by
        apply integral_congr_ae
        filter_upwards [hgood] with η hη
        have hsimple : ((η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)).restrict
            Λ.carrier Λ.measurable).Simple := by
          rw [Configuration.restrict_glue Λ.measurable η γ hη.1]
          exact hη.2
        simp [F, bad, hsimple]
      _ = 0 := by simp
  have hzero : ∫ γ, F γ ∂(P : Measure Configuration) = 0 := by
    rw [hDLR F hF hFb, integral_congr_ae hinner]
    simp
  have hnonneg : 0 ≤ᵐ[(P : Measure Configuration)] F := by
    exact ae_of_all _ (fun γ => by by_cases hγ : γ ∈ bad <;> simp [F, hγ])
  have hint : Integrable F (P : Measure Configuration) :=
    (integrable_const (1 : ℝ)).indicator hbad
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  filter_upwards [hae] with γ hγ
  by_contra hns
  have : F γ = 1 := by simp [F, bad, hns]
  rw [this] at hγ
  norm_num at hγ

/-- Positive-volume windows exhausting the line. -/
def simplicityWindow (m : ℕ) : Window where
  carrier := Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc _ _
  volume_pos := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-- Assiotis, Lemma 2.8: every process satisfying the canonical DLR equations
is supported on simple configurations. -/
theorem CanonicalDLR.ae_simple {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple := by
  have hall : ∀ᵐ γ ∂(P : Measure Configuration),
      ∀ m : ℕ, (γ.restrict (simplicityWindow m).carrier (simplicityWindow m).measurable).Simple :=
    ae_all_iff.mpr (fun m => hP.ae_restrict_simple (simplicityWindow m))
  filter_upwards [hall] with γ hγ
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  have hx : x ∈ (simplicityWindow m).carrier := by
    change -((m : ℝ) + 1) ≤ x ∧ x ≤ (m : ℝ) + 1
    constructor
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  have h := hγ m x
  change γ.measure.restrict (simplicityWindow m).carrier {x} ≤ 1 at h
  rw [Measure.restrict_apply (measurableSet_singleton x)] at h
  simpa [singleton_inter_of_mem hx] using h

end
end SineBetaDLR

end
