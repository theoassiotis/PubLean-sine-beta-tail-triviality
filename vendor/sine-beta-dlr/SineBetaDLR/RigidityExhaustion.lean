module

public import SineBetaDLR.RigidityInterface
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

/-- A countable family of centered, positive-volume windows for the
rigidity argument in DHLM Lemma 3.8. -/
def rigidityExhaustionWindow (n : ℕ) : Window where
  carrier := Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc _ _
  volume_pos := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith

private theorem subset_rigidityExhaustionWindow (Λ : Window) :
    ∃ n, Λ.carrier ⊆ (rigidityExhaustionWindow n).carrier := by
  obtain ⟨R, hR⟩ := Λ.bounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun x hx => ?_⟩
  change -(n + 1 : ℝ) ≤ x ∧ x ≤ (n + 1 : ℝ)
  have h := hR x hx
  rw [Real.norm_eq_abs] at h
  have hx' := abs_le.mp h
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- Exterior-Borel count versions on one centered countable exhaustion
suffice for every bounded positive-volume Borel window. -/
theorem positiveWindow_exterior_count_of_centeredExhaustion {P : PointProcess}
    (hCentered : ∀ n : ℕ, ∃ k : Configuration → ℕ, Measurable k ∧
      (fun γ : Configuration => γ.count (rigidityExhaustionWindow n).carrier)
        =ᵐ[(P : Measure Configuration)] fun γ =>
          k (γ.restrict (rigidityExhaustionWindow n).carrierᶜ
            (rigidityExhaustionWindow n).measurable.compl)) :
    ∀ Λ : Window, ∃ k : Configuration → ℕ, Measurable k ∧
      (fun γ : Configuration => γ.count Λ.carrier) =ᵐ[(P : Measure Configuration)]
        fun γ => k (γ.restrict Λ.carrierᶜ Λ.measurable.compl) := by
  intro Λ
  obtain ⟨n, hSub⟩ := subset_rigidityExhaustionWindow Λ
  let B := rigidityExhaustionWindow n
  let D := B.carrier \ Λ.carrier
  have hDm : MeasurableSet D := B.measurable.diff Λ.measurable
  have hDb : Bornology.IsBounded D := B.bounded.subset sdiff_subset
  obtain ⟨k, hk, hEq⟩ := hCentered n
  let countFromExterior (ξ : Configuration) :=
    k (ξ.restrict B.carrierᶜ B.measurable.compl) - ξ.count D
  refine ⟨countFromExterior, ?_, ?_⟩
  · exact (hk.comp (Configuration.measurable_restrict B.measurable.compl)).sub
      (Configuration.measurable_count hDm)
  filter_upwards [hEq] with γ hγ
  have hRem : ∀ x ∈ D, x ∈ Λ.carrierᶜ := fun _ hx => hx.2
  have hR : (γ.restrict Λ.carrierᶜ Λ.measurable.compl).restrict B.carrierᶜ B.measurable.compl =
      γ.restrict B.carrierᶜ B.measurable.compl := by
    apply Configuration.ext_measure
    exact Measure.restrict_restrict_of_subset (compl_subset_compl.mpr hSub)
  have hDCount : (γ.restrict Λ.carrierᶜ Λ.measurable.compl).count D = γ.count D := by
    unfold Configuration.count
    change ⌊((γ.measure.restrict Λ.carrierᶜ) D).toReal⌋₊ = _
    rw [Measure.restrict_apply hDm, inter_eq_left.mpr hRem]
  have hUnion : Λ.carrier ∪ D = B.carrier := by
    ext x
    constructor
    · rintro (h | h)
      · exact hSub h
      · exact h.1
    · intro hx
      by_cases h : x ∈ Λ.carrier
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  have hSum := measure_union (μ := γ.measure) disjoint_sdiff_right hDm
  rw [hUnion, γ.measure_eq_count B.measurable B.bounded,
    γ.measure_eq_count Λ.measurable Λ.bounded, γ.measure_eq_count hDm hDb] at hSum
  have hSumNat : γ.count B.carrier = γ.count Λ.carrier + γ.count D := by exact_mod_cast hSum
  change γ.count Λ.carrier = k ((γ.restrict Λ.carrierᶜ Λ.measurable.compl).restrict
    B.carrierᶜ B.measurable.compl) - (γ.restrict Λ.carrierᶜ Λ.measurable.compl).count D
  rw [hR, hDCount, ← hγ]
  change γ.count Λ.carrier = γ.count B.carrier - γ.count D
  omega

end
end SineBetaDLR
end
