module

public import SineBetaDLR.Configuration
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR.Configuration
noncomputable section

/-- Integer-valued local mass forces every point of the topological support to
carry at least one particle. -/
theorem one_le_measure_singleton_of_mem_support (γ : Configuration) {x : ℝ}
    (hx : x ∈ γ.measure.support) : 1 ≤ γ.measure {x} := by
  have hlim := tendsto_measure_biInter_gt (μ := γ.measure) (a := (0 : ℝ))
    (s := fun r => Metric.closedBall x r)
    (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ _ hij => Metric.closedBall_subset_closedBall hij)
    (by
      obtain ⟨n, hn⟩ := γ.naturalMass (Metric.closedBall x 1)
        measurableSet_closedBall Metric.isBounded_closedBall
      exact ⟨1, zero_lt_one, by simp [hn]⟩)
  have heq : (⋂ r > (0 : ℝ), Metric.closedBall x r) = {x} := by
    rw [Metric.biInter_gt_closedBall, Metric.closedBall_zero]
  rw [heq] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨n, hn⟩ := γ.naturalMass (Metric.closedBall x r)
    measurableSet_closedBall Metric.isBounded_closedBall
  have hpos : 0 < γ.measure (Metric.closedBall x r) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.closedBall_mem_nhds x hr)
  change 1 ≤ γ.measure (Metric.closedBall x r)
  rw [hn] at hpos ⊢
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hpos))

/-- A configuration carried by a measurable set of finite natural mass has
finite support. Simplicity is not needed. -/
theorem finite_support_of_inside (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Inside s) (hn : γ.measure s = n) :
    γ.measure.support.Finite := by
  have hu : γ.measure univ = n := by
    rw [← measure_add_measure_compl hs, show γ.measure sᶜ = 0 from hi, add_zero, hn]
  by_contra hf
  obtain ⟨X, hX, hc⟩ := Set.Infinite.exists_subset_card_eq hf (n + 1)
  have hle : (X.card : ℝ≥0∞) ≤ γ.measure (X : Set ℝ) := by
    rw [← sum_measure_singleton]
    simpa using Finset.sum_le_sum (fun x hx => γ.one_le_measure_singleton_of_mem_support (hX hx))
  have hbound := hle.trans (measure_mono (subset_univ _))
  rw [hu, hc] at hbound
  have : n + 1 ≤ n := by exact_mod_cast hbound
  omega

/-- The support of a carried configuration is contained in the carrying set,
even when that set is not closed. -/
theorem support_subset_of_inside (γ : Configuration) {s : Set ℝ}
    (hi : γ ∈ Inside s) : γ.measure.support ⊆ s := by
  intro x hx
  by_contra hxs
  have hz : γ.measure {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hxs) hi
  have hone := γ.one_le_measure_singleton_of_mem_support hx
  simp [hz] at hone

/-- A multiplicity-aware finite representation. The coefficients are the natural
singleton masses of the configuration. -/
theorem exists_finset_sum_smul_dirac_of_inside (γ : Configuration)
    {s : Set ℝ} {n : ℕ} (hs : MeasurableSet s)
    (hi : γ ∈ Inside s) (hn : γ.measure s = n) :
    ∃ X : Finset ℝ, (↑X : Set ℝ) ⊆ s ∧
      (∀ x ∈ X, ∃ k : ℕ, 0 < k ∧ γ.measure {x} = k) ∧
      γ.measure = ∑ x ∈ X, γ.measure {x} • Measure.dirac x := by
  classical
  let hf := γ.finite_support_of_inside hs hi hn
  refine ⟨hf.toFinset, ?_, ?_, ?_⟩
  · simpa using γ.support_subset_of_inside hi
  · intro x hx
    obtain ⟨k, hk⟩ := γ.naturalMass {x} (measurableSet_singleton x)
      (Bornology.isBounded_singleton)
    refine ⟨k, ?_, hk⟩
    have hone := γ.one_le_measure_singleton_of_mem_support (hf.mem_toFinset.mp hx)
    rw [hk] at hone
    exact_mod_cast hone
  · apply Measure.ae_mem_finset_iff.mp
    simpa using (Measure.support_mem_ae (μ := γ.measure))

/-- A simple configuration of mass `n` carried by `s` consists of exactly `n`
distinct points of `s`. -/
theorem exists_finset_sum_dirac_of_inside (γ : Configuration)
    {s : Set ℝ} {n : ℕ} (hs : MeasurableSet s)
    (hi : γ ∈ Inside s) (hn : γ.measure s = n) (hγ : γ.Simple) :
    ∃ X : Finset ℝ, (↑X : Set ℝ) ⊆ s ∧ X.card = n ∧
      γ.measure = ∑ x ∈ X, Measure.dirac x := by
  classical
  obtain ⟨X, hXs, hXnat, hX⟩ := γ.exists_finset_sum_smul_dirac_of_inside hs hi hn
  have hone : ∀ x ∈ X, γ.measure {x} = 1 := by
    intro x hx
    obtain ⟨k, hkpos, hk⟩ := hXnat x hx
    apply le_antisymm (hγ x)
    rw [hk]
    exact_mod_cast hkpos
  have hrepr : γ.measure = ∑ x ∈ X, Measure.dirac x := by
    rw [hX]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hone x hx, one_smul]
  refine ⟨X, hXs, ?_, hrepr⟩
  have hu : γ.measure univ = n := by
    rw [← measure_add_measure_compl hs, show γ.measure sᶜ = 0 from hi, add_zero, hn]
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) hrepr
  simp only [Measure.finsetSum_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, nsmul_eq_mul, mul_one] at hmass
  rw [hu] at hmass
  exact_mod_cast hmass.symm

/-- The labelled version of the finite representation, with distinct labels. -/
theorem exists_injective_tuple_of_inside (γ : Configuration)
    {s : Set ℝ} {n : ℕ} (hs : MeasurableSet s)
    (hi : γ ∈ Inside s) (hn : γ.measure s = n) (hγ : γ.Simple) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧ (∀ i, x i ∈ s) ∧
      γ.measure = (ofTuple x).measure := by
  classical
  obtain ⟨X, hXs, hc, hX⟩ := γ.exists_finset_sum_dirac_of_inside hs hi hn hγ
  let e : X ≃ Fin n := X.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i : ℝ), Subtype.val_injective.comp e.symm.injective,
    fun i => hXs (e.symm i).property, ?_⟩
  calc
    γ.measure = ∑ x : X, Measure.dirac (x : ℝ) := by
      rw [Finset.sum_coe_sort]
      exact hX
    _ = ∑ i : Fin n, Measure.dirac (e.symm i : ℝ) :=
      (e.symm.sum_comp (fun x : X => Measure.dirac (x : ℝ))).symm
    _ = (ofTuple (fun i => (e.symm i : ℝ))).measure := rfl

end
end SineBetaDLR.Configuration

end
