module

public import SineBetaDLR.FiniteConfigurations
public import SineBetaDLR.ConfigurationStandardBorel
public import Mathlib.Data.Finset.Sort

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Strictly increasing real coordinates, with zero-based ranks. -/
abbrev IncreasingTuple (n : ℕ) := {u : Fin n → ℝ // StrictMono u}

private theorem measurableSet_strictMonoTuple (n : ℕ) :
    MeasurableSet {u : Fin n → ℝ | StrictMono u} := by
  simp only [StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _h => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

instance (n : ℕ) : MeasurableSpace (IncreasingTuple n) := inferInstanceAs
  (MeasurableSpace {u : Fin n → ℝ // StrictMono u})

instance (n : ℕ) : StandardBorelSpace (IncreasingTuple n) :=
  (measurableSet_strictMonoTuple n).standardBorel

instance (n : ℕ) : Nonempty (IncreasingTuple n) :=
  ⟨⟨fun i => (i.val : ℝ), fun i j h => by
    change (i.val : ℝ) < (j.val : ℝ)
    exact Nat.cast_lt.mpr h⟩⟩

theorem range_eq_of_ofTuple_eq {n : ℕ} (u v : Fin n → ℝ)
    (he : Configuration.ofTuple u = Configuration.ofTuple v) : range u = range v := by
  have hs (a b : Fin n → ℝ) (hab : Configuration.ofTuple a = Configuration.ofTuple b) :
      range a ⊆ range b := by
    rintro x ⟨i, rfl⟩
    by_contra hx
    have hz : (Configuration.ofTuple b).measure {a i} = 0 := by
      change (∑ j, Measure.dirac (b j)) {a i} = 0
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j _
      have hne : b j ≠ a i := fun h => hx ⟨j, h⟩
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
    have hone : 1 ≤ (Configuration.ofTuple a).measure {a i} := by
      change 1 ≤ (∑ j, Measure.dirac (a j)) {a i}
      rw [Measure.finsetSum_apply]
      exact le_trans (by simp)
        (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i))
    rw [hab, hz] at hone
    simp at hone
  exact Subset.antisymm (hs u v he) (hs v u he.symm)

/-- Forgetting increasing ranks is injective. -/
theorem increasingTuple_ofTuple_injective (n : ℕ) :
    Function.Injective (fun u : IncreasingTuple n => Configuration.ofTuple u.val) := by
  intro u v he
  apply Subtype.ext
  exact (u.property.range_inj_of_wellFoundedLT v.property).mp
    (range_eq_of_ofTuple_eq u.val v.val he)

/-- The finite sorted representation is a measurable embedding. -/
theorem increasingTupleEmbedding (n : ℕ) :
    MeasurableEmbedding (fun u : IncreasingTuple n => Configuration.ofTuple u.val) :=
  ((Configuration.measurable_ofTuple n).comp measurable_subtype_coe).measurableEmbedding
    (increasingTuple_ofTuple_injective n)

/-- Sorted coordinate extraction. Outside the simple `n`-particle sector this
uses the fixed default supplied by the measurable inverse construction. -/
def sortedCoordinates (n : ℕ) (γ : Configuration) : Fin n → ℝ :=
  ((increasingTupleEmbedding n).invFun γ).val

theorem measurable_sortedCoordinates (n : ℕ) : Measurable (sortedCoordinates n) :=
  measurable_subtype_coe.comp (increasingTupleEmbedding n).measurable_invFun

theorem strictMono_sortedCoordinates (n : ℕ) (γ : Configuration) :
    StrictMono (sortedCoordinates n γ) :=
  ((increasingTupleEmbedding n).invFun γ).property

@[simp] theorem sortedCoordinates_ofTuple {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) : sortedCoordinates n (Configuration.ofTuple u) = u := by
  exact congrArg Subtype.val ((increasingTupleEmbedding n).leftInverse_invFun ⟨u, hu⟩)

/-- Every finite simple configuration has a strictly increasing representation. -/
theorem exists_increasingTuple_of_inside (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Configuration.Inside s)
    (hn : γ.measure s = n) (hγ : γ.Simple) :
    ∃ u : IncreasingTuple n, (∀ i, u.val i ∈ s) ∧ Configuration.ofTuple u.val = γ := by
  obtain ⟨X, hXs, hcard, hrepr⟩ :=
    γ.exists_finset_sum_dirac_of_inside hs hi hn hγ
  refine ⟨⟨X.orderEmbOfFin hcard, (X.orderEmbOfFin hcard).strictMono⟩,
    fun i => hXs (X.orderEmbOfFin_mem hcard i), ?_⟩
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (X.orderEmbOfFin hcard i)) = γ.measure
  rw [hrepr]
  exact (X.orderIsoOfFin hcard).sum_comp (fun x : X => Measure.dirac (x : ℝ)) |>.trans
    (by rw [Finset.sum_coe_sort])

/-- The measurable extractor reconstructs the original simple configuration. -/
theorem ofTuple_sortedCoordinates (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Configuration.Inside s)
    (hn : γ.measure s = n) (hγ : γ.Simple) :
    Configuration.ofTuple (sortedCoordinates n γ) = γ := by
  obtain ⟨u, _, hu⟩ := exists_increasingTuple_of_inside γ hs hi hn hγ
  rw [← hu, sortedCoordinates_ofTuple u.val u.property]

theorem sortedCoordinates_mem (γ : Configuration) {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hi : γ ∈ Configuration.Inside s)
    (hn : γ.measure s = n) (hγ : γ.Simple) (i : Fin n) :
    sortedCoordinates n γ i ∈ s := by
  obtain ⟨u, hus, hu⟩ := exists_increasingTuple_of_inside γ hs hi hn hγ
  rw [← hu, sortedCoordinates_ofTuple u.val u.property]
  exact hus i

end
end SineBetaDLR
end
