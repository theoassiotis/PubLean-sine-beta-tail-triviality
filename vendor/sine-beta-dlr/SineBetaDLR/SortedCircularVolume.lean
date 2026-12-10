module

public import SineBetaDLR.CyclicGapReferenceDensity

@[expose] public section

open Function MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Open increasing chamber for the labelled circular coordinates. -/
def increasingPeriodTuples (n : ℕ) : Set (Fin n → ℝ) :=
  {u | StrictMono u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) n}

theorem measurableSet_increasingPeriodTuples (n : ℕ) : MeasurableSet (increasingPeriodTuples n) := by
  simp only [increasingPeriodTuples, StrictMono, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : i < j => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo)

private def tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  u (σ i)

private theorem measurable_tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (tuplePerm σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

private theorem measurePreserving_tuplePerm {n : ℕ} (ν : Measure ℝ) [SigmaFinite ν]
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (tuplePerm σ) (independentCoordinates n ν) (independentCoordinates n ν) := by
  have h : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm :
      (Fin n → ℝ) → (Fin n → ℝ)) = tuplePerm σ := by
    funext u i
    simpa only [Equiv.symm_apply_apply, tuplePerm] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm u (σ i)
  rw [← h]
  exact measurePreserving_piCongrLeft (fun _ => ν) σ.symm

private theorem ofTuple_tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    Configuration.ofTuple (tuplePerm σ u) = Configuration.ofTuple u := by
  apply Configuration.ext_measure
  exact Equiv.sum_comp σ (fun i => Measure.dirac (u i))

private theorem sortedCoordinates_eq_tuplePerm_of_mem {n : ℕ} {u : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hu : tuplePerm σ u ∈ increasingPeriodTuples n) :
    sortedCoordinates n (Configuration.ofTuple u) = tuplePerm σ u := by
  rw [← ofTuple_tuplePerm σ u]
  exact sortedCoordinates_ofTuple _ hu.1

private theorem pairwiseDisjoint_permuted_increasingPeriodTuples (n : ℕ) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin n) => (tuplePerm σ) ⁻¹' increasingPeriodTuples n) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro u hσ hτ
  have hEq := (sortedCoordinates_eq_tuplePerm_of_mem hσ).symm.trans
    (sortedCoordinates_eq_tuplePerm_of_mem hτ)
  have hu : Injective u := by
    intro a b hab
    have hh : tuplePerm σ u (σ.symm a) = tuplePerm σ u (σ.symm b) := by simpa [tuplePerm]
    exact σ.symm.injective ((show StrictMono (tuplePerm σ u) from hσ.1).injective hh)
  apply hστ
  apply Equiv.ext
  intro i
  exact hu (congrFun hEq i)

private theorem ae_mem_permuted_increasingPeriodTuples (n : ℕ) (hn : 0 < n) :
    ∀ᵐ u ∂independentCoordinates n (uniformOn (Ico 0 (n : ℝ))),
      u ∈ ⋃ σ : Equiv.Perm (Fin n), (tuplePerm σ) ⁻¹' increasingPeriodTuples n := by
  filter_upwards [ae_circularReference_tuple_good n hn] with u hu
  let γ := Configuration.ofTuple u
  let v := sortedCoordinates n γ
  obtain ⟨hi, hN⟩ := ofTuple_mem_fibre u hu.2
  have hS := ofTuple_simple_of_injective u hu.1
  have hrepr := ofTuple_sortedCoordinates γ measurableSet_Ioo hi hN hS
  have hv : StrictMono v := strictMono_sortedCoordinates n γ
  obtain ⟨e, he⟩ := exists_equiv_of_ofTuple_eq u v hu.1 hv.injective hrepr.symm
  refine mem_iUnion.mpr ⟨e, ?_⟩
  have he' : tuplePerm e u = v := funext he
  change tuplePerm e u ∈ increasingPeriodTuples n
  rw [he']
  exact ⟨hv, sortedCoordinates_mem γ measurableSet_Ioo hi hN hS⟩

/-- Sorting the diffuse labelled circular reference restricts it to the
increasing chamber with the common multiplicity of its permutation sectors. -/
theorem map_sortedCoordinates_binomial_uncenteredCircular (n : ℕ) (hn : 0 < n) :
    (binomial (uncenteredCircularWindow n hn) n).map (sortedCoordinates n) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) •
        (independentCoordinates n (uniformOn (Ico 0 (n : ℝ)))).restrict (increasingPeriodTuples n) := by
  let ν := uniformOn (Ico 0 (n : ℝ))
  let μ := independentCoordinates n ν
  let R := increasingPeriodTuples n
  let Rσ := fun σ : Equiv.Perm (Fin n) => (tuplePerm σ) ⁻¹' R
  let sort := sortedCoordinates n ∘ @Configuration.ofTuple n
  let : IsProbabilityMeasure ν := uniformOn_probability (uncenteredCircularWindow n hn)
  have hsort : Measurable sort :=
    (measurable_sortedCoordinates n).comp (Configuration.measurable_ofTuple n)
  have hR : MeasurableSet R := measurableSet_increasingPeriodTuples n
  have hμ : μ = ∑ σ : Equiv.Perm (Fin n), μ.restrict (Rσ σ) := by
    have hae : ∀ᵐ u ∂μ, u ∈ ⋃ σ, Rσ σ := ae_mem_permuted_increasingPeriodTuples n hn
    calc
      μ = μ.restrict (⋃ σ, Rσ σ) := (Measure.restrict_eq_self_of_ae_mem hae).symm
      _ = _ := by
        rw [Measure.restrict_iUnion (pairwiseDisjoint_permuted_increasingPeriodTuples n)
          (fun σ => (measurable_tuplePerm σ) hR), Measure.sum_fintype]
  have hbranch (σ : Equiv.Perm (Fin n)) : (μ.restrict (Rσ σ)).map sort = μ.restrict R := by
    have he : sort =ᵐ[μ.restrict (Rσ σ)] tuplePerm σ := by
      filter_upwards [ae_restrict_mem ((measurable_tuplePerm σ) hR)] with u hu
      exact sortedCoordinates_eq_tuplePerm_of_mem hu
    rw [Measure.map_congr he, ← Measure.restrict_map (measurable_tuplePerm σ) hR,
      (measurePreserving_tuplePerm ν σ).map_eq]
  rw [binomial, Measure.map_map (measurable_sortedCoordinates n) (Configuration.measurable_ofTuple n)]
  change μ.map sort = _
  conv_lhs => rw [hμ]
  rw [Measure.map_finset_sum hsort.aemeasurable]
  simp_rw [hbranch, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]


/-- Before sorting, the independent circular reference has constant density
on the box in product Lebesgue coordinates. -/
theorem independentCoordinates_uniform_circle (n : ℕ) (hn : 0 < n) :
    independentCoordinates n (uniformOn (Ico 0 (n : ℝ))) =
      ((volume (Ico 0 (n : ℝ)))⁻¹ ^ n) •
        (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ => Ico 0 (n : ℝ)) := by
  let : IsProbabilityMeasure (uniformOn (Ico 0 (n : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow n hn)
  unfold independentCoordinates
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (.univ_pi hs),
    ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sorted chamber has constant density relative to product Lebesgue
measure, with the exact multiplicity of the discarded labels. -/
theorem map_sortedCoordinates_binomial_uncenteredCircular_volume (n : ℕ) (hn : 0 < n) :
    (binomial (uncenteredCircularWindow n hn) n).map (sortedCoordinates n) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) *
        (volume (Ico 0 (n : ℝ)))⁻¹ ^ n) •
        (volume : Measure (Fin n → ℝ)).restrict (increasingPeriodTuples n) := by
  rw [map_sortedCoordinates_binomial_uncenteredCircular, independentCoordinates_uniform_circle n hn,
    Measure.restrict_smul, Measure.restrict_restrict (measurableSet_increasingPeriodTuples n)]
  have hsubset : increasingPeriodTuples n ⊆ univ.pi fun _ : Fin n => Ico 0 (n : ℝ) := by
    intro u hu
    exact mem_univ_pi.mpr fun i => ⟨(hu.2 i).1.le, (hu.2 i).2⟩
  rw [inter_eq_left.mpr hsubset, smul_smul]

end
end SineBetaDLR
end
