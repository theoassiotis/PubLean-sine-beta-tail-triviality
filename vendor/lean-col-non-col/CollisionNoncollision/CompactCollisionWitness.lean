module

public import CollisionNoncollision.Disintegration
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! The compact collision witness and its open tube in (3.3), using the vague
topology and the compact sets of exterior and remaining coordinates. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

/-- Finite Borel measures on the configuration space are compact-inner-regular.
Transport inner regularity from the countable product of real coordinate spaces. -/
theorem innerRegular_configuration (μ : Measure Configuration) [IsFiniteMeasure μ] :
    μ.InnerRegular := by
  let e := SineBetaDLR.Configuration.countCoordinates
  let _ : T2Space Configuration := SineBetaDLR.Configuration.vague_t2Space
  have hi : IsInducing e :=
    ⟨SineBetaDLR.Configuration.vagueTopology_eq_induced_countCoordinates⟩
  have hm := hi.continuous.measurable.measurableEmbedding hi.injective
  let ν := μ.map e
  have hν : ν.InnerRegular := by
    unfold ν
    infer_instance
  rw [← hm.comap_map μ]
  exact ⟨hν.innerRegular.comap hm (fun _ hU => hm.measurableSet_image' hU)
    (fun _ hKrange hK => hi.isCompact_preimage' hK hKrange)⟩

theorem exists_compact_exterior_positive {μ : Law} {r : ℝ} {G : Set Configuration}
    (hG : MeasurableSet G) (hpos : 0 < exteriorLaw μ r G) :
    ∃ G₀ ⊆ G, IsCompact G₀ ∧ 0 < exteriorLaw μ r G₀ := by
  let : IsFiniteMeasure (exteriorLaw μ r) := by
    unfold exteriorLaw
    infer_instance
  let : (exteriorLaw μ r).InnerRegular := innerRegular_configuration _
  exact hG.exists_lt_isCompact hpos

private theorem continuous_pairWithRemainder (k : ℕ) :
    Continuous (fun p : Tuple 2 × Tuple k => pairWithRemainder (p.1 0) (p.1 1) p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun p : Tuple 2 × Tuple k => p.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · refine Fin.cases ?_ (fun l => ?_) j
    · change Continuous (fun p : Tuple 2 × Tuple k => p.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply l).comp continuous_snd

@[no_expose] def glueCollisionChart {k : ℕ} (p : (Configuration × Tuple k) × Tuple 2) :
    Configuration :=
  p.1.1.add (SineBetaDLR.Configuration.ofTuple (pairWithRemainder (p.2 0) (p.2 1) p.1.2))

theorem glueCollisionChart_apply {k : ℕ} (η : Configuration) (z : Tuple k) (q : Tuple 2) :
    glueCollisionChart ((η, z), q) =
      η.add (SineBetaDLR.Configuration.ofTuple (pairWithRemainder (q 0) (q 1) z)) := by
  unfold glueCollisionChart
  rfl

theorem continuous_glueCollisionChart (k : ℕ) :
    Continuous (glueCollisionChart (k := k)) :=
  continuous_configurationAdd.comp ((continuous_fst.comp continuous_fst).prodMk
    ((SineBetaDLR.Configuration.continuous_ofTuple (n := k + 2)).comp
      ((continuous_pairWithRemainder k).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))

@[no_expose] def compactCollisionWitness {k : ℕ} (G : Set Configuration)
    (L : Set ℝ) (K : Set (Tuple k)) : Set Configuration :=
  glueCollisionChart '' ((G ×ˢ K) ×ˢ ((fun x => pairTuple x x) '' L))

private theorem continuous_pairTupleDiag : Continuous (fun x => pairTuple x x) := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_id

theorem isCompact_compactCollisionWitness {k : ℕ} {G : Set Configuration}
    {L : Set ℝ} {K : Set (Tuple k)} (hG : IsCompact G) (hL : IsCompact L) (hK : IsCompact K) :
    IsCompact (compactCollisionWitness G L K) :=
  ((hG.prod hK).prod (hL.image continuous_pairTupleDiag)).image (continuous_glueCollisionChart k)

theorem compactCollisionWitness_subset_collision {k : ℕ} (G : Set Configuration)
    (L : Set ℝ) (K : Set (Tuple k)) : compactCollisionWitness G L K ⊆ collision := by
  rintro _ ⟨⟨⟨η, z⟩, q⟩, hq, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hq.2
  refine ⟨x, ?_⟩
  change 2 ≤ (η.measure + ∑ i, Measure.dirac (pairWithRemainder x x z i)) {x}
  rw [Measure.add_apply, Measure.finsetSum_apply]
  simp only [Fin.sum_univ_succ, pairWithRemainder, Fin.cons_zero, Fin.cons_succ,
    Measure.dirac_apply_of_mem (mem_singleton _)]
  calc
    2 = (1 : ℝ≥0∞) + 1 := by norm_num
    _ ≤ 1 + (1 + ∑ i, (Measure.dirac (z i)) {x}) := add_le_add_right (le_add_right le_rfl) _
    _ ≤ _ := le_add_left le_rfl

/-- Every open neighborhood of the compact witness contains a tube uniform in
both the exterior and the remaining coordinates. -/
theorem exists_compactCollisionWitness_tube {k : ℕ} {G : Set Configuration}
    {L : Set ℝ} {K : Set (Tuple k)} {O : Set Configuration} (hG : IsCompact G)
    (hL : IsCompact L) (hK : IsCompact K) (hO : IsOpen O)
    (hsub : compactCollisionWitness G L K ⊆ O) :
    ∃ W : Set (Tuple 2), IsOpen W ∧ (fun x => pairTuple x x) '' L ⊆ W ∧
      MapsTo glueCollisionChart ((G ×ˢ K) ×ˢ W) O := by
  obtain ⟨U, W, _, hW, hU, hdiag, hmaps⟩ := generalized_tube_lemma (hG.prod hK)
    (hL.image continuous_pairTupleDiag) (hO.preimage (continuous_glueCollisionChart k))
    (image_subset_iff.mp hsub)
  exact ⟨W, hW, hdiag, (prod_mono hU Subset.rfl).trans hmaps⟩

end

end CollisionNoncollision

end
