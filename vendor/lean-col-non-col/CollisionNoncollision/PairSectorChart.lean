module

public import CollisionNoncollision.SectorEnergy

/-! Separating the first two labels in the finite-volume sector of §3.1. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set

noncomputable section

/-- Split off the two labels involved in the collision, leaving all other labels
in their original order. -/
def pairSectorEquiv (k : ℕ) : Tuple (k + 2) ≃ᵐ Tuple 2 × Tuple k :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.finTwoArrow.symm.prodCongr (MeasurableEquiv.refl (Tuple k)))))

@[simp] theorem pairSectorEquiv_symm_apply {k : ℕ} (q : Tuple 2) (z : Tuple k) :
    (pairSectorEquiv k).symm (q, z) = pairWithRemainder (q 0) (q 1) z := by
  change @Fin.insertNth (k + 1) (fun _ => ℝ) 0 (q 0)
    (@Fin.insertNth k (fun _ => ℝ) 0 (q 1) z) = _
  simp only [Fin.insertNth_zero', pairWithRemainder]

theorem measurePreserving_pairSectorEquiv (k : ℕ) : MeasurePreserving (pairSectorEquiv k) := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have h₁ : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e₁) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    change Measure.map (Prod.map id e₁) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map _ _ measurable_id e₁.measurable, Measure.map_id,
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).map_eq]
  let e₂ : (ℝ × ℝ) ≃ᵐ Tuple 2 := MeasurableEquiv.finTwoArrow.symm
  have h₂ : MeasurePreserving (e₂.prodCongr (MeasurableEquiv.refl (Tuple k))) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    change Measure.map (Prod.map e₂ id) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map _ _ e₂.measurable measurable_id, Measure.map_id,
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow).map_eq]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).trans
    (h₁.trans ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Tuple k)).symm
      MeasurableEquiv.prodAssoc |>.trans h₂))

theorem pairWithRemainder_mem_windowTuples {k : ℕ} {r : ℝ} {q : Tuple 2} {z : Tuple k} :
    pairWithRemainder (q 0) (q 1) z ∈ windowTuples r (k + 2) ↔
      q ∈ windowTuples r 2 ∧ z ∈ windowTuples r k := by
  simp only [windowTuples, mem_univ_pi]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [pairWithRemainder, Fin.cons_zero, Fin.cons_succ]
  tauto

theorem map_pairSectorEquiv_windowVolume (r : ℝ) (k : ℕ) :
    (windowVolume r (k + 2)).map (pairSectorEquiv k) =
      (windowVolume r 2).prod (windowVolume r k) := by
  have hset : (pairSectorEquiv k) '' windowTuples r (k + 2) =
      windowTuples r 2 ×ˢ windowTuples r k := by
    change (pairSectorEquiv k).toEquiv '' windowTuples r (k + 2) = _
    ext p
    rw [(pairSectorEquiv k).toEquiv.image_eq_preimage_symm]
    change (pairSectorEquiv k).symm (p.1, p.2) ∈ windowTuples r (k + 2) ↔ _
    rw [pairSectorEquiv_symm_apply, pairWithRemainder_mem_windowTuples]
    rfl
  have hrestrict := (pairSectorEquiv k).restrict_map (volume : Measure (Tuple (k + 2)))
    ((pairSectorEquiv k) '' windowTuples r (k + 2))
  rw [preimage_image_eq _ (pairSectorEquiv k).injective] at hrestrict
  rw [windowVolume, ← hrestrict, (measurePreserving_pairSectorEquiv k).map_eq, hset]
  exact (Measure.prod_restrict (μ := (volume : Measure (Tuple 2)))
    (ν := (volume : Measure (Tuple k))) (windowTuples r 2) (windowTuples r k)).symm

def pairRemainderEquiv (k : ℕ) : Configuration × Tuple (k + 2) ≃ᵐ
    (Configuration × Tuple k) × Tuple 2 :=
  ((MeasurableEquiv.refl Configuration).prodCongr
    ((pairSectorEquiv k).trans MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm

@[simp] theorem pairRemainderEquiv_symm_apply {k : ℕ} (η : Configuration) (z : Tuple k)
    (q : Tuple 2) : (pairRemainderEquiv k).symm ((η, z), q) =
      (η, pairWithRemainder (q 0) (q 1) z) := by
  change (η, (pairSectorEquiv k).symm (q, z)) = _
  rw [pairSectorEquiv_symm_apply]

theorem map_pairRemainderEquiv_prod (ν : Measure Configuration) (r : ℝ) (k : ℕ) :
    (ν.prod (windowVolume r (k + 2))).map (pairRemainderEquiv k) =
      (ν.prod (windowVolume r k)).prod (windowVolume r 2) := by
  let (n : ℕ) : SigmaFinite (windowVolume r n) := by
    unfold windowVolume
    infer_instance
  let e : Tuple (k + 2) ≃ᵐ Tuple k × Tuple 2 :=
    (pairSectorEquiv k).trans MeasurableEquiv.prodComm
  have he : (windowVolume r (k + 2)).map e = (windowVolume r k).prod (windowVolume r 2) := by
    change (windowVolume r (k + 2)).map (Prod.swap ∘ pairSectorEquiv k) = _
    rw [← Measure.map_map measurable_swap (pairSectorEquiv k).measurable,
      map_pairSectorEquiv_windowVolume, Measure.prod_swap]
  change (ν.prod (windowVolume r (k + 2))).map
      ((MeasurableEquiv.prodAssoc.symm : (Configuration × Tuple k × Tuple 2) ≃ᵐ _)
        ∘ Prod.map id e) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap e.measurable),
    ← Measure.map_prod_map _ _ measurable_id e.measurable, Measure.map_id, he]
  exact ((measurePreserving_prodAssoc ν (windowVolume r k) (windowVolume r 2)).symm
    MeasurableEquiv.prodAssoc).map_eq

end

end CollisionNoncollision

end
