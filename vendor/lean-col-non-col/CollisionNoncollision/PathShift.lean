module

public import CollisionNoncollision.PolarityReduction

/-! Deterministic shifts of canonical paths and the corresponding hit event. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set

noncomputable section

def pathShift (t : Time) (ω : Path) : Path :=
  ⟨fun s => ω.val (t + s), by
    refine ⟨fun s => ?_, ?_, fun r s hrs => ω.property.2.2 (t + r) (t + s) (add_le_add_right hrs t)⟩
    · exact (ω.property.1 (t + s)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun r hr => add_le_add_right (show s ≤ r from hr) t)
    · exact ω.property.2.1.comp' (continuous_const.add continuous_id).continuousOn (fun _ h => h)⟩

theorem pathShift_apply (t s : Time) (ω : Path) : (pathShift t ω).val s = ω.val (t + s) := rfl

theorem measurable_pathShift (t : Time) : Measurable (pathShift t) := by
  change @Measurable Path Path _ (MeasurableSpace.comap (fun ω : Path => ω.val) inferInstance) (pathShift t)
  rw [measurable_comap_iff]
  exact measurable_pi_iff.mpr fun s => measurable_pathEval (t + s)

theorem pathShift_preimage_hits (A : Set Configuration) (t : Time) :
    pathShift t ⁻¹' hits A = hitsAfterTime A t := by
  ext ω
  constructor
  · intro h
    obtain ⟨s, γ, hγ, hEq⟩ := (mem_hits_iff A _).mp h
    exact ⟨t + s, le_add_of_nonneg_right (by positivity), γ, hγ, hEq.symm⟩
  · rintro ⟨s, hs, γ, hγ, hEq⟩
    apply (mem_hits_iff A _).mpr
    exact ⟨s - t, γ, hγ, by rw [pathShift_apply, add_tsub_cancel_of_le hs, ← hEq]⟩

theorem measurableSet_hitsAfterTime {A : Set Configuration} (hA : MeasurableSet (hits A)) (t : Time) :
    MeasurableSet (hitsAfterTime A t) := by
  rw [← pathShift_preimage_hits]
  exact measurable_pathShift t hA

end

end CollisionNoncollision

end
