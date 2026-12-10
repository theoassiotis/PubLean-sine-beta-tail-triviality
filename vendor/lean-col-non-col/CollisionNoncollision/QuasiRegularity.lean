module

public import CollisionNoncollision.CompactNest
public import CollisionNoncollision.SeparatingCore

                                                                      
                                            

@[expose] public section

namespace CollisionNoncollision

open Set

                                                                     
                                                                      
                                                             
theorem quasiRegular_of_closable {μ : Law} (hcl : Closable μ) : QuasiRegular μ := by
  obtain ⟨F, hF, hK⟩ := exists_compact_nest_of_closable hcl
  obtain ⟨g, hg, hsep⟩ := exists_countable_continuous_core_separating μ
  refine ⟨⟨F, hF, hK⟩, formDense_hasQuasiContinuousVersion hcl,
    (fun n => (g n).val), ∅, ?_, ⟨F, hF, empty_subset _⟩, ?_⟩
  · intro n
    exact ⟨⟨_, hasClosedEnergy_of_isCore (g n).property⟩, quasiContinuous_of_continuous (hg n)⟩
  · intro x _ y _ hxy
    exact hsep x y hxy

end CollisionNoncollision

end
