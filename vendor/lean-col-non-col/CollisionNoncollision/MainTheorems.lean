module

public import CollisionNoncollision.ConditionalConclusions
public import CollisionNoncollision.ProperAssociation

/-! Theorems 1.2 and 1.4 of Assiotis–Suzuki, arXiv:2607.22333v1. -/

@[expose] public section

namespace CollisionNoncollision

/-- Theorem 1.2, with its original capacity and q.e. noncollision conclusions. -/
theorem theorem12 : Theorem12 :=
  theorem12_of_proper_association fun _ hcl _ => exists_properlyAssociatedDiffusion_of_closable hcl

/-- Theorem 1.4, including positive mixed hitting and q.e. hitting under irreducibility. -/
theorem theorem14 : Theorem14 :=
  theorem14_of_proper_association fun _ hcl _ => exists_properlyAssociatedDiffusion_of_closable hcl

end CollisionNoncollision

end
