module

public import CollisionNoncollision.CanonicalSectorNormalization
public import CollisionNoncollision.PairSectorChart
public import CollisionNoncollision.RigidPositiveSector
public import CollisionNoncollision.SubcriticalDensityBounds

/-! Assembly of the conditional-density inputs for the subcritical branch of §4. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Unit intensity and rigidity choose the positive-mass sector. The supplied
canonical labelled densities and their factors then give Assumption 1.3. -/
theorem assumption13_of_rigid_canonical_factors {μ : Law} (hI : SineBetaDLR.UnitIntensity μ)
    (hR : SineBetaDLR.NumberRigid μ) {β r a b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : 1 < 2 * r) (hab : a < b)
    (hleft : -r < a) (hright : b < r)
    (q : SectorDensities)
    (hq : ∀ s : ℝ, 0 < s → ∀ n : ℕ, Measurable (q s n) ∧
      ∀ᵐ η ∂exteriorLaw μ s,
        Symmetric (fun x => q s n (η, x)) ∧
        ContinuousOn (fun x => q s n (η, x)) (univ.pi (fun _ : Fin n => Icc (-s) s)) ∧
        (insideGivenOutside μ s η).restrict (insideSector s n) =
          (((windowVolume s n).withDensity (fun x => (q s n (η, x) : ℝ≥0∞))).map
            SineBetaDLR.Configuration.ofTuple))
    (hfactor : ∀ k : ℕ, ∃ H : Configuration × Tuple (k + 2) → ℝ, Measurable H ∧
      ∀ᵐ η ∂exteriorLaw μ r,
        (∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ ∈ insideSector r (k + 2)) →
        ContinuousOn (fun x => H (η, x)) (univ.pi (fun _ : Fin (k + 2) => Icc (-r) r)) ∧
        (∀ x ∈ univ.pi (fun _ : Fin (k + 2) => Icc (-r) r), 0 < H (η, x)) ∧
        ∀ x ∈ univ.pi (fun _ : Fin (k + 2) => Icc (-r) r),
          (q r (k + 2) (η, x) : ℝ) = labelledVandermonde β x * H (η, x)) :
    Assumption13 μ := by
  let p : SectorDensities := fun s n x => (n.factorial : ℝ≥0) * q s n x
  refine ⟨p, fun s hs n => isSectorDensity_factorial_of_canonical (hq s hs n).1 (hq s hs n).2, ?_⟩
  obtain ⟨k, G, hG, hGout, hGpos, hGcount⟩ := exists_positive_rigid_collision_sector hI hR hr
  obtain ⟨H, hHm, hH⟩ := hfactor k
  have hK := (separatedLabelledBox_properties (hleft.trans hab) hright k).2.2.1
  have hbox : collisionLabelledBox a b (separatedLabelledBox b r k) ⊆
      univ.pi (fun _ : Fin (k + 2) => Icc (-r) r) := by
    rintro _ ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
    have hqwin : pairTuple x y ∈ windowTuples r 2 := by
      intro i _
      fin_cases i
      · exact ⟨hleft.trans_le hx.1, hx.2.trans_lt hright⟩
      · exact ⟨hleft.trans_le hy.1, hy.2.trans_lt hright⟩
    have hwin : pairWithRemainder x y z ∈ windowTuples r (k + 2) :=
      pairWithRemainder_mem_windowTuples.mpr ⟨hqwin, hK hz⟩
    exact fun i hi => ⟨(hwin i hi).1.le, (hwin i hi).2.le⟩
  apply localCollisionLowerBound_of_separated_factor μ p k (by linarith) hab hleft hright
    hβ0 hβ1 hG hGout hGpos H hHm
  filter_upwards [ae_restrict_of_ae (s := G) hH, hGcount] with η hη hcount
  obtain ⟨hcont, hpos, heq⟩ := hη hcount
  refine ⟨hcont.mono hbox, fun x hx => hpos x (hbox hx), fun x hx => ?_⟩
  simp only [p, NNReal.coe_mul, NNReal.coe_natCast, heq x (hbox hx), mul_assoc]

end

end CollisionNoncollision

end
