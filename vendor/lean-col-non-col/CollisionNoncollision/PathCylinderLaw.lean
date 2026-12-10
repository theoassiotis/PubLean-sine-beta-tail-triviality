module

public import CollisionNoncollision.PathSkeleton
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.PiSystem

/-! Finite rational-time cylinder tests determine canonical path laws. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set

noncomputable section

/-- Cylinder with one measurable state constraint at each of finitely many times. -/
def rationalPathCylinder (s : Finset ℚ) (B : ℚ → Set State) : Set Path :=
  {ω | ∀ q ∈ s, rationalPathCoordinates ω q ∈ B q}

theorem measurableSet_rationalPathCylinder (s : Finset ℚ) {B : ℚ → Set State}
    (hB : ∀ q, MeasurableSet (B q)) : MeasurableSet (rationalPathCylinder s B) := by
  have he : rationalPathCylinder s B = ⋂ q : s, (fun ω => rationalPathCoordinates ω q.val) ⁻¹' B q.val := by
    ext ω
    simp [rationalPathCylinder]
  rw [he]
  exact .iInter fun q => measurable_pathEval (rationalTime q.val) (hB q.val)

private def rationalCylinderFamily : Set (Set Path) :=
  {A | ∃ (s : Finset ℚ) (B : ℚ → Set State), (∀ q, MeasurableSet (B q)) ∧ A = rationalPathCylinder s B}

private theorem isPiSystem_rationalCylinderFamily : IsPiSystem rationalCylinderFamily := by
  classical
  rintro A ⟨s, B, hB, rfl⟩ D ⟨t, E, hE, rfl⟩ _
  let F (q : ℚ) := (if q ∈ s then B q else univ) ∩ (if q ∈ t then E q else univ)
  have hF (q : ℚ) : MeasurableSet (F q) := by
    by_cases hqs : q ∈ s <;> by_cases hqt : q ∈ t <;> simp [F, hqs, hqt, hB q, hE q]
  refine ⟨s ∪ t, F, hF, ?_⟩
  ext ω
  constructor
  · rintro ⟨h, k⟩ q _
    by_cases hqs : q ∈ s <;> by_cases hqt : q ∈ t
    · simp [F, hqs, hqt, h q hqs, k q hqt]
    · simp [F, hqs, hqt, h q hqs]
    · simp [F, hqs, hqt, k q hqt]
    · simp [F, hqs, hqt]
  · intro h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have y := (h q (Finset.mem_union_left _ hq)).1
      simpa only [F, hq, ite_true] using y
    · have y := (h q (Finset.mem_union_right _ hq)).2
      simpa only [F, hq, ite_true] using y

private theorem measurableSpace_eq_generate_rationalCylinderFamily :
    (inferInstance : MeasurableSpace Path) = MeasurableSpace.generateFrom rationalCylinderFamily := by
  apply le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA => ?_)
  · rw [measurableSpace_path_eq_rationalCoordinates]
    let : MeasurableSpace Path := MeasurableSpace.generateFrom rationalCylinderFamily
    have hQ (q : ℚ) : Measurable (fun ω => rationalPathCoordinates ω q) := by
      intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{q}, fun _ => A, fun _ => hA, ?_⟩
      ext ω
      simp [rationalPathCylinder]
    exact (measurable_pi_iff.mpr hQ).comap_le
  · obtain ⟨s, B, hB, rfl⟩ := hA
    exact measurableSet_rationalPathCylinder s hB

/-- A cylinder that only constrains the living configurations. -/
def rationalLivingCylinder (l : List ℚ) (B : ℚ → Set Configuration) : Set Path :=
  {ω | ∀ q ∈ l, rationalPathCoordinates ω q ∈ Sum.inl '' B q}

theorem rationalLivingCylinder_nil (B : ℚ → Set Configuration) :
    rationalLivingCylinder [] B = univ := by ext ω; simp [rationalLivingCylinder]

theorem rationalLivingCylinder_cons (q : ℚ) (l : List ℚ) (B : ℚ → Set Configuration) :
    rationalLivingCylinder (q :: l) B =
      (fun ω => rationalPathCoordinates ω q) ⁻¹' (Sum.inl '' B q) ∩ rationalLivingCylinder l B := by
  ext ω
  simp [rationalLivingCylinder]

/-- On laws carried by paths alive at rational times, descending lists of
living cylinder constraints suffice to identify the full path law. -/
theorem pathLaw_eq_of_rationalLivingCylinders {ν ρ : Measure Path}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν : ∀ᵐ ω ∂ν, ∀ q, rationalPathCoordinates ω q ≠ cemetery)
    (hρ : ∀ᵐ ω ∂ρ, ∀ q, rationalPathCoordinates ω q ≠ cemetery)
    (h : ∀ (l : List ℚ), l.Pairwise (fun p q => q ≤ p) →
      ∀ (B : ℚ → Set Configuration), (∀ q, MeasurableSet (B q)) →
        ν (rationalLivingCylinder l B) = ρ (rationalLivingCylinder l B)) :
    ν = ρ := by
  apply ext_of_generate_finite rationalCylinderFamily measurableSpace_eq_generate_rationalCylinderFamily
    isPiSystem_rationalCylinderFamily ?_ (by simp)
  rintro _ ⟨s, B, hB, rfl⟩
  let l := s.sort (fun p q : ℚ => q ≤ p)
  let D (q : ℚ) := Sum.inl ⁻¹' B q
  have hD (q : ℚ) : MeasurableSet (D q) := measurable_inl (hB q)
  have he {ω : Path} (hw : ∀ q, rationalPathCoordinates ω q ≠ cemetery) :
      ω ∈ rationalPathCylinder s B ↔ ω ∈ rationalLivingCylinder l D := by
    have hx (q : ℚ) : rationalPathCoordinates ω q ∈ B q ↔ rationalPathCoordinates ω q ∈ Sum.inl '' D q := by
      cases he : rationalPathCoordinates ω q with
      | inl γ =>
        change Sum.inl γ ∈ B q ↔ Sum.inl γ ∈ Sum.inl '' (Sum.inl ⁻¹' B q)
        exact ⟨fun h => ⟨γ, h, rfl⟩, fun ⟨δ, hd, hh⟩ => Sum.inl_injective hh ▸ hd⟩
      | inr u => cases u; exact (hw q he).elim
    simpa only [rationalPathCylinder, rationalLivingCylinder, l, mem_ofPred_eq, Finset.mem_sort] using
      (forall_congr' fun q => imp_congr_right (fun _ => hx q) :
        (∀ q ∈ s, rationalPathCoordinates ω q ∈ B q) ↔
        ∀ q ∈ s, rationalPathCoordinates ω q ∈ Sum.inl '' D q)
  exact (measure_congr (hν.mono fun _ hw => propext (he hw))).trans
    ((h l (Finset.pairwise_sort _ _) D hD).trans (measure_congr (hρ.mono fun _ hw => propext (he hw))).symm)

end

end CollisionNoncollision

end
