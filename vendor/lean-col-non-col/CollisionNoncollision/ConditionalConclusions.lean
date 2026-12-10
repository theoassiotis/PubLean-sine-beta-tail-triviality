module

public import CollisionNoncollision.CriticalPairEnergy
public import CollisionNoncollision.AssociatedPathUniqueness
public import CollisionNoncollision.GlobalNoncollision
public import CollisionNoncollision.HittingMeasurable
public import CollisionNoncollision.OpenPenaltyMassRepresentation
public import CollisionNoncollision.PathRestart
public import CollisionNoncollision.PositiveCollisionCapacity
public import CollisionNoncollision.RecurrentHit
public import CollisionNoncollision.SectorClosability

/-! Assembly of Theorems 1.2, 1.4 and 1.5 with the external Dirichlet-form
and Sineβ inputs visible as arguments. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem mixedHitProbability_collision_eq_zero_of_qe {μ : Law}
    (X : ProperlyAssociatedDiffusion μ)
    (h : QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0)) :
    mixedHitProbability X collision = 0 := by
  rw [mixedHitProbability_collision_eq_lintegral]
  exact (lintegral_congr_ae (ae_of_quasiEverywhere h)).trans (by simp)

theorem theorem12_of_capacity_and_association
    (hSubadd : ∀ μ : Law, Closable μ → ∀ A : ℕ → Set Configuration,
      capacity μ (⋃ n, A n) ≤ ∑' n, capacity μ (A n))
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0)) :
    Theorem12 := by
  intro μ hμ
  have hcl : Closable μ := hμ.1
  have hzero := collision_capacity_zero_of_countable_subadditivity hμ (hSubadd μ hcl)
  exact ⟨hzero, fun hQr => ⟨hAssoc μ hcl hQr, fun X => hPolar μ hcl hQr X hzero⟩⟩

theorem theorem12_of_association_and_polarity
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0)) :
    Theorem12 := by
  intro μ hμ
  have hzero := collision_capacity_eq_zero hμ
  exact ⟨hzero, fun hQr => ⟨hAssoc μ hμ.1 hQr, fun X => hPolar μ hμ.1 hQr X hzero⟩⟩

private theorem hitProbability_eq_const_of_version {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) (A : Set Configuration) (c : ℝ≥0∞)
    (h : QuasiEverywhere μ (fun θ => hitProbability X A θ = c)) :
    QuasiEverywhere μ (fun θ => hitProbability Y A θ = c) := by
  refine (QuasiEverywhere.and hcl (quasiEverywhere_hitProbability_eq_of_same_form hcl Y X A) h).mono ?_
  exact fun _ hθ => hθ.1.trans hθ.2

                                                                         
                                                                                  
theorem theorem12_of_one_associated_diffusion
    (hSelect : ∀ μ : Law, Closable μ → QuasiRegular μ → capacity μ collision = 0 →
      ∃ X : ProperlyAssociatedDiffusion μ, QuasiEverywhere μ (fun θ => hitProbability X collision θ = 0)) :
    Theorem12 := by
  intro μ hμ
  have hz := collision_capacity_eq_zero hμ
  refine ⟨hz, fun hQr => ?_⟩
  obtain ⟨X, hX⟩ := hSelect μ hμ.1 hQr hz
  exact ⟨⟨X⟩, fun Y => hitProbability_eq_const_of_version hμ.1 X Y collision 0 hX⟩

                                                                        
                                                
theorem theorem12_of_association_and_open_equilibrium
    (hSelect : ∀ μ : Law, Closable μ → QuasiRegular μ →
      ∃ X : ProperlyAssociatedDiffusion μ, OpenEquilibriumIdentity X) : Theorem12 :=
  theorem12_of_one_associated_diffusion fun μ hcl hQr hcap => by
    obtain ⟨X, hEq⟩ := hSelect μ hcl hQr
    exact ⟨X, quasiEverywhere_collision_polar_of_open_equilibrium hcl X hEq hcap⟩

theorem theorem12_of_proper_association
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ)) :
    Theorem12 :=
  theorem12_of_association_and_open_equilibrium fun μ hcl hQr => by
    obtain ⟨X⟩ := hAssoc μ hcl hQr
    exact ⟨X, openEquilibriumIdentity_of_properAssociation hcl X⟩

theorem theorem14_of_closability_and_hitting
    (hClose : ∀ (μ : Law) (p : SectorDensities), SectorRegularity μ p → Closable μ)
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision)
    (hRecurrentHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      ClosedDomain μ (fun _ => 1) → closedEnergy μ (fun _ => 1) = 0 →
      Irreducible μ → 0 < capacity μ collision →
      QuasiEverywhere μ (fun γ => hitProbability X collision γ = 1)) : Theorem14 := by
  intro μ hμ
  have hpos := collision_capacity_pos_of_assumption13 hμ
  obtain ⟨p, hregular, _⟩ := hμ
  have hcl := hClose μ p hregular
  exact ⟨hcl, hpos, fun hQr => ⟨hAssoc μ hcl hQr, fun X =>
    ⟨hHit μ hcl hQr X hpos, fun hIrr =>
      hRecurrentHit μ hcl hQr X (closedDomain_const μ 1) (closedEnergy_const μ 1) hIrr hpos⟩⟩⟩

theorem theorem14_of_association_and_hitting
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision)
    (hRecurrentHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      ClosedDomain μ (fun _ => 1) → closedEnergy μ (fun _ => 1) = 0 →
      Irreducible μ → 0 < capacity μ collision →
      QuasiEverywhere μ (fun γ => hitProbability X collision γ = 1)) : Theorem14 :=
  theorem14_of_closability_and_hitting (fun _ _ => closable_of_sectorRegularity)
    hAssoc hHit hRecurrentHit

/-- Theorem 1.4 transfers positive mixed hitting and q.e. recurrent hitting
from a selected associated version to all associated path laws. -/
theorem theorem14_of_one_associated_diffusion
    (hSelect : ∀ μ : Law, Closable μ → QuasiRegular μ → 0 < capacity μ collision →
      ∃ X : ProperlyAssociatedDiffusion μ, 0 < mixedHitProbability X collision ∧
        (ClosedDomain μ (fun _ => 1) → closedEnergy μ (fun _ => 1) = 0 →
          Irreducible μ → QuasiEverywhere μ (fun θ => hitProbability X collision θ = 1))) :
    Theorem14 := by
  intro μ hμ
  have hp := collision_capacity_pos_of_assumption13 hμ
  obtain ⟨_, hreg, _⟩ := hμ
  have hcl := closable_of_sectorRegularity hreg
  refine ⟨hcl, hp, fun hQr => ?_⟩
  obtain ⟨X, hX₁, hX₂⟩ := hSelect μ hcl hQr hp
  refine ⟨⟨X⟩, fun Y => ⟨?_, fun hIr => ?_⟩⟩
  · simpa only [mixedHitProbability_eq_of_same_form hcl X Y collision] using hX₁
  · exact hitProbability_eq_const_of_version hcl X Y collision 1
      (hX₂ (closedDomain_const μ 1) (closedEnergy_const μ 1) hIr)

/-- Keep just association, open-target equilibrium, and the irreducible
probability-one implication as inputs for Theorem 1.4. -/
theorem theorem14_of_association_open_equilibrium_and_recurrence
    (hSelect : ∀ μ : Law, Closable μ → QuasiRegular μ →
      ∃ X : ProperlyAssociatedDiffusion μ, OpenEquilibriumIdentity X ∧
        (Irreducible μ → 0 < capacity μ collision →
          QuasiEverywhere μ (fun θ => hitProbability X collision θ = 1))) : Theorem14 :=
  theorem14_of_one_associated_diffusion fun μ hcl hQr hcap => by
    obtain ⟨X, hOpen, hRec⟩ := hSelect μ hcl hQr
    exact ⟨X, mixedHitProbability_collision_pos_of_open_bounds hcl X
      (openHittingBounds_of_equilibriumIdentity X hOpen) hcap, fun _ _ hIr => hRec hIr hcap⟩

/-- Association and open equilibrium suffice for all of Theorem 1.4.
Irreducible recurrent hitting is a consequence of the checked path laws. -/
theorem theorem14_of_association_and_open_equilibrium
    (hSelect : ∀ μ : Law, Closable μ → QuasiRegular μ →
      ∃ X : ProperlyAssociatedDiffusion μ, OpenEquilibriumIdentity X) : Theorem14 :=
  theorem14_of_one_associated_diffusion fun μ hcl hQr hcap => by
    obtain ⟨X, hOpen⟩ := hSelect μ hcl hQr
    have hpos := mixedHitProbability_collision_pos_of_open_bounds hcl X
      (openHittingBounds_of_equilibriumIdentity X hOpen) hcap
    exact ⟨X, hpos, fun _ _ hIr => quasiEverywhere_collision_hitProbability_eq_one_of_irreducible
      hcl hIr X hpos⟩

theorem theorem14_of_proper_association
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ)) :
    Theorem14 :=
  theorem14_of_association_and_open_equilibrium fun μ hcl hQr => by
    obtain ⟨X⟩ := hAssoc μ hcl hQr
    exact ⟨X, openEquilibriumIdentity_of_properAssociation hcl X⟩

private theorem theorem15_of_sine_form_and_capacities
    (hSineForm : ∀ (β : ℝ) (μ : Law), 0 < β → SineBetaDLR.IsSineBeta β μ →
      Closable μ ∧ QuasiRegular μ)
    (hSineZero : ∀ (β : ℝ) (μ : Law), 1 ≤ β → SineBetaDLR.IsSineBeta β μ →
      Closable μ → capacity μ collision = 0)
    (hSinePos : ∀ (β : ℝ) (μ : Law), 0 < β → β < 1 → SineBetaDLR.IsSineBeta β μ →
      0 < capacity μ collision)
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision) : Theorem15 := by
  intro β μ hβ hs
  obtain ⟨hcl, hQr⟩ := hSineForm β μ hβ hs
  have hzero (hb : 1 ≤ β) : capacity μ collision = 0 := hSineZero β μ hb hs hcl
  have hpos (hb : β < 1) : 0 < capacity μ collision := hSinePos β μ hβ hb hs
  refine ⟨hcl, hQr, hAssoc μ hcl hQr, ⟨?_, hzero⟩, hpos, ?_⟩
  · intro h
    by_contra hb
    exact (hpos (lt_of_not_ge hb)).ne' h
  intro X
  have hHp (hb : β < 1) : 0 < mixedHitProbability X collision := hHit μ hcl hQr X (hpos hb)
  refine ⟨⟨?_, fun hb => hPolar μ hcl hQr X (hzero hb)⟩, hHp⟩
  intro hn
  by_contra hb
  exact (hHp (lt_of_not_ge hb)).ne' (mixedHitProbability_collision_eq_zero_of_qe X hn)

theorem theorem15_of_sine_form_assumptions_and_association
    (hSineForm : ∀ (β : ℝ) (μ : Law), 0 < β → SineBetaDLR.IsSineBeta β μ →
      Closable μ ∧ QuasiRegular μ)
    (hSine11 : ∀ (β : ℝ) (μ : Law), 1 ≤ β → SineBetaDLR.IsSineBeta β μ →
      Closable μ → Assumption11 μ)
    (hSine13 : ∀ (β : ℝ) (μ : Law), 0 < β → β < 1 → SineBetaDLR.IsSineBeta β μ → Assumption13 μ)
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision) : Theorem15 :=
  theorem15_of_sine_form_and_capacities hSineForm
    (fun β μ hb hs hcl => collision_capacity_eq_zero (hSine11 β μ hb hs hcl))
    (fun β μ hβ hb hs => collision_capacity_pos_of_assumption13 (hSine13 β μ hβ hb hs))
    hAssoc hPolar hHit

theorem theorem15_of_sine_inputs
    (hSineForm : ∀ (β : ℝ) (μ : Law), 0 < β → SineBetaDLR.IsSineBeta β μ →
      Closable μ ∧ QuasiRegular μ)
    (hSine11 : ∀ (β : ℝ) (μ : Law), 1 ≤ β → SineBetaDLR.IsSineBeta β μ →
      Closable μ → Assumption11 μ)
    (hSine13 : ∀ (β : ℝ) (μ : Law), 0 < β → β < 1 → SineBetaDLR.IsSineBeta β μ → Assumption13 μ)
    (hSubadd : ∀ μ : Law, Closable μ → ∀ A : ℕ → Set Configuration,
      capacity μ (⋃ n, A n) ≤ ∑' n, capacity μ (A n))
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision) : Theorem15 :=
  theorem15_of_sine_form_and_capacities hSineForm
    (fun β μ hb hs hcl =>
      collision_capacity_zero_of_countable_subadditivity (hSine11 β μ hb hs hcl) (hSubadd μ hcl))
    (fun β μ hβ hb hs => collision_capacity_pos_of_assumption13 (hSine13 β μ hβ hb hs))
    hAssoc hPolar hHit

end

end CollisionNoncollision

end
