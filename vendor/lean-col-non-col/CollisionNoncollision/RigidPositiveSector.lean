module

public import CollisionNoncollision.SectorEnergy
public import SineBetaDLR.Conditioning

/-! The positive-mass fixed sector in the Sineβ collision branch of §4.
The unit intensity and number rigidity inputs are kept explicit. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem exists_positive_sector_of_unitIntensity {μ : Law} (hI : SineBetaDLR.UnitIntensity μ)
    {r : ℝ} (hr : 1 < 2 * r) :
    ∃ k : ℕ, 0 < (μ : Measure Configuration) {θ | θ.count (window r) = k + 2} := by
  have hw := measurableSet_window r
  have hwb : Bornology.IsBounded (window r) := Metric.isBounded_Ioo _ _
  by_contra h
  have hz (k : ℕ) : (μ : Measure Configuration) {θ | θ.count (window r) = k + 2} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt (fun hp => h ⟨k, hp⟩))
  have hne : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ k : ℕ, θ.count (window r) ≠ k + 2 :=
    ae_all_iff.mpr fun k => ae_iff.mpr (by simpa using hz k)
  have hbound : ∀ᵐ θ ∂(μ : Measure Configuration), θ.measure (window r) ≤ 1 := by
    filter_upwards [hne] with θ hθ
    rw [θ.measure_eq_count hw hwb]
    have hn : θ.count (window r) ≤ 1 := by
      by_contra hcount
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ θ.count (window r) by omega)
      exact hθ k (by omega)
    exact_mod_cast hn
  have hle : volume (window r) ≤ 1 := by
    rw [← hI (window r) hw hwb]
    calc
      _ ≤ ∫⁻ _ : Configuration, (1 : ℝ≥0∞) ∂(μ : Measure Configuration) := lintegral_mono_ae hbound
      _ = 1 := by simp
  have hvol : (1 : ℝ≥0∞) < volume (window r) := by
    rw [window, Real.volume_Ioo, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact (not_lt_of_ge hle) hvol

/-- Number rigidity makes the sector of positive global mass an exterior
event of positive mass, on which the canonical interior law is concentrated
on the specified particle count. -/
theorem exists_positive_exterior_sector_of_rigidity {μ : Law} (hR : SineBetaDLR.NumberRigid μ)
    {r : ℝ} {n : ℕ} (hpos : 0 < (μ : Measure Configuration) {θ | θ.count (window r) = n}) :
    ∃ G : Set Configuration, MeasurableSet G ∧ G ⊆ {η | η.measure (window r) = 0} ∧
      0 < exteriorLaw μ r G ∧
      ∀ᵐ η ∂((exteriorLaw μ r).restrict G),
        ∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ ∈ insideSector r n := by
  have hw := measurableSet_window r
  have hwb : Bornology.IsBounded (window r) := Metric.isBounded_Ioo _ _
  obtain ⟨N, hN, heq⟩ := hR.exists_measurable_exterior_count hw hwb
  have hcount : ∀ᵐ θ ∂(μ : Measure Configuration), θ.count (window r) = N (exterior r θ) := heq
  have hMe : Measurable (exterior r) := SineBetaDLR.Configuration.measurable_restrict hw.compl
  let A := {η : Configuration | N η = n}
  let B := {η : Configuration | η.measure (window r) = 0}
  have hA : MeasurableSet A := hN (measurableSet_singleton n)
  have hB : MeasurableSet B := measurableSet_eq_fun
    (SineBetaDLR.Configuration.measurable_apply hw) measurable_const
  have hmass : exteriorLaw μ r A = (μ : Measure Configuration) {θ | θ.count (window r) = n} := by
    rw [exteriorLaw, Measure.map_apply hMe hA]
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hcount] with θ hθ
    change (N (exterior r θ) = n) ↔ θ.count (window r) = n
    rw [hθ]
  have hOut : ∀ᵐ η ∂(exteriorLaw μ r), η ∈ B := exteriorLaw_ae_outside μ r
  have hmassG : exteriorLaw μ r (A ∩ B) = exteriorLaw μ r A := by
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    exact hOut.mono fun η hη => and_iff_left hη
  have hcntMe : Measurable (fun ξ : Configuration => ξ.count (window r)) :=
    SineBetaDLR.Configuration.measurable_count hw
  have hsplit : ∀ᵐ η ∂(exteriorLaw μ r),
      ∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ.count (window r) = N η := by
    apply ae_disintegrate (measurableSet_eq_fun (hcntMe.comp measurable_snd) (hN.comp measurable_fst))
    filter_upwards [hcount] with θ hθ
    have hInt : (interior r θ).count (window r) = θ.count (window r) := by
      have hEq : (interior r θ).measure (window r) = θ.measure (window r) :=
        Measure.restrict_apply_self θ.measure (window r)
      rw [(interior r θ).measure_eq_count hw hwb, θ.measure_eq_count hw hwb] at hEq
      exact_mod_cast hEq
    exact hInt.trans hθ
  have hG : MeasurableSet (A ∩ B) := hA.inter hB
  refine ⟨A ∩ B, hG, inter_subset_right, by rwa [hmassG, hmass], ?_⟩
  filter_upwards [ae_restrict_of_ae (s := A ∩ B) hsplit,
    ae_restrict_of_ae (s := A ∩ B) (insideGivenOutside_ae_inside μ r), ae_restrict_mem hG] with
    η hη hInside hηG
  filter_upwards [hη, hInside] with ξ hξ hi
  exact ⟨hi, (ξ.measure_eq_count hw hwb).trans (by exact_mod_cast hξ.trans hηG.1)⟩

theorem exists_positive_rigid_collision_sector {μ : Law} (hI : SineBetaDLR.UnitIntensity μ)
    (hR : SineBetaDLR.NumberRigid μ) {r : ℝ} (hr : 1 < 2 * r) :
    ∃ (k : ℕ) (G : Set Configuration), MeasurableSet G ∧ G ⊆ {η | η.measure (window r) = 0} ∧
      0 < exteriorLaw μ r G ∧
      ∀ᵐ η ∂((exteriorLaw μ r).restrict G),
        ∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ ∈ insideSector r (k + 2) := by
  obtain ⟨k, hk⟩ := exists_positive_sector_of_unitIntensity hI hr
  exact ⟨k, exists_positive_exterior_sector_of_rigidity hR hk⟩

end

end CollisionNoncollision

end
