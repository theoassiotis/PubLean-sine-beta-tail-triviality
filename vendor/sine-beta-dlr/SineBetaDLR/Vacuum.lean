module

public import SineBetaDLR.ExteriorUniform
public import SineBetaDLR.DilationAlgebra
public import SineBetaDLR.Intensity

@[expose] public section

open MeasureTheory Filter Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

def vacuumProcess : PointProcess := ⟨Measure.dirac Configuration.empty, inferInstance⟩

theorem vacuumProcess_stationary : IsStationary vacuumProcess := by
  intro t
  change (Measure.dirac Configuration.empty).map (Configuration.translate t) = _
  rw [Measure.map_dirac' (Configuration.measurable_translate t)]
  have hE : Configuration.empty.translate t = Configuration.empty := by
    apply Configuration.ext_measure
    change Configuration.empty.measure.map (fun x => x - t) = Configuration.empty.measure
    simp
  rw [hE]
  rfl

theorem measurableSet_eq_empty : MeasurableSet {γ : Configuration | γ = Configuration.empty} := by
  have hEq : {γ : Configuration | γ = Configuration.empty} =
      {γ : Configuration | γ.measure univ = 0} := by
    ext γ
    change (γ = Configuration.empty) ↔ γ.measure univ = 0
    constructor
    · rintro rfl
      simp
    · intro h
      exact Configuration.ext_measure (by simpa using Measure.measure_univ_eq_zero.mp h)
  rw [hEq]
  exact measurableSet_eq_fun (Configuration.measurable_apply MeasurableSet.univ) measurable_const

/-- The vacuum assertion about the canonical DLR equations in Proposition 9.3. -/
theorem vacuumProcess_canonicalDLR {β : ℝ} (hβ : 0 < β) : CanonicalDLR β vacuumProcess := by
  refine ⟨hβ, fun Λ => ?_⟩
  let A : Set Configuration := {γ | γ = Configuration.empty}
  let K : Configuration → Measure Configuration := fun _ => Measure.dirac Configuration.empty
  have hA : MeasurableSet A := measurableSet_eq_empty
  have hAE : ∀ᵐ γ ∂(vacuumProcess : Measure Configuration), γ ∈ A := by
    apply ae_iff.mpr
    change Measure.dirac Configuration.empty Aᶜ = 0
    rw [Measure.dirac_apply' _ hA.compl]
    simp [A]
  have hInside : Configuration.empty ∈ Configuration.Inside Λ.carrier :=
    Configuration.empty_inside _
  have hK (γ : Configuration) : IsProbabilityMeasure (K γ) ∧
      K γ (Configuration.Inside Λ.carrier)ᶜ = 0 := by
    change IsProbabilityMeasure (Measure.dirac Configuration.empty) ∧
      Measure.dirac Configuration.empty (Configuration.Inside Λ.carrier)ᶜ = 0
    refine ⟨inferInstance, ?_⟩
    rw [Measure.dirac_apply' _ (Configuration.measurableSet_inside Λ.measurable).compl]
    simp [hInside]
  refine ⟨A, K, fun _ => hA.nullMeasurableSet, hAE, hK,
    fun _ _ => measurable_const, ?_, ?_⟩
  · intro γ hγ
    have hE : γ = Configuration.empty := hγ
    subst γ
    let M : Configuration → ℝ := fun _ => 0
    have hM : IsMoveLimit Λ Configuration.empty M := by
      intro ε hε
      filter_upwards [eventually_window_subset_cutoff Λ] with p hp
      refine ⟨hp.1, hp.2, fun η _ => ?_⟩
      simpa [truncatedMove, M] using hε
    have hCount : Configuration.empty.count Λ.carrier = 0 := by simp [Configuration.count]
    have hW : gibbsWeight β Λ M Configuration.empty = 1 := by
      simp [gibbsWeight, interiorHamiltonian, M, Configuration.empty_simple]
    have hWeight : Measurable (gibbsWeight β Λ M) := by
      have hH := measurable_interiorHamiltonian Λ
      apply Measurable.ite (measurableSet_eq_fun hH measurable_const) measurable_const
      exact ENNReal.measurable_ofReal.comp ((hH.ereal_toReal.add_const 0).const_mul (-β)).exp
    have hZ : partition β Λ Configuration.empty M = 1 := by
      rw [partition, hCount, binomial_zero]
      change (∫⁻ η, gibbsWeight β Λ M η ∂Measure.dirac Configuration.empty) = 1
      rw [lintegral_dirac' _ hWeight, hW]
    refine ⟨M, hM, by simp [hZ], by simp [hZ], ?_⟩
    unfold K canonicalGibbs
    rw [hZ, inv_one, one_smul, hCount, binomial_zero]
    ext B hB
    rw [withDensity_apply _ hB]
    change Measure.dirac Configuration.empty B =
      ∫⁻ η in B, gibbsWeight β Λ M η ∂Measure.dirac Configuration.empty
    rw [← lintegral_indicator hB, lintegral_dirac' _ (hWeight.indicator hB)]
    by_cases h : Configuration.empty ∈ B
    · simp [Measure.dirac_apply' _ hB, h, hW]
    · simp [Measure.dirac_apply' _ hB, h]
  · intro F hF _
    let out := fun γ : Configuration => γ.restrict Λ.carrierᶜ Λ.measurable.compl
    have hOut : Measurable out := Configuration.measurable_restrict Λ.measurable.compl
    have hJ : Measurable (fun γ => Configuration.empty.add (out γ)) :=
      Configuration.measurable_add.comp (measurable_const.prodMk hOut)
    have hEmpty : Configuration.empty.add (out Configuration.empty) = Configuration.empty := by
      apply Configuration.ext_measure
      change Configuration.empty.measure + Configuration.empty.measure.restrict _ = _
      simp
    change (∫ γ, F γ ∂Measure.dirac Configuration.empty) =
      ∫ γ, (∫ η, F (η.add (out γ)) ∂Measure.dirac Configuration.empty)
        ∂Measure.dirac Configuration.empty
    have hInner (γ : Configuration) :
        (∫ η, F (η.add (out γ)) ∂Measure.dirac Configuration.empty) =
          F (Configuration.empty.add (out γ)) := by
      have hm : Measurable (fun η : Configuration => η.add (out γ)) :=
        Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
      exact integral_dirac' _ _ (hF.comp hm).stronglyMeasurable
    simp_rw [hInner]
    change (∫ γ, F γ ∂Measure.dirac Configuration.empty) =
      ∫ γ, (F ∘ fun γ => Configuration.empty.add (out γ)) γ ∂Measure.dirac Configuration.empty
    rw [integral_dirac' _ _ hF.stronglyMeasurable,
      integral_dirac' _ _ (hF.comp hJ).stronglyMeasurable, Function.comp_apply, hEmpty]

theorem vacuumProcess_not_unitIntensity : ¬ UnitIntensity vacuumProcess := by
  intro h
  have ht := h (Icc 0 1) measurableSet_Icc (Metric.isBounded_Icc _ _)
  change (∫⁻ γ, γ.measure (Icc 0 1) ∂Measure.dirac Configuration.empty) = _ at ht
  rw [lintegral_dirac' _ (Configuration.measurable_apply measurableSet_Icc),
    Configuration.empty_measure, Measure.coe_zero, Pi.zero_apply, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one] at ht
  exact zero_ne_one ht

end

end SineBetaDLR

end
