module

public import SineBetaTailTriviality.ExteriorWeightContinuity
public import SineBetaTailTriviality.FormTailIrreducibility
public import SineBetaTailTriviality.RegularSectorIrreducibility
public import SineBetaTailTriviality.Results
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- A zero-energy witness has a constant limit on almost every fixed-count
sector of every positive integer box under the Sineβ law. -/
theorem sineBeta_conditionalSectorZeroEnergy (β : ℝ) (hβ : 0 < β)
    (Γ : PaperGibbsSpecification β (sineBetaLaw β hβ)) (hΓ : HasExteriorDLR Γ) :
    ConditionalSectorZeroEnergy Γ := by
  intro f hf
  let P := sineBetaLaw β hβ
  let K := fun n : ℕ => Γ.window (extremalityBox (n + 1))
  obtain ⟨F, _, _, hConv⟩ := hf.exists_core_ae_conditional_discrepancy_tendsto_zero
    (κ := K) (fun n => hΓ.isFixedKernelGibbs (extremalityBox (n + 1)))
  intro m
  let W := extremalityBox (m + 1)
  let r : ℝ := ((m + 1 : ℕ) : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hW : W.carrier = Icc (-r) r := rfl
  have hPos : 0 < (volume : Measure ℝ) W.carrier := by
    rw [hW, Real.volume_Icc, ENNReal.ofReal_pos]
    linarith only [hr]
  have hCompact : IsCompact W.carrier := hW ▸ isCompact_Icc
  have hRegular := sineBetaLaw_ae_window_has_regular_labelled_density β hβ Γ hΓ W hPos hCompact
  filter_upwards [hRegular, hConv] with γ hγ hγConv
  obtain ⟨n, ρ, _, _, _, hLaw, _, _, hLower⟩ := hγ
  let η := W.exterior γ
  let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  let ν := (labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y))
  have hg : Measurable g := measurable_glueTuple η n
  have hSectorConv : Tendsto (fun k => ∫⁻ x, coreApproximationDiscrepancy (F k) f (g x) ∂ν)
      atTop (𝓝 0) := by
    have h := hγConv m
    change Tendsto (fun k => ∫⁻ ζ, coreApproximationDiscrepancy (F k) f ζ ∂Γ.window W γ)
      atTop (𝓝 0) at h
    rw [show Γ.window W γ = ν.map g from hLaw] at h
    simpa only [lintegral_map (measurable_coreApproximationDiscrepancy _ _) hg] using h
  obtain ⟨c, hc⟩ := ae_eq_const_of_regularSector_discrepancy F f W hr hW
    (Configuration.restrict_inside γ W.measurable.compl) ρ hLower hSectorConv
  refine ⟨c, ?_⟩
  change ∀ᵐ ζ ∂Γ.window W γ, f ζ = c
  rw [show Γ.window W γ = ν.map g from hLaw]
  exact (ae_map_iff hg.aemeasurable (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
    measurable_const)).2 hc

/-- The irreducibility statement for the exact closed form of v1 Corollary 1.3. -/
theorem sineBeta_formIrreducible (β : ℝ) (hβ : 0 < β) :
    FormIrreducible (sineBetaLaw β hβ) := by
  obtain ⟨Γ, hΓ⟩ := sineBetaLaw_hasPaperDisintegration β hβ
  exact formIrreducible_of_conditionalSectorZeroEnergy Γ hΓ.isFixedKernelGibbs
    (theorem_1_1_proof β hβ) (sineBeta_conditionalSectorZeroEnergy β hβ Γ hΓ)

/-- Corollary 1.3 assuming existence of an associated semigroup. -/
theorem corollary_1_3_of_semigroup_exists
    (hExists : ∀ (β : ℝ) (hβ : 0 < β), Nonempty (PaperSemigroup (sineBetaLaw β hβ))) :
    corollary_1_3 :=
  corollary_1_3_of_formIrreducible hExists sineBeta_formIrreducible

end SineBetaTailTriviality

end
