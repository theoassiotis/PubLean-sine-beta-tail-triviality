module

public import SineBetaDLR.PeriodicFieldCompactnessCells
public import SineBetaDLR.StationaryStripErgodic

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
  (F : ℕ → Ω × Plane → Plane)
  (hL : ∀ k (j : ℤ) ω, MemLp (fun X => F k (ω, X + onAxis (j : ℝ)))
    2 (volume.restrict (periodicFieldCell 0)))

/-- An actual periodic cutoff field, restricted to a recentered unit cell. -/
def periodicFieldCellRow (k : ℕ) (j : ℤ) (ω : Ω) : PeriodicFieldCellL2 :=
  (hL k j ω).toLp (fun X => F k (ω, X + onAxis (j : ℝ)))

omit [MeasurableSpace Ω] in
theorem periodicFieldCellRow_ae (k : ℕ) (j : ℤ) (ω : Ω) :
    (periodicFieldCellRow F hL k j ω : Plane → Plane) =ᵐ[volume.restrict (periodicFieldCell 0)]
      fun X => F k (ω, X + onAxis (j : ℝ)) :=
  (hL k j ω).coeFn_toLp

theorem measurable_periodicFieldCellRow (hF : ∀ k, Measurable (F k)) (k : ℕ) (j : ℤ) :
    Measurable (periodicFieldCellRow F hL k j) :=
  measurable_toLp_two_family ((hF k).comp (measurable_fst.prodMk
    (measurable_snd.add_const (onAxis (j : ℝ))))) (hL k j)

theorem ofReal_sq_norm_periodicFieldCellRow (hF : ∀ k, Measurable (F k))
    (k : ℕ) (j : ℤ) (ω : Ω) :
    ENNReal.ofReal (‖periodicFieldCellRow F hL k j ω‖ ^ 2) =
      ∫⁻ X in periodicFieldCell j, ENNReal.ofReal (‖F k (ω, X)‖ ^ 2) := by
  have hf : Measurable (fun X => ENNReal.ofReal (‖F k (ω, X)‖ ^ 2)) :=
    (((hF k).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
  rw [periodicFieldCellRow, ofReal_sq_norm_toLp_eq_lintegral, ← (measurePreserving_periodicFieldCell_shift j).map_eq,
    lintegral_map hf (measurePreserving_periodicFieldCell_shift j).measurable]

/-- All cutoff fields are recorded together, on one configuration sample. -/
def periodicFieldSampleCode (Γ : Ω → Configuration) (ω : Ω) : PeriodicFieldSample :=
  (Γ ω, fun i => hilbertWeakCoordinates (periodicFieldCellRow F hL i.1 i.2 ω))

theorem measurable_periodicFieldSampleCode {Γ : Ω → Configuration} (hΓ : Measurable Γ)
    (hF : ∀ k, Measurable (F k)) : Measurable (periodicFieldSampleCode F hL Γ) :=
  hΓ.prodMk (Measurable.of_eval fun i =>
    continuous_hilbertWeakCoordinates.measurable.comp (measurable_periodicFieldCellRow F hL hF i.1 i.2))

def periodicFieldSampleLaw (μ : ProbabilityMeasure Ω) (Γ : Ω → Configuration) :
    ProbabilityMeasure PeriodicFieldSample :=
  μ.map (periodicFieldSampleCode F hL Γ)

theorem periodicFieldSampleLaw_fst {μ : ProbabilityMeasure Ω} {Γ : Ω → Configuration}
    (hΓ : Measurable Γ) (hF : ∀ k, Measurable (F k)) :
    (periodicFieldSampleLaw F hL μ Γ).map Prod.fst = μ.map Γ := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.fst (Measure.map (periodicFieldSampleCode F hL Γ) μ.toMeasure) =
    Measure.map Γ μ.toMeasure
  rw [Measure.map_map measurable_fst (measurable_periodicFieldSampleCode F hL hΓ hF)]
  rfl

theorem periodicFieldSampleLaw_integrated_sq {μ : ProbabilityMeasure Ω} {Γ : Ω → Configuration}
    (hΓ : Measurable Γ) (hF : ∀ k, Measurable (F k)) (k : ℕ) (j : ℤ) :
    (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,j))
      ∂(periodicFieldSampleLaw F hL μ Γ).toMeasure) =
      ∫⁻ ω, (∫⁻ X in periodicFieldCell j, ENNReal.ofReal (‖F k (ω, X)‖ ^ 2)) ∂μ.toMeasure := by
  have hObs : Measurable (fun z : PeriodicFieldSample =>
      hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,j))) :=
    measurable_hilbertWeakCoordinateSq.comp ((measurable_pi_apply (k,j)).comp measurable_snd)
  change (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,j))
    ∂Measure.map (periodicFieldSampleCode F hL Γ) μ.toMeasure) = _
  rw [lintegral_map hObs (measurable_periodicFieldSampleCode F hL hΓ hF)]
  apply lintegral_congr
  intro ω
  change hilbertWeakCoordinateSq (hilbertWeakCoordinates (periodicFieldCellRow F hL k j ω)) = _
  rw [hilbertWeakCoordinateSq_coordinates, ofReal_sq_norm_periodicFieldCellRow F hL hF]

omit [MeasurableSpace Ω] in
theorem periodicFieldSampleCode_translate {Γ : Ω → Configuration} {S : Ω → Ω} {t : ℤ}
    (ω : Ω) (hΓ : Γ (S ω) = (Γ ω).translate (t : ℝ))
    (hCov : ∀ k, (fun X => F k (S ω, X)) =ᵐ[volume] fun X => F k (ω, X + onAxis (t : ℝ))) :
    periodicFieldSampleCode F hL Γ (S ω) =
      translatePeriodicFieldSample t (periodicFieldSampleCode F hL Γ ω) := by
  refine Prod.ext hΓ ?_
  funext i
  apply congrArg hilbertWeakCoordinates
  apply Lp.ext
  have hAxis (s r : ℝ) : onAxis (s+r) = onAxis s + onAxis r := by
    ext a
    fin_cases a <;> simp [onAxis]
  have hS := (measurePreserving_periodicFieldCell_shift i.2).quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae (s := periodicFieldCell i.2) (hCov i.1))
  have hShift : (fun X => F i.1 (S ω, X + onAxis (i.2 : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)]
      fun X => F i.1 (ω, X + onAxis ((i.2+t : ℤ) : ℝ)) := by
    simpa [Function.comp_def, Int.cast_add, hAxis, add_assoc] using hS
  exact (periodicFieldCellRow_ae F hL i.1 i.2 (S ω)).trans
    (hShift.trans (periodicFieldCellRow_ae F hL i.1 (i.2+t) ω).symm)

/-- Stationarity of a finite source passes exactly to its coordinate law. -/
theorem periodicFieldSampleLaw_translate {μ : ProbabilityMeasure Ω} {Γ : Ω → Configuration}
    (hΓ : Measurable Γ) (hF : ∀ k, Measurable (F k)) {S : Ω → Ω} {t : ℤ}
    (hS : MeasurePreserving S μ.toMeasure μ.toMeasure)
    (hCfg : ∀ᵐ ω ∂μ.toMeasure, Γ (S ω) = (Γ ω).translate (t : ℝ))
    (hCov : ∀ᵐ ω ∂μ.toMeasure, ∀ k,
      (fun X => F k (S ω, X)) =ᵐ[volume] fun X => F k (ω, X + onAxis (t : ℝ))) :
    (periodicFieldSampleLaw F hL μ Γ).map (translatePeriodicFieldSample t) =
      periodicFieldSampleLaw F hL μ Γ := by
  let g := periodicFieldSampleCode F hL Γ
  have hg : Measurable g := measurable_periodicFieldSampleCode F hL hΓ hF
  have he : g ∘ S =ᵐ[μ.toMeasure] translatePeriodicFieldSample t ∘ g := by
    filter_upwards [hCfg, hCov] with ω hω hFω
    exact periodicFieldSampleCode_translate F hL ω hω hFω
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (translatePeriodicFieldSample t) (Measure.map g μ.toMeasure) =
    Measure.map g μ.toMeasure
  rw [Measure.map_map (measurable_translatePeriodicFieldSample t) hg, Measure.map_congr he.symm,
    ← Measure.map_map hg hS.measurable, hS.map_eq]

end

end SineBetaDLR

end
