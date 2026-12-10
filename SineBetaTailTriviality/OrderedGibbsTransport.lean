module

public import SineBetaTailTriviality.LocalGibbsTransport
public import SineBetaTailTriviality.OrderedSector
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable def orderedInteriorLaw (β : ℝ) (W : BoundedRegion) (n : ℕ) (ω : ℝ → ℝ) :
    Measure (Fin n → ℝ) := (orderedInteriorVolume W n).withDensity (orderedGibbsDensity β W n ω)

theorem exterior_localizedShift_eq {R a : ℝ} (ha : |a| < R) (γ : Configuration) :
    (shiftWindow R).exterior (localizedShift R a ha γ) = (shiftWindow R).exterior γ :=
  restrict_configurationPush_eq_of_eqOn (shiftHomeomorph R a ha)
    (shiftWindow R).measurable.compl (shiftHomeomorph_eq_id_on_shiftWindow_compl ha) γ

theorem configurationPush_glueTuple_of_fixed_compl (e : ℝ ≃ₜ ℝ) (W : BoundedRegion)
    (hFix : EqOn e id W.carrierᶜ) {η : Configuration}
    (hη : η ∈ Configuration.Inside W.carrierᶜ) {n : ℕ} (x : Fin n → ℝ) :
    configurationPush e (η.add (Configuration.ofTuple x)) =
      η.add (Configuration.ofTuple (tupleTransport e n x)) := by
  rw [configurationPush_add, configurationPush_ofTuple,
    configurationPush_eq_self_of_inside _ W.measurable.compl hFix hη]
  rfl


theorem tupleTransport_preimage_orderedTupleSet {e : ℝ ≃ₜ ℝ} (he : StrictMono e) (n : ℕ) :
    tupleTransport e n ⁻¹' orderedTupleSet n = orderedTupleSet n := by
  ext x
  change StrictMono (fun i => e (x i)) ↔ StrictMono x
  exact ⟨fun hx i j hij => he.lt_iff_lt.mp (hx hij), he.comp⟩

theorem map_orderedInteriorVolume_withDensity_shiftJacobian {R a : ℝ} (ha : |a| < R)
    (n : ℕ) :
    ((orderedInteriorVolume (shiftWindow R) n).withDensity (tupleJacobian (shiftDerivative R a))).map
      (tupleTransport (shiftHomeomorph R a ha) n) = orderedInteriorVolume (shiftWindow R) n :=
  map_restrict_withDensity_of_preimage_eq (map_labelledInteriorVolume_withDensity_shiftJacobian ha n)
    (measurableSet_orderedTupleSet n) (tupleTransport_preimage_orderedTupleSet (strictMono_shiftMap ha) n)

/-- Equation (11) for a signed homeomorphism with the checked sector Jacobian. -/
theorem orderedGibbsTransport_of_jacobian {β : ℝ} (W : BoundedRegion)
    (f : ℝ ≃ₜ ℝ) (d : ℝ → ℝ) (hFix : EqOn f id W.carrierᶜ)
    (hd : Measurable d) (hDpos : ∀ x, 0 < d x)
    (κ : Kernel Configuration Configuration) [IsMarkovKernel κ]
    {η : Configuration} (hη : η ∈ Configuration.Inside W.carrierᶜ)
    (n : ℕ) (hJac : ((orderedInteriorVolume W n).withDensity (tupleJacobian d)).map
      (tupleTransport f n) = orderedInteriorVolume W n)
    {ω : ℝ → ℝ} (hωm : Measurable ω)
    (hωp : ∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier, 0 < ω x)
    (hZp : 0 < gibbsPartition β W n ω) (hZt : gibbsPartition β W n ω < ⊤)
    (hLaw : κ η = goodExteriorLaw β W η n ω) :
    (κ.map (configurationPush f)) η ≪ κ η ∧
      ∀ᵐ x ∂orderedInteriorLaw β W n ω,
        Kernel.rnDeriv (κ.map (configurationPush f)) κ η
            (configurationPush f (η.add (Configuration.ofTuple x))) =
          (orderedGibbsDensity β W n ω x / tupleJacobian d x) /
            orderedGibbsDensity β W n ω (tupleTransport f n x) := by
  let e := tupleTransport f n
  let T := configurationPush f
  let base := orderedInteriorVolume W n
  let p := orderedGibbsDensity β W n ω
  let J := @tupleJacobian n d
  let μ := orderedInteriorLaw β W n ω
  let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  let s := fun γ : Configuration => sortedCoordinates n (γ.restrict W.carrier W.measurable)
  let r := fun y => (p (e.symm y) / J (e.symm y)) / p y
  have hT : Measurable T := measurable_configurationPush f
  have hg : Measurable g := measurable_glueTuple η n
  have hs : Measurable s := (measurable_sortedCoordinates n).comp
    (Configuration.measurable_restrict W.measurable)
  have hp : Measurable p := measurable_orderedGibbsDensity β W n hωm
  have hpGood := ae_orderedGibbsDensity_pos_lt_top β W n hωp hZp hZt
  have hJ : Measurable J := measurable_tupleJacobian hd
  have hr : Measurable r := ((hp.comp e.symm.measurable).div (hJ.comp e.symm.measurable)).div hp
  have hμ : μ = base.withDensity p := rfl
  have hLaw' : κ η = μ.map g := hLaw.trans (goodExteriorLaw_eq_map_orderedDensity β W η n hωm)
  have hPush : (κ.map T) η = (μ.map e).map g := by
    rw [Kernel.map_apply _ hT, hLaw', Measure.map_map hT hg, Measure.map_map hg e.measurable]
    congr 1
    funext x
    exact configurationPush_glueTuple_of_fixed_compl f W hFix hη x
  have hMeasure : μ.map e = μ.withDensity r := by
    rw [hμ]
    exact map_withDensity_eq_density_ratio e base J p hJ hp (hpGood.mono fun _ hx => hx.1.ne')
      (hpGood.mono fun _ hx => hx.2.ne)
      (ae_of_all _ (tupleJacobian_ne_zero_of_pos hDpos))
      (ae_of_all _ (tupleJacobian_ne_top _)) hJac
  have hAcμ : μ.map e ≪ μ := by rw [hMeasure]; exact withDensity_absolutelyContinuous _ _
  have hAc : (κ.map T) η ≪ κ η := by rw [hLaw', hPush]; exact hAcμ.map hg
  have : IsFiniteMeasure (μ.map g) := hLaw' ▸ inferInstanceAs (IsFiniteMeasure (κ η))
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_of_map hg.aemeasurable
  let q := Kernel.rnDeriv (κ.map T) κ η
  have hq : Measurable q := Kernel.measurable_rnDeriv_right _ _ _
  have hQ : (μ.withDensity r).map g = (μ.map g).withDensity q := by
    rw [← hMeasure, ← hPush, ← hLaw']
    have h := Kernel.withDensity_rnDeriv_eq hAc
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _)] at h
    exact h.symm
  have hInverse : s ∘ g =ᵐ[μ] id := by
    have hMem := ae_orderedInteriorVolume_mem W n
    rw [hμ]
    filter_upwards [(withDensity_absolutelyContinuous base p).ae_le hMem] with x hx
    exact sortedCoordinates_restrict_glueTuple W η hη x hx.1 hx.2
  have hRatio := ae_density_eq_of_map_withDensity hg hs hInverse hr hq hQ
  have hAt := (ae_map_iff e.measurable.aemeasurable
    (measurableSet_eq_fun hr (hq.comp hg))).1 (hAcμ.ae_le hRatio)
  refine ⟨hAc, ?_⟩
  filter_upwards [hAt] with x hx
  change q (T (g x)) = (p x / J x) / p (e x)
  have hEq : r (e x) = q (g (e x)) := hx
  have hTx : T (g x) = g (e x) := configurationPush_glueTuple_of_fixed_compl f W hFix hη x
  rw [hTx]
  simpa only [r, MeasurableEquiv.symm_apply_apply] using hEq.symm

/-- Equation (11) and the resulting conditional likelihood at the transported configuration. -/
theorem orderedGibbsTransport {β R a : ℝ} (ha : |a| < R)
    (κ : Kernel Configuration Configuration) [IsMarkovKernel κ]
    {η : Configuration} (hη : η ∈ Configuration.Inside (shiftWindow R).carrierᶜ)
    (n : ℕ) {ω : ℝ → ℝ} (hωm : Measurable ω)
    (hωp : ∀ᵐ x ∂(volume : Measure ℝ).restrict (shiftWindow R).carrier, 0 < ω x)
    (hZp : 0 < gibbsPartition β (shiftWindow R) n ω)
    (hZt : gibbsPartition β (shiftWindow R) n ω < ⊤)
    (hLaw : κ η = goodExteriorLaw β (shiftWindow R) η n ω) :
    (κ.map (localizedShift R a ha)) η ≪ κ η ∧
      ∀ᵐ x ∂orderedInteriorLaw β (shiftWindow R) n ω,
        Kernel.rnDeriv (κ.map (localizedShift R a ha)) κ η
            (localizedShift R a ha (η.add (Configuration.ofTuple x))) =
          (orderedGibbsDensity β (shiftWindow R) n ω x / tupleJacobian (shiftDerivative R a) x) /
            orderedGibbsDensity β (shiftWindow R) n ω
              (tupleTransport (shiftHomeomorph R a ha) n x) :=
  orderedGibbsTransport_of_jacobian (shiftWindow R) (shiftHomeomorph R a ha) (shiftDerivative R a)
    (shiftHomeomorph_eq_id_on_shiftWindow_compl ha) (measurable_shiftDerivative R a)
    (shiftDerivative_pos ha) κ hη n (map_orderedInteriorVolume_withDensity_shiftJacobian ha n)
    hωm hωp hZp hZt hLaw

theorem quasiMeasurePreserving_tupleTransport_shift {R a : ℝ} (ha : |a| < R) (n : ℕ) :
    QuasiMeasurePreserving (tupleTransport (shiftHomeomorph R a ha) n)
      (orderedInteriorVolume (shiftWindow R) n) (orderedInteriorVolume (shiftWindow R) n) :=
  quasiMeasurePreserving_of_withDensity_jacobian (tupleTransport _ _).measurable
    (measurable_tupleJacobian (measurable_shiftDerivative R a))
    (ae_of_all _ (tupleJacobian_ne_zero_of_pos (shiftDerivative_pos ha)))
    (map_orderedInteriorVolume_withDensity_shiftJacobian ha n)

end SineBetaTailTriviality

end
