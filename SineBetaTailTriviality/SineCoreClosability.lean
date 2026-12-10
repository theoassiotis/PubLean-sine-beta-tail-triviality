module

public import SineBetaTailTriviality.CoreClosability
public import SineBetaTailTriviality.RegularSectorClosability
public import SineBetaTailTriviality.ExteriorWeightContinuity
public import SineBetaTailTriviality.LocalGibbsTransport
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem marked_tuple_discrepancy_le {P : PointProcess} (F : CoreFunction P)
    (v : Lp ℝ 2 (markedCountingMeasure P)) (η : Configuration) {n : ℕ} (x : Fin n → ℝ) :
    let γ := η.add (Configuration.ofTuple x)
    ENNReal.ofReal (F.toFun γ ^ 2) +
      ∑ i, ENNReal.ofReal ((particleGradient F.toFun γ (x i) - v (γ, x i)) ^ 2) ≤
      markedCoreDiscrepancy F v γ := by
  dsimp only
  unfold markedCoreDiscrepancy
  apply add_le_add le_rfl
  let γ := η.add (Configuration.ofTuple x)
  let H := fun z : ℝ => ENNReal.ofReal ((particleGradient F.toFun γ z - v (γ, z)) ^ 2)
  change (∑ i, H (x i)) ≤ ∫⁻ z, H z ∂(η.measure + ∑ i, Measure.dirac (x i))
  rw [lintegral_add_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
  exact le_add_self

private noncomputable def markedWindowSquare {P : PointProcess}
    (v : Lp ℝ 2 (markedCountingMeasure P)) (W : BoundedRegion) (γ : Configuration) : ℝ≥0∞ :=
  ∫⁻ z in W.carrier, ENNReal.ofReal (v (γ, z) ^ 2) ∂γ.measure

private theorem measurable_markedWindowSquare {P : PointProcess}
    (v : Lp ℝ 2 (markedCountingMeasure P)) (W : BoundedRegion) : Measurable (markedWindowSquare v W) := by
  let κ := restrictedCountKernel W.carrier W.measurable
  have : IsSFiniteKernel κ := restrictedCountKernel_sFinite W.measurable W.bounded
  exact ((Lp.stronglyMeasurable v).measurable.pow_const 2).ennreal_ofReal.lintegral_kernel_prod_right'
    (κ := κ)

private theorem ae_marked_zero_of_windowSquare_eq_zero {P : PointProcess}
    (v : Lp ℝ 2 (markedCountingMeasure P)) (W : BoundedRegion) (γ : Configuration)
    (h : markedWindowSquare v W γ = 0) : ∀ᵐ z ∂γ.measure.restrict W.carrier, v (γ, z) = 0 := by
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (v (γ, z) ^ 2)) := by
    intro s hs
    exact measurable_prodMk_left (((Lp.stronglyMeasurable v).measurable.pow_const 2).ennreal_ofReal hs)
  filter_upwards [(lintegral_eq_zero_iff hm).1 h] with z hz
  have hSq : v (γ, z) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
  by_contra hne
  exact (pow_ne_zero 2 hne) (le_antisymm hSq (sq_nonneg _))

private theorem markedWindowSquare_eq_zero_of_tuple {P : PointProcess}
    (v : Lp ℝ 2 (markedCountingMeasure P)) (W : BoundedRegion) {η : Configuration}
    (hη : η ∈ Configuration.Inside W.carrierᶜ) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ W.carrier) (hz : ∀ i, v (η.add (Configuration.ofTuple x), x i) = 0) :
    markedWindowSquare v W (η.add (Configuration.ofTuple x)) = 0 := by
  let γ := η.add (Configuration.ofTuple x)
  unfold markedWindowSquare
  change (∫⁻ z, ENNReal.ofReal (v (γ, z) ^ 2) ∂(γ.restrict W.carrier W.measurable).measure) = 0
  rw [show γ.restrict W.carrier W.measurable = Configuration.ofTuple x from restrict_glueTuple W η hη x hx]
  change (∫⁻ z, ENNReal.ofReal (v (γ, z) ^ 2) ∂(∑ i, Measure.dirac (x i))) = 0
  rw [lintegral_finsetSum_measure]
  simp [lintegral_dirac, γ, hz]

set_option maxHeartbeats 500000 in
/-- Marked gradient limits above the zero configuration observable vanish. -/
theorem sineBeta_zero_markedGradient_limit (β : ℝ) (hβ : 0 < β)
    (F : ℕ → CoreFunction (sineBetaLaw β hβ))
    (v : Lp ℝ 2 (markedCountingMeasure (sineBetaLaw β hβ)))
    (hL2 : Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 0))
    (hGrad : Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v)) : v = 0 := by
  let P := sineBetaLaw β hβ
  obtain ⟨Γ, hΓ⟩ := sineBetaLaw_hasPaperDisintegration β hβ
  let K := fun n : ℕ => Γ.window (extremalityBox (n + 1))
  obtain ⟨s, _, _, hCond⟩ := exists_subseq_ae_forall_conditional_lintegral_tendsto_zero
    (κ := K) (fun n => hΓ.isFixedKernelGibbs (extremalityBox (n + 1)))
    (fun n => measurable_markedCoreDiscrepancy (F n) v)
    (tendsto_lintegral_markedCoreDiscrepancy_zero F hL2 hGrad)
  apply markedGradient_eq_zero_of_windows v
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
  have hMeas : MeasurableSet {γ | markedWindowSquare v W γ = 0} :=
    measurableSet_eq_fun (measurable_markedWindowSquare v W) measurable_const
  have hSquared : ∀ᵐ γ ∂(P : Measure Configuration).bind (Γ.window W),
      markedWindowSquare v W γ = 0 := by
    apply Measure.ae_comp_of_ae_ae hMeas
    filter_upwards [hRegular, hCond] with γ hγ hConv
    obtain ⟨n, ρ, _, _, _, hLaw, hAC, _, hLower⟩ := hγ
    let η := W.exterior γ
    let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
    let ν := (labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y))
    have hη : η ∈ Configuration.Inside W.carrierᶜ := Configuration.restrict_inside γ W.measurable.compl
    have hg : Measurable g := measurable_glueTuple η n
    have hConv' : Tendsto (fun k => ∫⁻ x, markedCoreDiscrepancy (F (s k)) v (g x) ∂ν)
        atTop (𝓝 0) := by
      have h := hConv m
      change Tendsto (fun k => ∫⁻ ζ, markedCoreDiscrepancy (F (s k)) v ζ ∂Γ.window W γ)
        atTop (𝓝 0) at h
      rw [show Γ.window W γ = ν.map g from hLaw] at h
      simpa only [lintegral_map (measurable_markedCoreDiscrepancy _ _) hg] using h
    have hTupleConv : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (((F (s k)).toFun (g x)) ^ 2) +
        ∑ i, ENNReal.ofReal ((particleGradient (F (s k)).toFun (g x) (x i) - v (g x, x i)) ^ 2) ∂ν)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv' (fun _ => bot_le)
        (fun k => lintegral_mono (marked_tuple_discrepancy_le (F (s k)) v η))
    have hZero := ae_marked_eq_zero_of_regularSector_discrepancy (fun k => F (s k))
      W hr hW η hη ρ hLower v (Lp.stronglyMeasurable v).measurable hTupleConv
    rw [show Γ.window W γ = ν.map g from hLaw]
    apply (ae_map_iff hg.aemeasurable hMeas).2
    filter_upwards [hZero, hAC.ae_le (ae_labelledInteriorVolume_coord W n (ae_restrict_mem W.measurable))]
      with x hx hxW
    exact markedWindowSquare_eq_zero_of_tuple v W hη x hxW hx
  rw [hΓ.isFixedKernelGibbs W] at hSquared
  exact hSquared.mono fun γ h => ae_marked_zero_of_windowSquare_eq_zero v W γ h

/-- Closability of the exact smooth local form, by local sector derivatives. -/
theorem sineBeta_coreFormClosable (β : ℝ) (hβ : 0 < β) : CoreFormClosable (sineBetaLaw β hβ) :=
  coreFormClosable_of_zero_marked_gradient_limits (sineBeta_zero_markedGradient_limit β hβ)

end SineBetaTailTriviality

end
