module

public import SineBetaDLR.AveragedDivergence
public import SineBetaDLR.FiniteEnergyMeanBounds
public import SineBetaDLR.WeakFieldConstraints

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

open StationaryFieldAverages.HorizontalAction

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- A finite joint time-and-strip square integral gives an L² fibre on the
support of any weak test contained in that strip. -/
theorem ae_memLp_averagedFieldIntegrand_on_test (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) {ε r R : ℝ} (hR : 0 < R)
    {φ : Plane → ℝ} (hS : tsupport φ ⊆ strip r)
    (hIntegral : (∫⁻ γ, ∫⁻ X in strip r, ∫⁻ t,
      ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2) ∂timeLaw R
      ∂volume ∂(P : Measure Configuration)) < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      MemLp (fun z : Plane × ℝ => averagedFieldIntegrand q g G ε ((γ,z.1),z.2)) 2
        (((volume : Measure Plane).restrict (tsupport φ)).prod (timeLaw R)) := by
  let := timeLaw_probability hR
  let F := averagedFieldIntegrand q g G ε
  let ν := (volume : Measure Plane).restrict (strip r)
  let τ := timeLaw R
  have hm : Measurable F := measurable_averagedFieldIntegrand q hg hG ε
  have hmJ : Measurable (fun p : Configuration × Plane => ∫⁻ t,
      ENNReal.ofReal (‖F (p,t)‖ ^ 2) ∂τ) :=
    (hm.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hmK : Measurable (fun γ : Configuration => ∫⁻ X, ∫⁻ t,
      ENNReal.ofReal (‖F ((γ,X),t)‖ ^ 2) ∂τ ∂ν) := hmJ.lintegral_prod_right'
  have ha := ae_lt_top' hmK.aemeasurable hIntegral.ne
  filter_upwards [ha] with γ hγ
  let Fγ := fun z : Plane × ℝ => F ((γ,z.1),z.2)
  have hM : Measurable Fγ := hm.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hf : MemLp Fγ 2 (ν.prod τ) := by
    apply memLp_two_of_sq_lintegral hM
    rw [lintegral_prod _ ((hM.norm.pow_const 2).ennreal_ofReal).aemeasurable]
    exact hγ
  exact hf.mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set (volume : Measure Plane) hS) le_rfl)

/-- The actual weak test functional of the averaged field equals the
source charge weighted by the retained time mass. -/
theorem weakDivergenceFunctional_averagedFieldMean (P : PointProcess) (hS : IsStationary P)
    (hq₂ : q < 2) {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {n : ℕ} {r R : ℝ} (hr : 0 < R)
    (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ) (hB : ∀ γ, ‖b γ‖ ≤ M)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (hSupp : tsupport φ ⊆ strip r)
    (hTime : (∫⁻ γ, ∫⁻ X in strip r, ∫⁻ t,
      ENNReal.ofReal (‖averagedFieldIntegrand q g (selectedCutoffGood q n) selectedFieldCutoff
        ((γ, X), t)‖ ^ 2) ∂timeLaw R ∂volume ∂(P : Measure Configuration)) < ⊤)
    (hF : MemLp (averagedFieldMean q g (selectedCutoffGood q n) selectedFieldCutoff R)
      2 (fieldStripMeasure P r)) :
    weakDivergenceFunctional (P : Measure Configuration) r b hb M hB φ
      (hφ.of_le (by norm_num)) hc (hF.toLp _) =
      ∫ γ, averagedGoodWeight q g (selectedCutoffGood q n) R γ *
        (b γ * smearedChargeRHS selectedFieldCutoff φ γ) ∂(P : Measure Configuration) := by
  let G := selectedCutoffGood q n
  have hG := measurableSet_selectedCutoffGood q n
  have hD : ∀ᵐ γ ∂(P : Measure Configuration), ∀ᵐ t ∂timeLaw R,
      selectedFieldPair q g (γ.translate (-t)) ∈ G →
        DivergenceCompatible (γ.translate (-t))
          (fun X => borelLocalFieldRepresentative q (g (γ.translate (-t)), X)) :=
    stationary_ae_good_selected_divergence q P hS hg hG
      (Eventually.of_forall fun γ hγ => hγ.1) hr
  have hL := ae_memLp_averagedFieldIntegrand_on_test q P hg hG hr hSupp hTime
  have he := weakDivergenceFunctional_eq_iterated (P : Measure Configuration) r b hb M hB φ
    (hφ.of_le (by norm_num)) hc hSupp hF
  apply he.trans
  apply integral_congr_ae
  filter_upwards [hD, hL] with γ hγD hγL
  have hε : 0 < selectedFieldCutoff := by norm_num [selectedFieldCutoff]
  rw [averagedFieldMean_smeared_pairing q G hε hr hq₂ γ hφ hc hγD hγL]
  ring

end

end SineBetaDLR

end
