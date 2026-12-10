module

public import SineBetaMom.HyperbolicEndpointPearson
import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SineBetaMom

/-- The endpoint density for a Pearson variable shifted by `x` and scaled
by a positive height `y`. -/
noncomputable def cjPearsonAffineDensity (m x y r : ℝ) : ℝ :=
  y⁻¹ * cjPearsonDensity m ((r-x)/y)

theorem map_cjPearsonLaw_affine (m x : ℝ) {y : ℝ} (hy : 0 < y) :
    (cjPearsonLaw m).map (fun z => x+y*z) =
      volume.withDensity (fun r => ENNReal.ofReal (cjPearsonAffineDensity m x y r)) := by
  let scale := MeasurableEquiv.mulLeft₀ y hy.ne'
  let shift := MeasurableEquiv.addLeft x
  let e := scale.trans shift
  have hM : Measurable (fun r => ENNReal.ofReal (cjPearsonDensity m r)) := by
    unfold cjPearsonDensity
    fun_prop
  have hScale : (volume : Measure ℝ).map scale = ENNReal.ofReal y⁻¹ • volume := by
    simpa only [scale, MeasurableEquiv.coe_mulLeft₀, abs_of_pos (inv_pos.mpr hy)] using
      Real.map_volume_mul_left hy.ne'
  have hShift : (volume : Measure ℝ).map shift = volume := map_add_left_eq_self (μ := volume) x
  have hVol : (volume : Measure ℝ).map e = ENNReal.ofReal y⁻¹ • volume := by
    change volume.map (shift ∘ scale) = _
    rw [← Measure.map_map shift.measurable scale.measurable, hScale,
      Measure.map_smul _ shift.measurable.aemeasurable, hShift]
  have hInv (r : ℝ) : e.symm r = (r-x)/y := by
    change y⁻¹ * (-x+r) = _
    rw [div_eq_mul_inv]
    ring
  change (volume.withDensity (fun r => ENNReal.ofReal (cjPearsonDensity m r))).map e = _
  rw [map_withDensity_chartEquiv e volume hM, hVol, withDensity_smul_measure,
    ← withDensity_smul _ (hM.comp e.symm.measurable)]
  apply congrArg (volume.withDensity)
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hInv, cjPearsonAffineDensity,
    ENNReal.ofReal_mul (inv_nonneg.mpr hy.le)]

/-- The affine endpoint distribution for the real-tilt reference started
from horizontal position `x` and positive height `y`. -/
theorem hasLaw_hyperbolicBrownianEndpoint_affine_of_inverseGamma {μB μW : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μW)
    (β : ℝ) {δ : ℝ} (hδ : -1/2 < δ)
    (hClock : μB.map (fun b : OneSidedRealPath => hyperbolicTotalClock (δ+1/2) (extendOneSidedPath b)) =
      (gammaMeasure (δ+1/2) 1).map (fun g : ℝ => (2*g)⁻¹))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasLaw (fun p : OneSidedRealPath × OneSidedRealPath => x + y*(hyperbolicBrownianDiracPath β δ p).endpoint)
      (volume.withDensity (fun r => ENNReal.ofReal (cjPearsonAffineDensity (δ+1) x y r))) (μB.prod μW) := by
  have hAffine : HasLaw (fun q : ℝ => x+y*q)
      (volume.withDensity (fun r => ENNReal.ofReal (cjPearsonAffineDensity (δ+1) x y r)))
      (cjPearsonLaw (δ+1)) := ⟨by fun_prop, map_cjPearsonLaw_affine _ x hy⟩
  exact hAffine.comp (hasLaw_hyperbolicBrownianEndpoint_of_inverseGamma hW β hδ hClock)

/-- For an arbitrary measurable state independent of the future centered
Pearson endpoint, the joint law has the stated affine conditional density.
The rectangle identity retains the full state variable. -/
theorem map_cjPearsonEndpoint_affine_joint_apply_rectangle {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] (η : Measure D) {μ : Measure Ω} [SFinite μ]
    {Q : Ω → ℝ} (hQ : Measurable Q) {m : ℝ} (hLaw : HasLaw Q (cjPearsonLaw m) μ)
    {x y : D → ℝ} (hX : Measurable x) (hY : Measurable y) (hPos : ∀ᵐ d ∂η, 0 < y d)
    {A : Set D} {S : Set ℝ} (hA : MeasurableSet A) (hS : MeasurableSet S) :
    ((η.prod μ).map (fun q : D × Ω => (q.1, x q.1 + y q.1*Q q.2))) (A ×ˢ S) =
      ∫⁻ d in A, (∫⁻ r in S, ENNReal.ofReal (cjPearsonAffineDensity m (x d) (y d) r)) ∂η := by
  let F (q : D × Ω) := (q.1, x q.1 + y q.1*Q q.2)
  have hF : Measurable F := measurable_fst.prodMk
    ((hX.comp measurable_fst).add ((hY.comp measurable_fst).mul (hQ.comp measurable_snd)))
  change ((η.prod μ).map F) (A ×ˢ S) = _
  rw [Measure.map_apply hF (hA.prod hS), Measure.prod_apply (hF (hA.prod hS)), ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hPos] with d hd
  by_cases hIn : d ∈ A
  · let H (ω : Ω) := x d+y d*Q ω
    have hPre : Prod.mk d ⁻¹' (F ⁻¹' (A ×ˢ S)) = H ⁻¹' S := by
      ext ω
      simp [F, H, hIn]
    have hL : HasLaw H (volume.withDensity (fun r => ENNReal.ofReal (cjPearsonAffineDensity m (x d) (y d) r))) μ :=
      (show HasLaw (fun z : ℝ => x d+y d*z) _ (cjPearsonLaw m) from
        ⟨by fun_prop, map_cjPearsonLaw_affine m (x d) hd⟩).comp hLaw
    rw [hPre, indicator_of_mem hIn, ← Measure.map_apply_of_aemeasurable hL.aemeasurable hS,
      hL.map_eq, withDensity_apply _ hS]
  · have hPre : Prod.mk d ⁻¹' (F ⁻¹' (A ×ˢ S)) = ∅ := by
      ext ω
      simp [F, hIn]
    rw [hPre, measure_empty, indicator_of_notMem hIn]

end SineBetaMom

end
