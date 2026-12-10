module

public import SineBetaDLR.DLRUniformMovePeriodicComparison
public import SineBetaDLR.DLRFiniteCircularExteriorLimit

/-! The anchored periodic error on a live observed-count fibre. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

private theorem periodicRow_eq_anchoredLine_sub_error {n x y : ℝ} (hn : 0 < n)
    (hx : |x-y| < n) (hy : |-y| < n) (hxy : x-y ≠ 0) (hy0 : y ≠ 0) :
    normalizedPeriodicKernel n (x-y) - normalizedPeriodicKernel n (-y) =
      dlrAnchoredExteriorRow x y - dlrPeriodicCorrection n x y := by
  have h₁ := logKernel_eq_periodicComparison_add_error hn hx
  have h₂ := logKernel_eq_periodicComparison_add_error hn hy
  rw [periodicComparisonKernel, ite_eq_right hxy] at h₁
  rw [periodicComparisonKernel, ite_eq_right (neg_ne_zero.mpr hy0)] at h₂
  unfold dlrAnchoredExteriorRow dlrPeriodicCorrection
  linarith only [h₁,h₂]

/-- The centered periodic row differs from the line row of rank `N` by a
uniformly small exterior correction. The same exterior is used for both rows. -/
theorem abs_finiteCircularExteriorRow_sub_anchor_sub_line_le
    {N : ℕ} (hN : 0 < N) {γ : Configuration}
    (hγ : γ ∈ Configuration.fibre (circularCell N) N)
    {B : ℝ} (hB : 0 ≤ B) (hSize : 4*B ≤ (N : ℝ)) {Λ : Window}
    (hΛ : Λ.carrier ⊆ Icc (-B) B) (h₀ : 0 ∈ Λ.carrier)
    {x : ℝ} (hx : x ∈ Λ.carrier) :
    |finiteCircularExteriorRow N Λ (exteriorCountDatum Λ γ).1 x -
      finiteCircularExteriorRow N Λ (exteriorCountDatum Λ γ).1 0 -
      dlrAnchoredCutoffRow Λ γ N x| ≤ dlrCircularCorrectionEnvelope N B γ := by
  let n : ℝ := N
  let T := circularCell N \ Λ.carrier
  let U := cutoff N \ Λ.carrier
  let d := exteriorCountDatum Λ γ
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hT : MeasurableSet T := measurableSet_Ico.diff Λ.measurable
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Ico _ _).subset sdiff_subset
  have hTae : T =ᵐ[γ.measure] U :=
    ae_eq_set_sdiff (circularCell_ae_eq_cutoff hγ.1) EventuallyEqSet.rfl
  have hBoundX : |x| ≤ B := abs_le.mpr (hΛ hx)
  have hd : d.1.measure.restrict T = γ.measure.restrict T := by
    change (γ.measure.restrict Λ.carrierᶜ).restrict T = _
    rw [Measure.restrict_restrict hT]
    congr 1
    exact inter_eq_left.mpr (fun _ hy => hy.2)
  have hPoint (y : ℝ) (hy : y ∈ T) :
      periodicLogSineKernel n (x-y) - periodicLogSineKernel n (0-y) =
        dlrAnchoredExteriorRow x y - dlrPeriodicCorrection n x y := by
    have hy' : -n/2 ≤ y ∧ y < n/2 := hy.1
    have hAbs : |y| ≤ n/2 := abs_le.mpr ⟨by linarith [hy'.1], hy'.2.le⟩
    have hXY : |x-y| < n := (abs_sub _ _).trans_lt (by linarith)
    have hY : |-y| < n := by rw [abs_neg]; exact hAbs.trans_lt (by linarith)
    have hne : x-y ≠ 0 := sub_ne_zero.mpr (fun he => hy.2 (he ▸ hx))
    have hy0 : y ≠ 0 := fun he => hy.2 (he.symm ▸ h₀)
    have h := periodicRow_eq_anchoredLine_sub_error hn hXY hY hne hy0
    rw [zero_sub]
    unfold normalizedPeriodicKernel at h
    linarith only [h]
  have hInt :
      (∫ y in T, periodicLogSineKernel n (x-y) ∂γ.measure) -
        (∫ y in T, periodicLogSineKernel n (0-y) ∂γ.measure) =
      dlrAnchoredCutoffRow Λ γ N x - ∫ y in T, dlrPeriodicCorrection n x y ∂γ.measure := by
    rw [← integral_sub (γ.integrable_restrict_bounded hT hbT _)
      (γ.integrable_restrict_bounded hT hbT _), setIntegral_congr_fun hT hPoint,
      integral_sub (γ.integrable_restrict_bounded hT hbT _)
        (γ.integrable_restrict_bounded hT hbT _), setIntegral_congr_set hTae]
    rfl
  change |(∫ y, periodicLogSineKernel n (x-y) ∂(d.1.measure.restrict T)) -
    (∫ y, periodicLogSineKernel n (0-y) ∂(d.1.measure.restrict T)) - _| ≤ _
  rw [hd, hInt, sub_sub_cancel_left, abs_neg]
  exact abs_dlrCircularCorrectionIntegral_le hN hγ hB hSize hΛ hBoundX

/-- The actual finite periodic exterior move differs from the source line
cutoff of rank N by a bound uniform over the observed count fibre. The
normalizing constants and the anchoring row cancel in that fibre. -/
theorem abs_finiteCircularExteriorMove_sub_cutoff_le
    {N : ℕ} (hN : 0 < N) {γ η : Configuration}
    (hγ : γ ∈ Configuration.fibre (circularCell N) N)
    {B : ℝ} (hB : 0 ≤ B) (hSize : 4*B ≤ (N : ℝ)) {Λ : Window}
    (hΛ : Λ.carrier ⊆ Icc (-B) B) (h₀ : 0 ∈ Λ.carrier)
    (r : ℕ → Configuration)
    (hη : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hr : r (γ.count Λ.carrier) ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    |finiteCircularExteriorMove N Λ r (exteriorCountDatum Λ γ) η -
      exteriorPotentialCutoff Λ r (fun _ => γ.count Λ.carrier) N
        (γ.restrict Λ.carrierᶜ Λ.measurable.compl) η| ≤
      2 * (γ.count Λ.carrier : ℝ) * dlrCircularCorrectionEnvelope N B γ := by
  let n : ℝ := N
  let j := γ.count Λ.carrier
  let d := exteriorCountDatum Λ γ
  let T := circularCell N \ Λ.carrier
  let U := cutoff N \ Λ.carrier
  let G := dlrAnchoredCutoffRow Λ γ N
  let E := fun x => ∫ y in T, dlrPeriodicCorrection n x y ∂γ.measure
  let ν := γ.measure
  let P := fun x => ∫ y in T, normalizedPeriodicKernel n (x-y) ∂ν
  let c := ∫ y in T, normalizedPeriodicKernel n (-y) ∂ν
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hT : MeasurableSet T := measurableSet_Ico.diff Λ.measurable
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Ico _ _).subset sdiff_subset
  have hΛCut : Λ.carrier ⊆ cutoff N := by
    intro x hx
    change -n/2 ≤ x ∧ x ≤ n/2
    exact ⟨by linarith [(hΛ hx).1], by linarith [(hΛ hx).2]⟩
  have hTae : T =ᵐ[ν] U :=
    ae_eq_set_sdiff (circularCell_ae_eq_cutoff hγ.1) EventuallyEqSet.rfl
  have hRow (x : ℝ) (hx : x ∈ Λ.carrier) : P x = G x - E x + c := by
    have hξ : |x| ≤ B := abs_le.mpr (hΛ hx)
    have hRow (y : ℝ) (hy : y ∈ T) :
        normalizedPeriodicKernel n (x-y) =
          dlrAnchoredExteriorRow x y - dlrPeriodicCorrection n x y +
            normalizedPeriodicKernel n (-y) := by
      have hy' : -n/2 ≤ y ∧ y < n/2 := hy.1
      have hAbs : |y| ≤ n/2 := abs_le.mpr ⟨by linarith [hy'.1], hy'.2.le⟩
      have hXY : |x-y| < n := (abs_sub _ _).trans_lt (by linarith)
      have hY : |-y| < n := by rw [abs_neg]; exact hAbs.trans_lt (by linarith)
      have hne : x-y ≠ 0 := sub_ne_zero.mpr (fun he => hy.2 (he ▸ hx))
      have hy0 : y ≠ 0 := fun he => hy.2 (he.symm ▸ h₀)
      linarith only [periodicRow_eq_anchoredLine_sub_error hn hXY hY hne hy0]
    have h := setIntegral_congr_fun hT hRow (μ := ν)
    rw [integral_add, integral_sub] at h
    · have hG : (∫ y in T, dlrAnchoredExteriorRow x y ∂ν) = G x :=
        setIntegral_congr_set hTae
      rw [hG] at h
      exact h
    · exact γ.integrable_restrict_bounded hT hbT _
    · exact γ.integrable_restrict_bounded hT hbT _
    · exact γ.integrable_restrict_bounded hT hbT _
    · exact γ.integrable_restrict_bounded hT hbT _
  have hIntegrate (ζ : Configuration) :
      (∫ x in Λ.carrier, P x ∂ζ.measure) =
        (∫ x in Λ.carrier, G x ∂ζ.measure) - (∫ x in Λ.carrier, E x ∂ζ.measure) +
          (ζ.measure Λ.carrier).toReal*c := by
    rw [setIntegral_congr_fun Λ.measurable hRow,
      integral_add (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _)
        (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _),
      integral_sub (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _)
        (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _),
      setIntegral_const, smul_eq_mul, measureReal_def]
  rw [finiteCircularExteriorMove_eq_normalized N Λ r d hη hr,
    exteriorPotentialCutoff, ite_eq_left ⟨⟨by omega, hΛCut⟩, hη⟩,
    truncatedMove_glued_reference Λ N η γ (r j) hr.1,
    truncatedMove_eq_dlrAnchoredCutoffRow N hη, truncatedMove_eq_dlrAnchoredCutoffRow N hr]
  have hd : d.1.measure.restrict T = γ.measure.restrict T := by
    change (γ.measure.restrict Λ.carrierᶜ).restrict T = _
    rw [Measure.restrict_restrict hT]
    congr 1
    exact inter_eq_left.mpr (fun _ hy => hy.2)
  change |((∫ x in Λ.carrier, ∫ y, normalizedPeriodicKernel n (x-y) ∂(d.1.measure.restrict T)
    ∂η.measure) - (∫ x in Λ.carrier, ∫ y, normalizedPeriodicKernel n (x-y) ∂(d.1.measure.restrict T)
      ∂(r j).measure)) - ((_ - _) - (_ - _))| ≤ _
  rw [hd]
  change |((∫ x in Λ.carrier, P x ∂η.measure) - (∫ x in Λ.carrier, P x ∂(r j).measure)) -
    (((∫ x in Λ.carrier, G x ∂η.measure) - ∫ x in Λ.carrier, G x ∂γ.measure) -
      ((∫ x in Λ.carrier, G x ∂(r j).measure) - ∫ x in Λ.carrier, G x ∂γ.measure))| ≤ _
  rw [hIntegrate η, hIntegrate (r j), hη.2, hr.2]
  have hCancel :
      (∫ x in Λ.carrier, G x ∂η.measure) - (∫ x in Λ.carrier, E x ∂η.measure) +
      (j : ℝ≥0∞).toReal*c -
        ((∫ x in Λ.carrier, G x ∂(r j).measure) - (∫ x in Λ.carrier, E x ∂(r j).measure) +
          (j : ℝ≥0∞).toReal*c) -
        (((∫ x in Λ.carrier, G x ∂η.measure) - ∫ x in Λ.carrier, G x ∂γ.measure) -
          ((∫ x in Λ.carrier, G x ∂(r j).measure) - ∫ x in Λ.carrier, G x ∂γ.measure)) =
        (∫ x in Λ.carrier, E x ∂(r j).measure) - ∫ x in Λ.carrier, E x ∂η.measure := by ring
  rw [hCancel]
  have hBounds (ζ : Configuration) (hζ : ζ ∈ Configuration.fibre Λ.carrier j) :
      |∫ x in Λ.carrier, E x ∂ζ.measure| ≤ dlrCircularCorrectionEnvelope N B γ * (j : ℝ) := by
    have hFin : ζ.measure Λ.carrier < ⊤ := by rw [hζ.2]; exact ENNReal.natCast_lt_top _
    have h := norm_setIntegral_le_of_norm_le_const (f := E) hFin (fun x hx => by
      rw [Real.norm_eq_abs]
      exact abs_dlrCircularCorrectionIntegral_le hN hγ hB hSize hΛ (abs_le.mpr (hΛ hx)))
    rw [Real.norm_eq_abs, measureReal_def, hζ.2, ENNReal.toReal_natCast] at h
    exact h
  apply (abs_sub _ _).trans
  exact (add_le_add (hBounds _ hr) (hBounds _ hη)).trans_eq (by dsimp [j]; ring)

end

end SineBetaDLR

end
