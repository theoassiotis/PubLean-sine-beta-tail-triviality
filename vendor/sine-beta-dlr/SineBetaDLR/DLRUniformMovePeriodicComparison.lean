module

public import SineBetaDLR.DLRUniformMove
public import SineBetaDLR.DLRUniformMovePeriodicError
public import SineBetaDLR.CircularArcVarianceFromCumulative

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

private theorem center_to_right_farSide (N : ℕ) (t : ℝ) :
    dlrFarSide .right (-(N : ℝ)/2) t =
      Icc (-(N : ℝ)/2) (t-(N : ℝ)/2) := by
  unfold dlrFarSide
  rw [show -(N : ℝ)/2+t=t-(N : ℝ)/2 by ring]

private theorem whole_right_farSide_eq_cutoff (N : ℕ) :
    dlrFarSide .right (-(N : ℝ)/2) (N : ℝ) = cutoff N := by
  rw [center_to_right_farSide, cutoff]
  congr 1
  ring

private theorem circularCell_subset_cutoff (N : ℕ) : circularCell N ⊆ cutoff N := by
  exact Ico_subset_Icc_self

private theorem no_upper_cell_atom {N : ℕ} {γ : Configuration}
    (hγ : γ ∈ Configuration.Inside (circularCell N)) :
    γ.measure {(N : ℝ)/2} = 0 := by
  apply measure_mono_null _ hγ
  rintro x hx
  have he : x = (N : ℝ)/2 := hx
  rw [he]
  exact fun h => (lt_irrefl _ h.2)

theorem circularCell_ae_eq_cutoff {N : ℕ} {γ : Configuration}
    (hγ : γ ∈ Configuration.Inside (circularCell N)) :
    circularCell N =ᵐ[γ.measure] cutoff N :=
  Ico_ae_eq_Icc' (no_upper_cell_atom hγ)

private theorem fibre_cutoff_of_cell_fibre {N : ℕ} {γ : Configuration}
    (hγ : γ ∈ Configuration.fibre (circularCell N) N) :
    γ ∈ Configuration.fibre (cutoff N) N := by
  refine ⟨measure_mono_null (compl_subset_compl.mpr (circularCell_subset_cutoff N)) hγ.1, ?_⟩
  exact (measure_congr (circularCell_ae_eq_cutoff hγ.1)).symm.trans hγ.2

private theorem norm_setIntegral_periodicCorrection_volume {N : ℕ} (hN : 0 < N)
    {B x : ℝ} (hB : 0 ≤ B) (hsize : 4*B ≤ (N : ℝ)) (hx : |x| ≤ B) :
    |∫ y in cutoff N, dlrPeriodicCorrection N x y| ≤
      dlrPeriodicCurvatureBound N * B^2 * (N : ℝ) := by
  let n : ℝ := N
  let R : ℝ := n/2
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hR : 0 ≤ R := by positivity
  let f := dlrPeriodicCorrection n x
  let ℓ := fun y : ℝ => x * deriv (periodicErrorPotential n) (-y)
  have hOdd : (fun y => ℓ (-y)) = fun y => -ℓ y := by
    funext y
    simp only [ℓ, neg_neg, periodicErrorDeriv_odd, mul_neg, neg_neg]
  have hLinZero : (∫ y in cutoff N, ℓ y) = 0 := by
    change (∫ y in Icc (-n/2) R, ℓ y) = 0
    rw [show -n/2 = -R by dsimp [R]; ring,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) ℓ
    rw [hOdd, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have hI : cutoff N = Icc (-R) R := by
    unfold cutoff
    dsimp [n,R]
    congr 1
    ring
  have hBound (y : ℝ) (hy : y ∈ cutoff N) : |y| ≤ n/2 := by
    rw [hI] at hy
    exact abs_le.mpr hy
  have hCf : ContinuousOn f (cutoff N) := fun y hy =>
    (hasDerivAt_dlrPeriodicCorrection hn hB hsize hx (hBound y hy)).continuousAt.continuousWithinAt
  have hCℓ : ContinuousOn ℓ (cutoff N) := by
    intro y hy
    have hny : |-y| < n := by rw [abs_neg]; linarith [hBound y hy]
    have h : ContinuousAt (fun t : ℝ => -t) y := continuous_neg.continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ((differentiableAt_dlrPeriodicErrorDeriv hn hny).continuousAt.comp h).const_mul x
  have hC : IsCompact (cutoff N) := isCompact_Icc
  have hf := hCf.integrableOn_compact (μ := (volume : Measure ℝ)) hC
  have hℓ := hCℓ.integrableOn_compact (μ := (volume : Measure ℝ)) hC
  have hMass : (volume : Measure ℝ) (cutoff N) = ENNReal.ofReal n := by
    rw [hI, Real.volume_Icc]
    congr 1
    dsimp [R]
    ring
  change |∫ y in cutoff N, f y| ≤ _
  rw [← sub_zero (∫ y in cutoff N, f y), ← hLinZero, ← integral_sub hf hℓ]
  have hb := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := cutoff N) (f := fun y => f y-ℓ y)
    (C := dlrPeriodicCurvatureBound n * B^2) (by rw [hMass]; exact ENNReal.ofReal_lt_top)
    (fun y hy => by rw [Real.norm_eq_abs]; exact
      abs_dlrPeriodicCorrection_sub_linear_le hn hB hsize hx (hBound y hy))
  rw [Real.norm_eq_abs, measureReal_def, hMass, ENNReal.toReal_ofReal hn.le] at hb
  exact hb

/-- The absolute cumulative discrepancy over one complete finite cell, using
the ordinary line count based at the left endpoint. -/
def dlrCircularCellDiscrepancyIntegral (N : ℕ) (γ : Configuration) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (N : ℝ), |dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t)|

theorem measurable_dlrCircularCellDiscrepancyIntegral (N : ℕ) :
    Measurable (dlrCircularCellDiscrepancyIntegral N) := by
  have h := (measurable_dlrFarSideDiscrepancy .right (-(N : ℝ)/2)).norm
  have hInt := h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc 0 (N : ℝ)))
  unfold dlrCircularCellDiscrepancyIntegral
  have hme := hInt.measurable
  simp only [Real.norm_eq_abs] at hme
  convert hme using 1

theorem dlrCircularCellDiscrepancyIntegral_nonneg (N : ℕ) (γ : Configuration) :
    0 ≤ dlrCircularCellDiscrepancyIntegral N γ := by
  apply integral_nonneg
  intro t
  exact abs_nonneg _

theorem integrable_dlrFarSideDiscrepancy_norm_cell (N : ℕ) (γ : Configuration) :
    IntegrableOn (fun t => |dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t)|)
      (Ioc 0 (N : ℝ)) := by
  let C := dlrFarSideCount .right (-(N : ℝ)/2) γ (N : ℝ) + (N : ℝ)
  have hm : Measurable (fun t => ‖dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t)‖) :=
    ((measurable_dlrFarSideDiscrepancy .right (-(N : ℝ)/2)).comp
      (measurable_const.prodMk measurable_id)).norm
  apply (integrableOn_const (by simp : volume (Ioc (0 : ℝ) (N : ℝ)) ≠ ⊤) (C := C)).mono'
  · simpa only [Real.norm_eq_abs] using hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hCount := monotone_dlrFarSideCount .right (-(N : ℝ)/2) γ ht.2
    have hCnt : 0 ≤ dlrFarSideCount .right (-(N : ℝ)/2) γ t := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_abs]
    have he := abs_sub (dlrFarSideCount .right (-(N : ℝ)/2) γ t) t
    rw [abs_of_nonneg hCnt, abs_of_nonneg ht.1.le] at he
    exact he.trans (add_le_add hCount ht.2)

private theorem dlrWholeCellCorrection_centered_eq {N : ℕ} (hN : 0 < N)
    {γ : Configuration} (hγ : γ ∈ Configuration.fibre (circularCell N) N)
    {B x : ℝ} (hB : 0 ≤ B) (hsize : 4*B ≤ (N : ℝ)) (hx : |x| ≤ B) :
    (∫ y in cutoff N, dlrPeriodicCorrection N x y ∂γ.measure) -
      (∫ y in cutoff N, dlrPeriodicCorrection N x y) =
      -∫ t in Ioc (0 : ℝ) (N : ℝ),
        dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t) *
          (deriv (periodicErrorPotential N) (- (t - (N : ℝ)/2)) -
            deriv (periodicErrorPotential N) (x-(t-(N : ℝ)/2))) := by
  let n : ℝ := N
  let R := n/2
  have hn : 0 < n := Nat.cast_pos.mpr hN
  let f := fun t => dlrPeriodicCorrection n x (t-R)
  let df := fun t => deriv (periodicErrorPotential n) (-(t-R)) -
      deriv (periodicErrorPotential n) (x-(t-R))
  obtain ⟨v₀, hRep₀⟩ := Configuration.exists_tuple_of_mem_fibre
    (show MeasurableSet (cutoff N) from measurableSet_Icc) (fibre_cutoff_of_cell_fibre hγ)
  let v : Fin N → ℝ := fun i => v₀ i
  have hv (i : Fin N) : v i ∈ cutoff N := (v₀ i).property
  have hRep : Configuration.ofTuple v = γ :=
    hRep₀
  let z : Fin N → ℝ := fun i => v i+R
  have hz (i : Fin N) : z i ∈ Icc 0 n := by
    have hvi := hv i
    change -(N : ℝ)/2 ≤ v i ∧ v i ≤ (N : ℝ)/2 at hvi
    dsimp [z, R,n]
    exact ⟨by linarith [hvi.1], by linarith [hvi.2]⟩
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 n) : |t-R| ≤ n/2 := by
    dsimp [R]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 n) : HasDerivAt f (df t) t := by
    have h := (hasDerivAt_dlrPeriodicCorrection hn hB hsize hx (hAbs t ht)).comp t
      ((hasDerivAt_id t).sub_const R)
    convert h using 1
    · rfl
    · simp only [df, mul_one]
  have hF : ContinuousOn f (Icc 0 n) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have hDf : ContinuousOn df (Icc 0 n) := by
    intro t ht
    have hy₀ : |-(t-R)| < n := by rw [abs_neg]; exact (hAbs t ht).trans_lt (by linarith)
    have hxy : |x-(t-R)| < n := (abs_sub _ _).trans_lt (by linarith [hAbs t ht])
    apply ContinuousAt.continuousWithinAt
    have h₁ : ContinuousAt (fun u : ℝ => -(u-R)) t :=
      ((continuous_id.sub continuous_const).neg).continuousAt
    have h₂ : ContinuousAt (fun u : ℝ => x-(u-R)) t :=
      (continuous_const.sub (continuous_id.sub continuous_const)).continuousAt
    exact ((differentiableAt_dlrPeriodicErrorDeriv hn hy₀).continuousAt.comp'
      (f := fun u : ℝ => -(u-R)) h₁).sub
      ((differentiableAt_dlrPeriodicErrorDeriv hn hxy).continuousAt.comp'
        (f := fun u : ℝ => x-(u-R)) h₂)
  have hSum := sum_sub_background_eq_cumulative (c := 1) z hn.le hz hF hDf
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hClosed : (γ.restrict (cutoff N) measurableSet_Icc) = γ := by
    apply Configuration.ext_measure
    exact Measure.restrict_eq_self_of_ae_mem (fibre_cutoff_of_cell_fibre hγ).1
  have hAtom : (∫ y in cutoff N, dlrPeriodicCorrection n x y ∂γ.measure) = ∑ i, f (z i) := by
    change (∫ y, dlrPeriodicCorrection n x y ∂(γ.restrict (cutoff N) measurableSet_Icc).measure) = _
    rw [hClosed, ← hRep, Configuration.integral_ofTuple]
    exact Finset.sum_congr rfl fun i _ => by dsimp [f,z]; rw [add_sub_cancel_right]
  have hVol : (∫ y in cutoff N, dlrPeriodicCorrection n x y) = ∫ t in (0 : ℝ)..n, f t := by
    have hComp := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := n)
      (dlrPeriodicCorrection n x) R
    rw [zero_sub, show n-R = R by dsimp [R]; ring,
      intervalIntegral.integral_of_le (by dsimp [R]; linarith : -R ≤ R), ← integral_Icc_eq_integral_Ioc] at hComp
    exact (by
      change (∫ y in Icc (-n/2) R, dlrPeriodicCorrection n x y) = _
      rw [show -n/2 = -R by dsimp [R]; ring]
      exact hComp.symm)
  rw [hAtom, hVol, ← one_mul (∫ t in (0 : ℝ)..n, f t), hSum, sub_zero, one_mul,
    show (N : ℝ)-n=0 by dsimp [n]; ring, mul_zero, zero_sub, intervalIntegral.integral_of_le hn.le]
  congr 1
  apply integral_congr_ae
  have hrepSide : Configuration.ofTuple v =
      γ.restrict (dlrFarSide .right (-n/2) n) (measurableSet_dlrFarSide .right (-n/2) n) := by
    apply Configuration.ext_measure
    change (Configuration.ofTuple v).measure =
      γ.measure.restrict (dlrFarSide .right (-n/2) n)
    rw [whole_right_farSide_eq_cutoff, ← show (γ.restrict (cutoff N) measurableSet_Icc).measure =
      γ.measure.restrict (cutoff N) from rfl, hClosed, hRep]
  have hvSide (i : Fin N) : v i ∈ dlrFarSide .right (-n/2) n := by
    rw [whole_right_farSide_eq_cutoff]; exact hv i
  filter_upwards [dlrFarSideDiscrepancy_eq_tuple_ae .right γ v hvSide hrepSide] with t ht
  rw [ht]
  have hz' : (fun i => dlrOutwardCoordinate .right (-n/2) (v i)) = z := by
    funext i
    dsimp [dlrOutwardCoordinate, z, R]
    ring
  rw [hz', sub_zero, one_mul]

/-- A measurable uniform envelope for the finite periodic-versus-line
exterior difference. The first term is the discrepancy integral of the
whole cell, and the second controls the background and the removed window. -/
def dlrCircularCorrectionEnvelope (N : ℕ) (B : ℝ) (γ : Configuration) : ℝ :=
  dlrPeriodicCurvatureBound N * B * dlrCircularCellDiscrepancyIntegral N γ +
    3 * dlrPeriodicCurvatureBound N * B^2 * (N : ℝ)

theorem measurable_dlrCircularCorrectionEnvelope (N : ℕ) (B : ℝ) :
    Measurable (dlrCircularCorrectionEnvelope N B) :=
  ((measurable_dlrCircularCellDiscrepancyIntegral N).const_mul _).add_const _

theorem dlrCircularCorrectionEnvelope_nonneg (N : ℕ) {B : ℝ} (hB : 0 ≤ B) (γ : Configuration) :
    0 ≤ dlrCircularCorrectionEnvelope N B γ := by
  unfold dlrCircularCorrectionEnvelope
  positivity [dlrPeriodicCurvatureBound_nonneg (N : ℝ), dlrCircularCellDiscrepancyIntegral_nonneg N γ]

/-- Deterministic exterior error, uniform over all local test positions in
the fixed window. It uses the literal finite half-open cell. -/
theorem abs_dlrCircularCorrectionIntegral_le {N : ℕ} (hN : 0 < N)
    {γ : Configuration} (hγ : γ ∈ Configuration.fibre (circularCell N) N)
    {B x : ℝ} (hB : 0 ≤ B) (hsize : 4*B ≤ (N : ℝ)) {Λ : Window}
    (hΛ : Λ.carrier ⊆ Icc (-B) B) (hx : |x| ≤ B) :
    |∫ y in circularCell N \ Λ.carrier, dlrPeriodicCorrection N x y ∂γ.measure| ≤
      dlrCircularCorrectionEnvelope N B γ := by
  let n : ℝ := N
  let R := n/2
  let μ := γ.measure
  let f := dlrPeriodicCorrection n x
  let D := dlrFarSideDiscrepancy .right (-(N : ℝ)/2)
  let U := Ioc (0 : ℝ) (N : ℝ)
  let bnd := dlrPeriodicCurvatureBound n * B
  let df := fun t => deriv (periodicErrorPotential n) (-(t-R)) -
      deriv (periodicErrorPotential n) (x-(t-R))
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hΛCut : Λ.carrier ⊆ circularCell N := by
    intro y hy
    exact ⟨by linarith [(hΛ hy).1], by linarith [(hΛ hy).2]⟩
  have hi := γ.integrable_restrict_bounded (S := circularCell N) measurableSet_Ico
    (Metric.isBounded_Ico _ _) f
  have hRel := dlrWholeCellCorrection_centered_eq hN hγ hB hsize hx
  change (∫ y in cutoff N, f y ∂μ) - (∫ y in cutoff N, f y) =
    -∫ t in U, D (γ,t) * df t at hRel
  have hDeriv (t : ℝ) (ht : t ∈ U) : |df t| ≤ bnd := by
    apply abs_dlrPeriodicCorrection_deriv_le hn hB hsize hx
    change t ∈ Ioc 0 n at ht
    dsimp [R]
    apply abs_le.mpr
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hAbsInt : IntegrableOn (fun t => |D (γ,t)|) U :=
    integrable_dlrFarSideDiscrepancy_norm_cell N γ
  have hmDf : Measurable df := by
    exact ((measurable_deriv _).comp ((measurable_id.sub_const R).neg)).sub
      ((measurable_deriv _).comp (measurable_const.sub (measurable_id.sub_const R)))
  have hmD : Measurable (fun t => D (γ,t)) :=
    (measurable_dlrFarSideDiscrepancy .right (-(N : ℝ)/2)).comp
      (measurable_const.prodMk measurable_id)
  have hBd (t : ℝ) (ht : t ∈ U) : |D (γ,t) * df t| ≤ bnd * |D (γ,t)| := by
    rw [abs_mul, mul_comm bnd]
    exact mul_le_mul_of_nonneg_left (hDeriv t ht) (abs_nonneg _)
  have hI : IntegrableOn (fun t => D (γ,t) * df t) U := by
    apply (hAbsInt.const_mul bnd).mono' ((hmD.mul hmDf).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hBd t ht
  have hDisc : |∫ t in U, D (γ,t) * df t| ≤ bnd * dlrCircularCellDiscrepancyIntegral N γ := by
    rw [dlrCircularCellDiscrepancyIntegral, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hI.abs (hAbsInt.const_mul _) measurableSet_Ioc hBd)
  have hLocal : |∫ y in Λ.carrier, f y ∂μ| ≤ 2 * dlrPeriodicCurvatureBound n * B^2 * n := by
    have hMass : μ Λ.carrier ≤ (N : ℝ≥0∞) := (measure_mono hΛCut).trans_eq hγ.2
    have hFin : μ Λ.carrier < ⊤ := lt_of_le_of_lt hMass (ENNReal.natCast_lt_top _)
    have hC := norm_setIntegral_le_of_norm_le_const (f := f) hFin
      (C := 2 * dlrPeriodicCurvatureBound n * B^2) (fun y hy => by
        rw [Real.norm_eq_abs]
        exact abs_dlrPeriodicCorrection_le_inner hn hB hsize hx (abs_le.mpr (hΛ hy)))
    rw [Real.norm_eq_abs] at hC
    have hM := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hMass
    rw [ENNReal.toReal_natCast] at hM
    exact hC.trans (mul_le_mul_of_nonneg_left hM (by positivity [dlrPeriodicCurvatureBound_nonneg n]))
  have hVolume := norm_setIntegral_periodicCorrection_volume hN hB hsize hx
  change |∫ y in circularCell N \ Λ.carrier, f y ∂μ| ≤ _
  rw [setIntegral_sdiff Λ.measurable hi hΛCut,
    setIntegral_congr_set (circularCell_ae_eq_cutoff hγ.1)]
  have he :
      (∫ y in cutoff N, f y ∂μ) - ∫ y in Λ.carrier, f y ∂μ =
        -(∫ t in U, D (γ,t) * df t) + (∫ y in cutoff N, f y) -
          ∫ y in Λ.carrier, f y ∂μ := by linarith only [hRel]
  rw [he]
  calc
    _ ≤ |-(∫ t in U, D (γ,t) * df t) + (∫ y in cutoff N, f y)| +
        |∫ y in Λ.carrier, f y ∂μ| := abs_sub _ _
    _ ≤ _ := by
      have h := abs_add_le (-(∫ t in U, D (γ,t) * df t)) (∫ y in cutoff N, f y)
      rw [abs_neg] at h
      unfold dlrCircularCorrectionEnvelope
      dsimp only [bnd, n, f] at hDisc hLocal
      linarith only [h.trans (add_le_add hDisc hVolume), hLocal]

end

end SineBetaDLR

end
