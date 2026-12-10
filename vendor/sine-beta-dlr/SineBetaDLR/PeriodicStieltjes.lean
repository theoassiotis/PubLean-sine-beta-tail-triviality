module

public import SineBetaDLR.PeriodicComparison
public import SineBetaDLR.CumulativeIntegration
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- The strict cumulative neutral charge of `N` points in `[0,N]`. -/
def tupleDiscrepancy {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : ℝ :=
  tupleCumulative x t - t

/-- Evaluation against the neutral labelled charge, with its exact Lebesgue
background on the cell. -/
def neutralTupleCharge {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, f (x i)) - ∫ t in (0 : ℝ)..(N : ℝ), f t

theorem measurable_tupleDiscrepancy {N : ℕ} (x : Fin N → ℝ) :
    Measurable (tupleDiscrepancy x) := by
  unfold tupleDiscrepancy tupleCumulative
  apply Measurable.sub _ measurable_id
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioi)

theorem norm_tupleDiscrepancy_le {N : ℕ} (x : Fin N → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ)) : ‖tupleDiscrepancy x t‖ ≤ N := by
  have hlow : 0 ≤ tupleCumulative x t := Finset.sum_nonneg (fun _ _ => by
    unfold Set.indicator
    split_ifs <;> norm_num)
  have hupp : tupleCumulative x t ≤ N := by
    calc
      tupleCumulative x t ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        unfold Set.indicator
        split_ifs <;> norm_num)
      _ = N := by simp
  rw [Real.norm_eq_abs, abs_le, tupleDiscrepancy]
  constructor <;> linarith [ht.1, ht.2]

theorem neutralTupleCharge_eq_cumulative {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (N : ℝ)) {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (N : ℝ)))
    (hdf : ContinuousOn df (Icc 0 (N : ℝ)))
    (hd : ∀ t ∈ Ioo 0 (N : ℝ), HasDerivAt f (df t) t) :
    neutralTupleCharge x f =
      -(∫ t in (0 : ℝ)..(N : ℝ), tupleDiscrepancy x t * df t) := by
  have he := sum_sub_background_eq_cumulative x (a := 0) (b := (N : ℝ)) (c := 1)
    (Nat.cast_nonneg N) hx hf hdf hd
  simpa only [one_mul, sub_zero, sub_self, mul_zero, zero_sub,
    neutralTupleCharge, tupleDiscrepancy] using he

private theorem continuous_difference_bound {N : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ Icc 0 (N : ℝ), ∀ v ∈ Icc 0 (N : ℝ), ‖f (u - v)‖ ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc : IsCompact (Icc (-(N : ℝ)) (N : ℝ))).image hf).isBounded
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro u hu v hv
  exact (hB _ ⟨u - v, ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩, rfl⟩).trans
    (le_max_right _ _)

/-- Compact-cell integrability for the products used in the two integrations
by parts; it justifies every Fubini interchange below. -/
theorem integrable_discrepancy_product_difference {N : ℕ} (x : Fin N → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun p : ℝ × ℝ => tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 * f (p.1 - p.2))
      ((volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ)))) := by
  obtain ⟨B, hB0, hB⟩ := continuous_difference_bound (N := N) hf
  have hm : Measurable (fun p : ℝ × ℝ =>
      tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 * f (p.1 - p.2)) :=
    (((measurable_tupleDiscrepancy x).comp measurable_fst).mul
      ((measurable_tupleDiscrepancy x).comp measurable_snd)).mul
      (hf.measurable.comp (measurable_fst.sub measurable_snd))
  apply (integrable_const ((N : ℝ) * N * B)).mono' hm.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (norm_tupleDiscrepancy_le x ⟨hu.1.le, hu.2⟩)
    (norm_tupleDiscrepancy_le x ⟨hv.1.le, hv.2⟩) (norm_nonneg _)
    (Nat.cast_nonneg N)) (hB u ⟨hu.1.le, hu.2⟩ v ⟨hv.1.le, hv.2⟩)
      (norm_nonneg _) (by positivity)


private theorem integrable_discrepancy_difference {N : ℕ} (x : Fin N → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun p : ℝ × ℝ => tupleDiscrepancy x p.2 * f (p.1 - p.2))
      ((volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ)))) := by
  obtain ⟨B, hB0, hB⟩ := continuous_difference_bound (N := N) hf
  have hm : Measurable (fun p : ℝ × ℝ => tupleDiscrepancy x p.2 * f (p.1 - p.2)) :=
    ((measurable_tupleDiscrepancy x).comp measurable_snd).mul
      (hf.measurable.comp (measurable_fst.sub measurable_snd))
  apply (integrable_const ((N : ℝ) * B)).mono' hm.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [norm_mul]
  exact mul_le_mul (norm_tupleDiscrepancy_le x ⟨hv.1.le, hv.2⟩)
    (hB u ⟨hu.1.le, hu.2⟩ v ⟨hv.1.le, hv.2⟩) (norm_nonneg _) (Nat.cast_nonneg N)

private theorem integrable_discrepancy_row {N : ℕ} (x : Fin N → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    Integrable (fun v => tupleDiscrepancy x v * f (u - v))
      (volume.restrict (Ioc 0 (N : ℝ))) := by
  have hi : IntegrableOn (fun v => f (u - v)) (Ioc 0 (N : ℝ)) volume :=
    (hf.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  apply hi.bdd_mul (measurable_tupleDiscrepancy x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact norm_tupleDiscrepancy_le x ⟨hv.1.le, hv.2⟩

/-- Finite charge evaluation commutes with an integrable cell integral. -/
theorem neutralTupleCharge_integral {N : ℕ} (x : Fin N → ℝ) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((volume.restrict (Ioc 0 (N : ℝ))).prod
      (volume.restrict (Ioc 0 (N : ℝ)))))
    (hrow : ∀ i, Integrable (fun v => F (x i, v)) (volume.restrict (Ioc 0 (N : ℝ)))) :
    neutralTupleCharge x (fun u => ∫ v in (0 : ℝ)..(N : ℝ), F (u, v)) =
      ∫ v in (0 : ℝ)..(N : ℝ), neutralTupleCharge x (fun u => F (u, v)) := by
  simp_rw [neutralTupleCharge, intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  have hs : Integrable (fun v => ∑ i, F (x i, v)) (volume.restrict (Ioc 0 (N : ℝ))) :=
    integrable_finsetSum _ (fun i _ => hrow i)
  rw [integral_sub hs hF.integral_prod_right]
  have hsum : (∫ v in Ioc 0 (N : ℝ), ∑ i, F (x i, v)) =
      ∑ i, ∫ v in Ioc 0 (N : ℝ), F (x i, v) := by
    simpa using integral_finsetSum Finset.univ (fun i _ => hrow i)
  rw [hsum]
  exact congrArg (fun q : ℝ => (∑ i, ∫ v in Ioc 0 (N : ℝ), F (x i, v)) - q)
    (integral_integral_swap hF)

/-- The smooth capped signed energy before integration by parts. -/
def smoothTupleError {N : ℕ} (x : Fin N → ℝ) (r : ℝ → ℝ) : ℝ :=
  neutralTupleCharge x (fun u => neutralTupleCharge x (fun v => r (u - v)))

/-- The deterministic twice-integrated neutral-charge identity. The minus sign
is the mixed derivative of `r(u-v)`: its curvature kernel is `-r''`. -/
theorem smoothTupleError_eq_cumulative {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (N : ℝ)) {r dr ddr : ℝ → ℝ}
    (hr : Continuous r) (hdr : Continuous dr) (hddr : Continuous ddr)
    (hd : ∀ t, HasDerivAt r (dr t) t)
    (hdd : ∀ t, HasDerivAt dr (ddr t) t) :
    smoothTupleError x r = ∫ v in (0 : ℝ)..(N : ℝ),
      ∫ u in (0 : ℝ)..(N : ℝ), tupleDiscrepancy x u * tupleDiscrepancy x v * (-ddr (u - v)) := by
  have hfirst (u : ℝ) : neutralTupleCharge x (fun v => r (u - v)) =
      ∫ v in (0 : ℝ)..(N : ℝ), tupleDiscrepancy x v * dr (u - v) := by
    have he := neutralTupleCharge_eq_cumulative x hx
      (f := fun v => r (u - v)) (df := fun v => -dr (u - v))
      (hr.comp (continuous_const.sub continuous_id)).continuousOn
      (hdr.neg.comp (continuous_const.sub continuous_id)).continuousOn
      (fun v _ => by
        convert (hd (u - v)).comp v ((hasDerivAt_const v u).sub (hasDerivAt_id v)) using 1 <;> (first | rfl | simp))
    rw [he]
    simp only [mul_neg, intervalIntegral.integral_neg, neg_neg]
  have hsecond (v : ℝ) : neutralTupleCharge x (fun u => dr (u - v)) =
      -(∫ u in (0 : ℝ)..(N : ℝ), tupleDiscrepancy x u * ddr (u - v)) := by
    apply neutralTupleCharge_eq_cumulative x hx
      (hdr.comp (continuous_id.sub continuous_const)).continuousOn
      (hddr.comp (continuous_id.sub continuous_const)).continuousOn
    intro u _
    convert (hdd (u - v)).comp u ((hasDerivAt_id u).sub_const v) using 1; simp
  unfold smoothTupleError
  simp_rw [hfirst]
  rw [neutralTupleCharge_integral x (integrable_discrepancy_difference x hdr)
    (fun i => integrable_discrepancy_row x hdr (x i))]
  apply intervalIntegral.integral_congr
  intro v _
  change neutralTupleCharge x (fun u => tupleDiscrepancy x v * dr (u - v)) =
    ∫ u in (0 : ℝ)..(N : ℝ), tupleDiscrepancy x u * tupleDiscrepancy x v * (-ddr (u - v))
  have hscale : neutralTupleCharge x (fun u => tupleDiscrepancy x v * dr (u - v)) =
      tupleDiscrepancy x v * neutralTupleCharge x (fun u => dr (u - v)) := by
    unfold neutralTupleCharge
    simp only
    rw [intervalIntegral.integral_const_mul, mul_sub, Finset.mul_sum]
  rw [hscale, hsecond, mul_neg, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  ring


private theorem integrable_continuous_difference {N : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2))
      ((volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ)))) := by
  obtain ⟨B, _, hB⟩ := continuous_difference_bound (N := N) hf
  have hm : Measurable (fun p : ℝ × ℝ => f (p.1 - p.2)) :=
    hf.measurable.comp (measurable_fst.sub measurable_snd)
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hB u ⟨hu.1.le, hu.2⟩ v ⟨hv.1.le, hv.2⟩

/-- The coordinate signed expansion agrees exactly with the configuration-level
kernel energy for an even smooth cap, including endpoint atoms. -/
theorem restrictedKernelEnergy_ofTuple_eq_smoothTupleError (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc 0 (N : ℝ)) {r : ℝ → ℝ}
    (hr : Continuous r) (heven : Function.Even r) :
    restrictedKernelEnergy (N : ℝ) r (Configuration.ofTuple x) = smoothTupleError x r := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi : Configuration.ofTuple x ∈ Configuration.Inside (box (N : ℝ)) :=
    (ofTuple_mem_fibre x (fun i => by simpa only [box_of_pos hn] using hx i)).1
  have hres : (Configuration.ofTuple x).measure.restrict (box (N : ℝ)) =
      (Configuration.ofTuple x).measure := Measure.restrict_eq_self_of_ae_mem hi
  have hLeb : volume.restrict (box (N : ℝ)) = volume.restrict (Ioc 0 (N : ℝ)) := by
    rw [box_of_pos hn]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  let μ := volume.restrict (Ioc 0 (N : ℝ))
  have hrow (i : Fin N) : Integrable (fun u => r (u - x i)) μ :=
    (hr.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsum : Integrable (fun u => ∑ i, r (u - x i)) μ :=
    integrable_finsetSum _ (fun i _ => hrow i)
  have hF := integrable_continuous_difference (N := N) hr
  have hpoint : (∫ u, ∑ i, r (u - x i) ∂μ) = ∑ i, ∫ u, r (x i - u) ∂μ := by
    rw [show (∫ u, ∑ i, r (u - x i) ∂μ) = ∑ i, ∫ u, r (u - x i) ∂μ from by
      simpa using integral_finsetSum Finset.univ (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    exact ae_of_all _ (fun u => by simpa only [neg_sub] using heven (x i - u))
  unfold restrictedKernelEnergy smoothTupleError neutralTupleCharge
  rw [hres]
  simp_rw [integral_ofTuple, hLeb, intervalIntegral.integral_of_le hn.le]
  change (∑ i, ∑ j, r (x i - x j)) - 2 * (∑ i, ∫ y, r (x i - y) ∂μ) +
    (∫ u, ∫ v, r (u - v) ∂μ ∂μ) =
    (∑ i, ((∑ j, r (x i - x j)) - ∫ v, r (x i - v) ∂μ)) -
      ∫ u, ((∑ j, r (u - x j)) - ∫ v, r (u - v) ∂μ) ∂μ
  rw [Finset.sum_sub_distrib, integral_sub hsum hF.integral_prod_left, hpoint]
  ring

/-- Equation (39) for every even C² cap, in the same configuration energy
representation as Equation (33). Its curvature is exactly `k = -r''`. -/
theorem restrictedKernelEnergy_eq_cumulative (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Icc 0 (N : ℝ)) {r dr ddr : ℝ → ℝ}
    (hr : Continuous r) (hdr : Continuous dr) (hddr : Continuous ddr)
    (heven : Function.Even r) (hd : ∀ t, HasDerivAt r (dr t) t)
    (hdd : ∀ t, HasDerivAt dr (ddr t) t) :
    restrictedKernelEnergy (N : ℝ) r (Configuration.ofTuple x) =
      ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
        tupleDiscrepancy x u * tupleDiscrepancy x v * (-ddr (u - v)) := by
  rw [restrictedKernelEnergy_ofTuple_eq_smoothTupleError N hN x hx hr heven,
    smoothTupleError_eq_cumulative x hx hr hdr hddr hd hdd]
  simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  exact (integral_integral_swap (integrable_discrepancy_product_difference x hddr.neg)).symm


/-- Strict cumulative discrepancy for a configuration carried by a neutral cell.
On that sector, the left half-line has finite mass. -/
def configurationDiscrepancy (γ : Configuration) (t : ℝ) : ℝ :=
  (γ.measure (Iio t)).toReal - t

theorem configurationDiscrepancy_ofTuple {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    configurationDiscrepancy (Configuration.ofTuple x) t = tupleDiscrepancy x t := by
  unfold configurationDiscrepancy tupleDiscrepancy tupleCumulative
  congr 1
  change ((∑ i, Measure.dirac (x i)) (Iio t)).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_apply, Pi.one_apply,
    mem_Iio, mem_Ioi]
  split_ifs <;> simp

/-- Configuration-level Equation (39), for any even smooth cap. The neutral
fibre removes both boundary terms, and the exact finite representation removes
all labelling choices. Endpoint atoms are permitted for this smooth identity. -/
theorem restrictedKernelEnergy_eq_configuration_cumulative (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    {r dr ddr : ℝ → ℝ} (hr : Continuous r) (hdr : Continuous dr) (hddr : Continuous ddr)
    (heven : Function.Even r) (hd : ∀ t, HasDerivAt r (dr t) t)
    (hdd : ∀ t, HasDerivAt dr (ddr t) t) :
    restrictedKernelEnergy (N : ℝ) r γ =
      ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
        configurationDiscrepancy γ u * configurationDiscrepancy γ v * (-ddr (u - v)) := by
  obtain ⟨x, _, hx, hrepr⟩ := γ.exists_injective_tuple_of_inside (measurableSet_box _) hγ.1 hγ.2 hs
  have heq : γ = Configuration.ofTuple x := Configuration.ext_measure hrepr
  subst γ
  simp_rw [configurationDiscrepancy_ofTuple]
  exact restrictedKernelEnergy_eq_cumulative N hN x
    (fun i => by simpa only [box_of_pos (Nat.cast_pos.mpr hN)] using hx i)
    hr hdr hddr heven hd hdd


/-- The removable extension of the error potential is smooth throughout the
open period, including zero. -/
theorem contDiffAt_periodicErrorPotential {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (periodicErrorPotential n) t := by
  have ha : AnalyticAt ℝ Real.sinc ((Real.pi / n) * t) := by
    rw [Real.sinc_eq_dslope]
    exact Real.analyticAt_sin.dslope 0
  have hs : Real.sinc ((Real.pi / n) * t) ≠ 0 := by
    apply ne_of_gt
    apply Real.sinc_pos
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hn)]
    calc
      _ < (Real.pi / n) * n := mul_lt_mul_of_pos_left ht (div_pos Real.pi_pos hn)
      _ = _ := div_mul_cancel₀ _ hn.ne'
  have hc : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => Real.sinc ((Real.pi / n) * u)) t :=
    ha.contDiffAt.comp t (contDiffAt_const.mul contDiffAt_id)
  simpa only [show periodicErrorPotential n =
    (fun u => Real.log (Real.sinc ((Real.pi / n) * u))) from
      funext (periodicErrorPotential_eq_log_sinc n)] using hc.log hs

/-- The exact cap from the pinned version's Section 5.2. Its constant branch
also provides the extension outside the period. -/
def cappedPeriodicErrorPotential (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if n - |t| ≤ δ then periodicErrorPotential n (n - 2 * δ)
  else χ ((n - |t|) / δ) * periodicErrorPotential n t +
    (1 - χ ((n - |t|) / δ)) * periodicErrorPotential n (n - 2 * δ)

@[simp] theorem cappedPeriodicErrorPotential_neg (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    cappedPeriodicErrorPotential n δ χ (-t) = cappedPeriodicErrorPotential n δ χ t := by
  simp only [cappedPeriodicErrorPotential, abs_neg, periodicErrorPotential_neg]

theorem cappedPeriodicErrorPotential_eq_of_gap_le {n δ t : ℝ} (χ : ℝ → ℝ)
    (ht : n - |t| ≤ δ) :
    cappedPeriodicErrorPotential n δ χ t = periodicErrorPotential n (n - 2 * δ) :=
  ite_eq_left ht

theorem cappedPeriodicErrorPotential_eq_of_two_mul_le_gap {n δ t : ℝ} (hδ : 0 < δ)
    {χ : ℝ → ℝ} (hχone : ∀ s, 2 ≤ s → χ s = 1) (ht : 2 * δ ≤ n - |t|) :
    cappedPeriodicErrorPotential n δ χ t = periodicErrorPotential n t := by
  have hnot : ¬n - |t| ≤ δ := by linarith
  have harg : 2 ≤ (n - |t|) / δ := (le_div_iff₀ hδ).mpr ht
  simp [cappedPeriodicErrorPotential, hnot, hχone _ harg]

private theorem cappedPeriodicErrorPotential_eq_formula {n δ t : ℝ} (hδ : 0 < δ)
    {χ : ℝ → ℝ} (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) (ht : |t| < n) :
    cappedPeriodicErrorPotential n δ χ t =
      χ ((n - |t|) / δ) * periodicErrorPotential n t +
        (1 - χ ((n - |t|) / δ)) * periodicErrorPotential n (n - 2 * δ) := by
  unfold cappedPeriodicErrorPotential
  split_ifs with hgap
  · rw [hχzero _ ⟨div_nonneg (sub_pos.mpr ht).le hδ.le,
      (div_le_one hδ).mpr hgap⟩]
    ring
  · rfl

/-- The exact capped potential is globally C∞ for every smooth cutoff having
the paper's plateaux. No derivative matching is left as an assumption at the
cap seams or at the removable point zero. -/
theorem contDiff_cappedPeriodicErrorPotential {n δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hδn : δ < n / 4) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cappedPeriodicErrorPotential n δ χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases hfar : n - |t| < δ
  · apply (contDiffAt_const : ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun _ : ℝ => periodicErrorPotential n (n - 2 * δ)) t).congr_of_eventuallyEq
    have he : ∀ᶠ u in 𝓝 t, n - |u| < δ :=
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).mem_nhds hfar
    filter_upwards [he] with u hu
    exact cappedPeriodicErrorPotential_eq_of_gap_le χ hu.le
  · by_cases ht0 : t = 0
    · subst t
      have hcenter : (0 : ℝ) < n - 2 * δ := by linarith
      apply (contDiffAt_periodicErrorPotential hn (t := 0) (by simpa using hn)).congr_of_eventuallyEq
      have he : ∀ᶠ u : ℝ in 𝓝 0, |u| < n - 2 * δ :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hcenter)
      filter_upwards [he] with u hu
      exact cappedPeriodicErrorPotential_eq_of_two_mul_le_gap hδ hχone (by linarith)
    · have ht : |t| < n := by push Not at hfar; linarith
      have hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (n - |u|) / δ) t :=
        (contDiffAt_const.sub (contDiffAt_abs ht0)).div_const δ
      have hcut := hχ.contDiffAt.comp t hg
      have hr := contDiffAt_periodicErrorPotential hn ht
      apply ((hcut.mul hr).add ((contDiffAt_const.sub hcut).mul contDiffAt_const)).congr_of_eventuallyEq
      have he : ∀ᶠ u in 𝓝 t, |u| < n :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds ht
      filter_upwards [he] with u hu
      exact cappedPeriodicErrorPotential_eq_formula hδ hχzero hu


/-- The curvature of the exact cap; the minus sign is fixed by the mixed
derivative, rather than chosen by a positivity convention. -/
def cappedPeriodicErrorKernel (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv (deriv (cappedPeriodicErrorPotential n δ χ)) t

/-- The measurable finite configuration cap used before taking the endpoint
limit in the periodic-error estimate. -/
def cappedPeriodicConfigurationError (n δ : ℝ) (χ : ℝ → ℝ) (γ : Configuration) : ℝ :=
  restrictedKernelEnergy n (cappedPeriodicErrorPotential n δ χ) γ

theorem measurable_cappedPeriodicConfigurationError {n δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hδn : δ < n / 4) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Measurable (cappedPeriodicConfigurationError n δ χ) :=
  measurable_restrictedKernelEnergy n
    (contDiff_cappedPeriodicErrorPotential hn hδ hδn hχ hχzero hχone).continuous.measurable

/-- The cap curvature agrees exactly with the original kernel away from the
shrinking endpoint layer, including the removable diagonal value at zero. -/
theorem cappedPeriodicErrorKernel_eq {n δ t : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    {χ : ℝ → ℝ} (hχone : ∀ s, 2 ≤ s → χ s = 1) (ht : |t| < n - 2 * δ) :
    cappedPeriodicErrorKernel n δ χ t = periodicErrorKernel n t := by
  have he : cappedPeriodicErrorPotential n δ χ =ᶠ[𝓝 t] periodicErrorPotential n := by
    have hlocal : ∀ᶠ u in 𝓝 t, |u| < n - 2 * δ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds ht
    filter_upwards [hlocal] with u hu
    exact cappedPeriodicErrorPotential_eq_of_two_mul_le_gap hδ hχone (by linarith)
  unfold cappedPeriodicErrorKernel
  rw [he.deriv.deriv_eq, deriv2_periodicErrorPotential_on_period hn (by linarith), neg_neg]

/-- The paper's exact smoothly capped Equation (39), on the neutral simple
configuration fibre. All Lebesgue legs use the closed cell up to their exact
endpoint-null adapters; the cumulative count is strict. -/
theorem cappedPeriodicConfigurationError_eq_cumulative (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    {δ : ℝ} (hδ : 0 < δ) (hδn : δ < (N : ℝ) / 4) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    cappedPeriodicConfigurationError (N : ℝ) δ χ γ =
      ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
        configurationDiscrepancy γ u * configurationDiscrepancy γ v *
          cappedPeriodicErrorKernel (N : ℝ) δ χ (u - v) := by
  have hc := contDiff_cappedPeriodicErrorPotential (Nat.cast_pos.mpr hN) hδ hδn hχ hχzero hχone
  have hc1 := (contDiff_infty_iff_deriv.mp hc).2
  have hc2 := (contDiff_infty_iff_deriv.mp hc1).2
  exact restrictedKernelEnergy_eq_configuration_cumulative N hN γ hγ hs
    hc.continuous hc1.continuous hc2.continuous
    (cappedPeriodicErrorPotential_neg _ _ _)
    (fun t => (contDiff_infty_iff_deriv.mp hc).1 t |>.hasDerivAt)
    (fun t => (contDiff_infty_iff_deriv.mp hc1).1 t |>.hasDerivAt)


@[simp] theorem periodicErrorPotential_abs (n t : ℝ) :
    periodicErrorPotential n |t| = periodicErrorPotential n t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, periodicErrorPotential_neg]

theorem periodicErrorPotential_nonpos {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    periodicErrorPotential n t ≤ 0 := by
  rw [periodicErrorPotential_eq_log_sinc]
  have hs : 0 < Real.sinc ((Real.pi / n) * t) := by
    apply Real.sinc_pos
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hn)]
    calc
      _ < (Real.pi / n) * n := mul_lt_mul_of_pos_left ht (div_pos Real.pi_pos hn)
      _ = _ := div_mul_cancel₀ _ hn.ne'
  exact Real.log_nonpos hs.le (Real.sinc_le_one _)

/-- The sinc logarithm decreases radially before the period endpoint. -/
theorem antitoneOn_periodicErrorPotential {n : ℝ} (hn : 0 < n) :
    AntitoneOn (periodicErrorPotential n) (Ico 0 n) := by
  intro s hs t ht hst
  by_cases hs0 : s = 0
  · subst s
    rw [periodicErrorPotential_zero]
    exact periodicErrorPotential_nonpos hn (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have htp : 0 < t := hsp.trans_le hst
  have hc : 0 < Real.pi / n := div_pos Real.pi_pos hn
  have hsπ : (Real.pi / n) * s < Real.pi := by
    calc
      _ < (Real.pi / n) * n := mul_lt_mul_of_pos_left hs.2 hc
      _ = _ := div_mul_cancel₀ _ hn.ne'
  have htπ : (Real.pi / n) * t < Real.pi := by
    calc
      _ < (Real.pi / n) * n := mul_lt_mul_of_pos_left ht.2 hc
      _ = _ := div_mul_cancel₀ _ hn.ne'
  have hsl := strictConcaveOn_sin_Icc.concaveOn.antitoneOn_slope_gt
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    ⟨⟨(mul_pos hc hsp).le, hsπ.le⟩, mul_pos hc hsp⟩
    ⟨⟨(mul_pos hc htp).le, htπ.le⟩, mul_pos hc htp⟩
    (mul_le_mul_of_nonneg_left hst hc.le)
  have hsin : Real.sinc ((Real.pi / n) * t) ≤ Real.sinc ((Real.pi / n) * s) := by
    simpa only [slope_def_field, Real.sin_zero, sub_zero,
      Real.sinc_of_ne_zero (mul_pos hc hsp).ne', Real.sinc_of_ne_zero (mul_pos hc htp).ne'] using hsl
  rw [periodicErrorPotential_eq_log_sinc, periodicErrorPotential_eq_log_sinc]
  exact Real.log_le_log (Real.sinc_pos (by rw [abs_of_pos (mul_pos hc htp)]; exact htπ)) hsin

/-- The cap is dominated by the actual error potential on the open period.
This supplies an integrable majorant for the deterministic cap limit. -/
theorem norm_cappedPeriodicErrorPotential_le {n δ t : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hδn : δ < n / 4) {χ : ℝ → ℝ}
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) (ht : |t| < n) :
    ‖cappedPeriodicErrorPotential n δ χ t‖ ≤ ‖periodicErrorPotential n t‖ := by
  by_cases hgap : 2 * δ ≤ n - |t|
  · rw [cappedPeriodicErrorPotential_eq_of_two_mul_le_gap hδ hχone hgap]
  have hcut : n - 2 * δ ∈ Ico 0 n := ⟨by linarith, by linarith⟩
  have hbase : periodicErrorPotential n t ≤ periodicErrorPotential n (n - 2 * δ) := by
    rw [← periodicErrorPotential_abs n t]
    exact antitoneOn_periodicErrorPotential hn hcut ⟨abs_nonneg t, ht⟩ (by linarith)
  have hneg := periodicErrorPotential_nonpos hn ht
  have hcneg : periodicErrorPotential n (n - 2 * δ) ≤ 0 :=
    periodicErrorPotential_nonpos hn (by rw [abs_of_nonneg hcut.1]; exact hcut.2)
  have hb : periodicErrorPotential n t ≤ cappedPeriodicErrorPotential n δ χ t ∧
      cappedPeriodicErrorPotential n δ χ t ≤ 0 := by
    unfold cappedPeriodicErrorPotential
    split_ifs with hcap
    · exact ⟨hbase, hcneg⟩
    · have hχ := hχrange ((n - |t|) / δ) (div_nonneg (sub_pos.mpr ht).le hδ.le)
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hχ.2) (sub_nonneg.mpr hbase)]
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hχ.1 hneg)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hχ.2) hcneg)
  simpa only [Real.norm_eq_abs, abs_of_nonpos hb.2, abs_of_nonpos hneg] using neg_le_neg hb.1


/-- At each strictly interior separation, the potential cap is eventually
exact, rather than merely convergent. -/
theorem eventually_cappedPeriodicErrorPotential_eq {n t : ℝ} (ht : |t| < n)
    {χ : ℝ → ℝ} (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), cappedPeriodicErrorPotential n δ χ t = periodicErrorPotential n t := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (n - |t|) / 2 by linarith)] with δ hδ
  exact cappedPeriodicErrorPotential_eq_of_two_mul_le_gap hδ.1 hχone (by linarith [hδ.2])

/-- The same eventual exactness holds for the curvature, including zero. -/
theorem eventually_cappedPeriodicErrorKernel_eq {n t : ℝ} (hn : 0 < n) (ht : |t| < n)
    {χ : ℝ → ℝ} (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), cappedPeriodicErrorKernel n δ χ t = periodicErrorKernel n t := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (n - |t|) / 2 by linarith)] with δ hδ
  exact cappedPeriodicErrorKernel_eq hn hδ.1 hχone (by linarith [hδ.2])

theorem integrable_cappedPeriodicErrorPotential_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1)
    {g : α → ℝ} (hg : Measurable g) (hgo : ∀ᵐ a ∂μ, |g a| < n)
    (hi : Integrable (fun a => periodicErrorPotential n (g a)) μ) :
    Integrable (fun a => cappedPeriodicErrorPotential n δ χ (g a)) μ := by
  apply hi.norm.mono'
    ((contDiff_cappedPeriodicErrorPotential hn hδ hδn hχ hχzero hχone).continuous.measurable.comp hg).aestronglyMeasurable
  filter_upwards [hgo] with a ha
  exact norm_cappedPeriodicErrorPotential_le hn hδ hδn hχrange hχone ha

/-- Dominated convergence for the actual cap, with the uncapped logarithm as
the integrable majorant. This is the deterministic endpoint-limit interface. -/
theorem tendsto_integral_cappedPeriodicErrorPotential {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {n : ℝ} (hn : 0 < n) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1)
    {g : α → ℝ} (hg : Measurable g) (hgo : ∀ᵐ a ∂μ, |g a| < n)
    (hi : Integrable (fun a => periodicErrorPotential n (g a)) μ) :
    Tendsto (fun δ => ∫ a, cappedPeriodicErrorPotential n δ χ (g a) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ a, periodicErrorPotential n (g a) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖periodicErrorPotential n (g a)‖)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < n / 4 by positivity)] with δ hδ
    exact ((contDiff_cappedPeriodicErrorPotential hn hδ.1 hδ.2 hχ hχzero hχone).continuous.measurable.comp hg).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < n / 4 by positivity)] with δ hδ
    filter_upwards [hgo] with a ha
    exact norm_cappedPeriodicErrorPotential_le hn hδ.1 hδ.2 hχrange hχone ha
  · exact hi.norm
  · filter_upwards [hgo] with a ha
    exact Filter.EventuallyEq.tendsto (eventually_cappedPeriodicErrorPotential_eq ha hχone)


private theorem ae_box_strict_interior {n : ℝ} (hn : 0 < n) :
    ∀ᵐ u ∂volume.restrict (box n), u ∈ Ioo 0 n := by
  rw [box_of_pos hn, Measure.restrict_congr_set
    (Ioo_ae_eq_Icc.symm : Icc (0 : ℝ) n =ᵐ[volume] Ioo 0 n)]
  exact ae_restrict_mem measurableSet_Ioo

private theorem abs_sub_lt_of_mem_Ioo {n u v : ℝ}
    (hu : u ∈ Ioo 0 n) (hv : v ∈ Ioo 0 n) : |u - v| < n := by
  rw [abs_lt]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The endpoint singularities are integrable on both background legs. -/
theorem integrable_periodicErrorPotential_box_product {n : ℝ} (hn : 0 < n) :
    Integrable (fun p : ℝ × ℝ => periodicErrorPotential n (p.1 - p.2))
      ((volume.restrict (box n)).prod (volume.restrict (box n))) := by
  have hm := (measurable_periodicErrorPotential n).comp (measurable_fst.sub measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_box_strict_interior hn] with u hu
    exact integrableOn_periodicErrorPotential_sub_box n hn hu
  · apply (integrableOn_periodicErrorPointPotential_box n hn).neg.congr
    filter_upwards [ae_box_strict_interior hn] with u hu
    change -periodicErrorPointPotential n u = ∫ v in box n, ‖periodicErrorPotential n (u - v)‖
    rw [periodicErrorPointPotential, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_box_strict_interior hn] with v hv
    rw [Real.norm_eq_abs, abs_of_nonpos
      (periodicErrorPotential_nonpos hn (abs_sub_lt_of_mem_Ioo hu hv))]

private theorem ae_abs_sub_lt_of_ae_interior (μ ν : Measure ℝ) [SFinite ν]
    {n : ℝ} (hμ : ∀ᵐ u ∂μ, u ∈ Ioo 0 n) (hν : ∀ᵐ v ∂ν, v ∈ Ioo 0 n) :
    ∀ᵐ p ∂μ.prod ν, |p.1 - p.2| < n := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)).mpr
  filter_upwards [hμ] with u hu
  filter_upwards [hν] with v hv
  exact abs_sub_lt_of_mem_Ioo hu hv

/-- Dominated convergence also holds in the iterated representation used in
`restrictedKernelEnergy`; Fubini is justified for every sufficiently small cap. -/
theorem tendsto_integral_integral_cappedPeriodicErrorPotential
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] {n : ℝ} (hn : 0 < n) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1)
    (hgo : ∀ᵐ p ∂μ.prod ν, |p.1 - p.2| < n)
    (hi : Integrable (fun p : ℝ × ℝ => periodicErrorPotential n (p.1 - p.2)) (μ.prod ν)) :
    Tendsto (fun δ => ∫ u, ∫ v, cappedPeriodicErrorPotential n δ χ (u - v) ∂ν ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u, ∫ v, periodicErrorPotential n (u - v) ∂ν ∂μ)) := by
  have ht := tendsto_integral_cappedPeriodicErrorPotential (μ.prod ν) hn
    hχ hχzero hχrange hχone (g := fun p : ℝ × ℝ => p.1 - p.2)
      (measurable_fst.sub measurable_snd) hgo hi
  rw [integral_prod _ hi] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < n / 4 by positivity)] with δ hδ
  exact integral_prod _ (integrable_cappedPeriodicErrorPotential_comp (μ.prod ν) hn
    hδ.1 hδ.2 hχ hχzero hχrange hχone (g := fun p : ℝ × ℝ => p.1 - p.2)
      (measurable_fst.sub measurable_snd) hgo hi)


private theorem integrable_error_atomic_product {n : ℝ} (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) :
    Integrable (fun p : ℝ × ℝ => periodicErrorPotential n (p.1 - p.2))
      (γ.measure.prod γ.measure) := by
  apply (integrable_prod_iff ((measurable_periodicErrorPotential n).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
  exact ⟨ae_of_all _ (fun _ => γ.integrable_of_inside_box hi _), γ.integrable_of_inside_box hi _⟩

private theorem integrable_error_atomic_background {n : ℝ} (hn : 0 < n) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) (h0 : γ.measure {0} = 0)
    (hnn : γ.measure {n} = 0) :
    Integrable (fun p : ℝ × ℝ => periodicErrorPotential n (p.1 - p.2))
      (γ.measure.prod (volume.restrict (box n))) := by
  apply (integrable_prod_iff ((measurable_periodicErrorPotential n).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [γ.ae_mem_box_interior hn hi h0 hnn] with u hu
    exact integrableOn_periodicErrorPotential_sub_box n hn hu
  · exact γ.integrable_of_inside_box hi _

/-- The actual capped configuration energies converge to the error in Equation
(33). Endpoint atoms are excluded precisely because their separation may reach
the period; all three point/background products have genuine L¹ majorants. -/
theorem tendsto_cappedPeriodicConfigurationError {n : ℝ} (hn : 0 < n) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) (h0 : γ.measure {0} = 0)
    (hnn : γ.measure {n} = 0) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Tendsto (fun δ => cappedPeriodicConfigurationError n δ χ γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicConfigurationError n γ)) := by
  have hμ := γ.ae_mem_box_interior hn hi h0 hnn
  have hν := ae_box_strict_interior hn
  have hAA := tendsto_integral_integral_cappedPeriodicErrorPotential γ.measure γ.measure hn
    hχ hχzero hχrange hχone (ae_abs_sub_lt_of_ae_interior _ _ hμ hμ)
    (integrable_error_atomic_product γ hi)
  have hAB := tendsto_integral_integral_cappedPeriodicErrorPotential γ.measure (volume.restrict (box n)) hn
    hχ hχzero hχrange hχone (ae_abs_sub_lt_of_ae_interior _ _ hμ hν)
    (integrable_error_atomic_background hn γ hi h0 hnn)
  have hBB := tendsto_integral_integral_cappedPeriodicErrorPotential
    (volume.restrict (box n)) (volume.restrict (box n)) hn
    hχ hχzero hχrange hχone (ae_abs_sub_lt_of_ae_interior _ _ hν hν)
    (integrable_periodicErrorPotential_box_product hn)
  have hr : γ.measure.restrict (box n) = γ.measure := Measure.restrict_eq_self_of_ae_mem hi
  unfold cappedPeriodicConfigurationError periodicConfigurationError restrictedKernelEnergy
  simp only [hr]
  exact (hAA.sub (tendsto_const_nhds.mul hAB)).add hBB

/-- The capped cumulative integrals have the exact uncapped periodic error as
their limit. This is the cap-removal interface before identifying an improper
curvature integral or proving a stochastic growth bound. -/
theorem tendsto_capped_cumulative_periodicError (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Tendsto (fun δ => ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
      configurationDiscrepancy γ u * configurationDiscrepancy γ v *
        cappedPeriodicErrorKernel (N : ℝ) δ χ (u - v))
      (𝓝[>] (0 : ℝ)) (𝓝 (periodicConfigurationError (N : ℝ) γ)) := by
  apply (tendsto_cappedPeriodicConfigurationError (Nat.cast_pos.mpr hN) γ hγ.1 h0 hNN
    hχ hχzero hχrange hχone).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (N : ℝ) / 4 by positivity)] with δ hδ
  exact cappedPeriodicConfigurationError_eq_cumulative N hN γ hγ hs hδ.1 hδ.2 hχ hχzero hχone

end
end SineBetaDLR
end
