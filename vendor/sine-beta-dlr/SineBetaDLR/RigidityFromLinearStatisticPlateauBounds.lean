module

public import SineBetaDLR.RigidityFromLinearStatisticPlateau

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

private def symmetricCountEnvelope (R : ℝ) (γ : Configuration) : ℝ :=
  (γ.count (Icc (-R) R) : ℝ) + 2 * R

private theorem symmetricCountEnvelope_nonneg {R : ℝ} (hR : 0 ≤ R) (γ : Configuration) :
    0 ≤ symmetricCountEnvelope R γ := by
  unfold symmetricCountEnvelope
  positivity

private theorem norm_symmetricCountDiscrepancy_le_envelope {s R : ℝ} (hs : 0 ≤ s)
    (hsR : s ≤ R) (γ : Configuration) :
    ‖symmetricCountDiscrepancy s γ‖ ≤ symmetricCountEnvelope R γ := by
  have hCount : (γ.count (Icc (-s) s) : ℝ) ≤ (γ.count (Icc (-R) R) : ℝ) :=
    Nat.cast_le.mpr (symmetricCount_mono γ hsR)
  have hC : (0 : ℝ) ≤ (γ.count (Icc (-s) s) : ℝ) := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ (γ.count (Icc (-R) R) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  unfold symmetricCountDiscrepancy symmetricCountEnvelope
  constructor <;> linarith

private theorem memLp_symmetricCountEnvelope {P : PointProcess}
    {R : ℝ} (hFin : countDiscrepancySecondMoment P (-R) R ≠ ∞) :
    MemLp (symmetricCountEnvelope R) 2 (P : Measure Configuration) := by
  let f := symmetricCountDiscrepancy R
  have hf : Measurable f :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const _
  have hSq : Integrable (fun γ => f γ ^ 2) (P : Measure Configuration) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
    simpa only [countDiscrepancySecondMoment, f, symmetricCountDiscrepancy,
      show R - -R = 2 * R by ring] using hFin
  have hF : MemLp f 2 (P : Measure Configuration) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hSq
  have hEq : symmetricCountEnvelope R = f + fun _ => 4 * R := by
    funext γ
    simp only [f, symmetricCountDiscrepancy, symmetricCountEnvelope, Pi.add_apply]
    ring
  rw [hEq]
  exact hF.add (memLp_const _)

/-- The radius average has a square-integrable envelope as soon as the
enclosing interval discrepancy does. -/
theorem memLp_rigidityPlateauDiscrepancy {P : PointProcess} {a : ℝ} (ha : 0 < a)
    (hFin : countDiscrepancySecondMoment P (-(2 * a)) (2 * a) ≠ ∞) :
    MemLp (rigidityPlateauDiscrepancy a) 2 (P : Measure Configuration) := by
  apply (memLp_symmetricCountEnvelope hFin).mono'
    (measurable_rigidityPlateauDiscrepancy a).aestronglyMeasurable
  apply ae_of_all
  intro γ
  have hBound := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Icc a (2 * a))
    (f := fun s => symmetricCountDiscrepancy s γ) (C := symmetricCountEnvelope (2 * a) γ)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun s hs => norm_symmetricCountDiscrepancy_le_envelope (ha.le.trans hs.1) hs.2 γ)
  rw [Real.volume_real_Icc, show 2 * a - a = a by ring, max_eq_left ha.le] at hBound
  rw [rigidityPlateauDiscrepancy, norm_div, Real.norm_of_nonneg ha.le, div_le_iff₀ ha]
  exact hBound

private theorem integrable_jointSymmetricCountProduct {P : PointProcess}
    (hV : ∀ u v : ℝ, u ≤ v → countDiscrepancySecondMoment P u v ≠ ∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : Configuration × (ℝ × ℝ) =>
      symmetricCountDiscrepancy p.2.1 p.1 * symmetricCountDiscrepancy p.2.2 p.1)
      ((P : Measure Configuration).prod
        ((volume.restrict (Icc a (2 * a))).prod (volume.restrict (Icc b (2 * b))))) := by
  let μ := (P : Measure Configuration)
  let νa := (volume : Measure ℝ).restrict (Icc a (2 * a))
  let νb := (volume : Measure ℝ).restrict (Icc b (2 * b))
  let R := max (2 * a) (2 * b)
  have hR : 0 ≤ R := (by positivity : 0 ≤ 2 * a).trans (le_max_left _ _)
  let B := symmetricCountEnvelope R
  have hB : MemLp B 2 μ := memLp_symmetricCountEnvelope (hV (-R) R
    ((neg_nonpos.mpr hR).trans hR))
  have hB₂ : Integrable (fun γ => B γ ^ 2) μ :=
    (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  let F := fun p : Configuration × (ℝ × ℝ) =>
    symmetricCountDiscrepancy p.2.1 p.1 * symmetricCountDiscrepancy p.2.2 p.1
  have hLeft : Measurable (fun p : Configuration × (ℝ × ℝ) => (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hRight : Measurable (fun p : Configuration × (ℝ × ℝ) => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hME : Measurable F := by
    change Measurable ((fun p : Configuration × ℝ => symmetricCountDiscrepancy p.2 p.1) ∘
      (fun p : Configuration × (ℝ × ℝ) => (p.1, p.2.1)) *
      ((fun p : Configuration × ℝ => symmetricCountDiscrepancy p.2 p.1) ∘
        (fun p : Configuration × (ℝ × ℝ) => (p.1, p.2.2))))
    exact (measurable_symmetricCountDiscrepancy.comp hLeft).mul
      (measurable_symmetricCountDiscrepancy.comp hRight)
  change Integrable F (μ.prod (νa.prod νb))
  refine (hB₂.comp_fst (νa.prod νb)).mono' hME.aestronglyMeasurable ?_
  have hA : ∀ᵐ s ∂νa, s ∈ Icc a (2 * a) := ae_restrict_mem measurableSet_Icc
  have hD : ∀ᵐ t ∂νb, t ∈ Icc b (2 * b) := ae_restrict_mem measurableSet_Icc
  have hPair : ∀ᵐ p ∂νa.prod νb, p.1 ∈ Icc a (2 * a) ∧ p.2 ∈ Icc b (2 * b) :=
    ((Measure.quasiMeasurePreserving_fst (μ := νa) (ν := νb)).ae hA).and
      ((Measure.quasiMeasurePreserving_snd (μ := νa) (ν := νb)).ae hD)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := νa.prod νb)).ae hPair]
    with p hp
  have hs := norm_symmetricCountDiscrepancy_le_envelope (ha.le.trans hp.1.1)
    (hp.1.2.trans (le_max_left (2 * a) (2 * b))) p.1
  have ht := norm_symmetricCountDiscrepancy_le_envelope (hb.le.trans hp.2.1)
    (hp.2.2.trans (le_max_right (2 * a) (2 * b))) p.1
  change ‖F p‖ ≤ B p.1 ^ 2
  dsimp only [F]
  rw [norm_mul, pow_two]
  exact mul_le_mul hs ht (norm_nonneg _) (symmetricCountEnvelope_nonneg hR _)

private def plateauCovarianceKernel (P : PointProcess) (s t : ℝ) : ℝ :=
  ∫ γ, symmetricCountDiscrepancy s γ * symmetricCountDiscrepancy t γ ∂(P : Measure Configuration)

/-- The joint expectation of two radius averages is the double average of
the nested-count covariance. The outer integral is genuinely integrable. -/
private theorem integral_rigidityPlateauDiscrepancy_mul_eq {P : PointProcess}
    (hV : ∀ u v : ℝ, u ≤ v → countDiscrepancySecondMoment P u v ≠ ∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s => ∫ t in Icc b (2 * b), plateauCovarianceKernel P s t) (Icc a (2 * a)) ∧
      (∫ γ, rigidityPlateauDiscrepancy a γ * rigidityPlateauDiscrepancy b γ
        ∂(P : Measure Configuration)) =
        (∫ s in Icc a (2 * a), ∫ t in Icc b (2 * b), plateauCovarianceKernel P s t) / (a * b) := by
  let μ := (P : Measure Configuration)
  let νa := (volume : Measure ℝ).restrict (Icc a (2 * a))
  let νb := (volume : Measure ℝ).restrict (Icc b (2 * b))
  let F := fun p : Configuration × (ℝ × ℝ) =>
    symmetricCountDiscrepancy p.2.1 p.1 * symmetricCountDiscrepancy p.2.2 p.1
  have hF : Integrable F (μ.prod (νa.prod νb)) := integrable_jointSymmetricCountProduct hV ha hb
  have hComp : Integrable (fun st : ℝ × ℝ => plateauCovarianceKernel P st.1 st.2) (νa.prod νb) :=
    hF.integral_prod_right
  refine ⟨hComp.integral_prod_left, ?_⟩
  simp_rw [rigidityPlateauDiscrepancy, div_mul_div_comm, integral_div]
  congr 1
  calc
    _ = ∫ γ, ∫ st, F (γ, st) ∂νa.prod νb ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun γ => (integral_prod_mul
        (μ := νa) (ν := νb) (fun s => symmetricCountDiscrepancy s γ)
          (fun t => symmetricCountDiscrepancy t γ)).symm)
    _ = ∫ st, plateauCovarianceKernel P st.1 st.2 ∂νa.prod νb := by
      rw [← integral_prod F hF, integral_prod_symm F hF]
      rfl
    _ = _ := integral_prod _ hComp


private theorem plateauCovarianceKernel_eq {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hV : ∀ a b : ℝ, a ≤ b → countDiscrepancySecondMoment P a b ≠ ∞)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    plateauCovarianceKernel P s t =
      realCountVariance P (t + s) - realCountVariance P |t - s| := by
  unfold plateauCovarianceKernel
  rcases le_total s t with hst | hts
  · rw [integral_symmetricCountDiscrepancy_mul hS hI hV hs hst, abs_of_nonneg (sub_nonneg.mpr hst)]
  · simp_rw [mul_comm (symmetricCountDiscrepancy s _)]
    rw [integral_symmetricCountDiscrepancy_mul hS hI hV ht hts, abs_of_nonpos (sub_nonpos.mpr hts),
      neg_sub, add_comm s t]

private theorem countMoment_ne_top_of_log {P : PointProcess} {C : ℝ}
    (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    (a b : ℝ) (hab : a ≤ b) : countDiscrepancySecondMoment P a b ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV a b hab)

/-- Diagonal variance bound for the normalized radius average. -/
theorem integral_rigidityPlateauDiscrepancy_sq_le {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {a : ℝ} (ha : 0 < a) :
    (∫ γ, rigidityPlateauDiscrepancy a γ ^ 2 ∂(P : Measure Configuration)) ≤
      C * Real.log (2 + 4 * a) := by
  let ν := (volume : Measure ℝ).restrict (Icc a (2 * a))
  let Q := C * Real.log (2 + 4 * a)
  have hFin := countMoment_ne_top_of_log hV
  obtain ⟨hOuter, hEq⟩ := integral_rigidityPlateauDiscrepancy_mul_eq hFin ha ha
  have hCovariance : Integrable (fun st : ℝ × ℝ => plateauCovarianceKernel P st.1 st.2) (ν.prod ν) :=
    (integrable_jointSymmetricCountProduct hFin ha ha).integral_prod_right
  have hInner : ∀ᵐ s ∂ν, Integrable (plateauCovarianceKernel P s) ν :=
    hCovariance.prod_right_ae
  have hQ (s t : ℝ) (hs : s ∈ Icc a (2 * a)) (ht : t ∈ Icc a (2 * a)) :
      plateauCovarianceKernel P s t ≤ Q := by
    have hs₀ := ha.le.trans hs.1
    have ht₀ := ha.le.trans ht.1
    rw [plateauCovarianceKernel_eq hS hI hFin hs₀ ht₀]
    apply (sub_le_self _ (realCountVariance_nonneg _ _)).trans
    apply (realCountVariance_le_log hC hV (add_nonneg ht₀ hs₀)).trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith [hs.2, ht.2])) hC
  have hνmass : ν.real univ = a := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, show 2 * a - a = a by ring,
      ENNReal.toReal_ofReal ha.le]
  have hOuterBound : ∀ᵐ s ∂ν, (∫ t, plateauCovarianceKernel P s t ∂ν) ≤ Q * a := by
    filter_upwards [hInner, ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc :
      MeasurableSet (Icc a (2 * a)))] with s hsi hs
    have hc : (∫ _ : ℝ, Q ∂ν) = Q * a := by rw [integral_const, hνmass, smul_eq_mul, mul_comm]
    rw [← hc]
    apply integral_mono_ae hsi (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc :
      MeasurableSet (Icc a (2 * a)))] with t ht
    exact hQ s t hs ht
  simp_rw [pow_two]
  rw [hEq]
  apply (div_le_iff₀ (mul_pos ha ha)).mpr
  have hle := integral_mono_ae hOuter (integrable_const _) hOuterBound
  rw [integral_const, hνmass, smul_eq_mul] at hle
  exact hle.trans_eq (by ring)

private theorem intervalIntegrable_realCountVariance_of_log {P : PointProcess} {C : ℝ}
    (hC : 0 ≤ C) (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (realCountVariance P) volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
  apply (integrable_const (C * Real.log (2 + v))).mono'
    (measurable_realCountVariance P).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc :
    MeasurableSet (Icc u v))] with t ht
  rw [Real.norm_of_nonneg (realCountVariance_nonneg P t)]
  exact (realCountVariance_le_log hC hV (hu.trans ht.1)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hu, ht.1]) (by linarith [ht.2])) hC)

private theorem varianceProfile_interval_eq_primitive_difference {P : PointProcess} {C : ℝ}
    (hC : 0 ≤ C) (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ t in u..v, realCountVariance P t) =
      (∫ t in 0..v, realCountVariance P t) - (∫ t in 0..u, realCountVariance P t) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_realCountVariance_of_log hC hV le_rfl hu)
    (intervalIntegrable_realCountVariance_of_log hC hV hu huv)
  linarith

private theorem integral_plateauCovarianceKernel_le {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) :
    (∫ t in Icc b (2 * b), plateauCovarianceKernel P s t) ≤
      (2 * s) * (C * Real.log (2 + 3 * b)) := by
  let V := realCountVariance P
  let Q := C * Real.log (2 + 3 * b)
  have hb₀ := hs.trans hsb
  have hb₂ : b ≤ 2 * b := by linarith
  have hFin := countMoment_ne_top_of_log hV
  have hEq :
      (∫ t in Icc b (2 * b), plateauCovarianceKernel P s t) =
        ∫ t in Icc b (2 * b), V (t + s) - V (t - s) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact integral_symmetricCountDiscrepancy_mul hS hI hFin hs (hsb.trans ht.1)
  have hInt (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable V volume u v :=
    intervalIntegrable_realCountVariance_of_log hC hV hu huv
  have hPlusInt : IntervalIntegrable (fun t => V (t + s)) volume b (2 * b) :=
    (IntervalIntegrable.comp_add_right_iff (f := V) (a := b) (b := 2 * b) (c := s)).mpr
      (hInt (b + s) (2 * b + s) (by linarith) (by linarith))
  have hMinusInt : IntervalIntegrable (fun t => V (t - s)) volume b (2 * b) := by
    simpa only [sub_add_cancel] using
      (hInt (b - s) (2 * b - s) (by linarith) (by linarith)).comp_sub_right s
  have hShift :
      (∫ t in Icc b (2 * b), V (t + s) - V (t - s)) =
        (∫ t in (2 * b - s)..(2 * b + s), V t) -
          (∫ t in (b - s)..(b + s), V t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb₂,
      intervalIntegral.integral_sub hPlusInt hMinusInt, intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_comp_sub_right]
    have hPrim (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
        (∫ t in u..v, V t) = (∫ t in 0..v, V t) - (∫ t in 0..u, V t) :=
      varianceProfile_interval_eq_primitive_difference hC hV hu huv
    rw [hPrim (b + s) (2 * b + s) (by linarith) (by linarith),
      hPrim (b - s) (2 * b - s) (by linarith) (by linarith),
      hPrim (2 * b - s) (2 * b + s) (by linarith) (by linarith),
      hPrim (b - s) (b + s) (by linarith) (by linarith)]
    ring
  have hLower : 0 ≤ ∫ t in (b - s)..(b + s), V t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => realCountVariance_nonneg P t)
  have hUpper : (∫ t in (2 * b - s)..(2 * b + s), V t) ≤ (2 * s) * Q := by
    have hab : 2 * b - s ≤ 2 * b + s := by linarith
    have hVint := hInt (2 * b - s) (2 * b + s) (by linarith) hab
    have hConst : IntervalIntegrable (fun _ : ℝ => Q) volume (2 * b - s) (2 * b + s) :=
      intervalIntegrable_const
    have hBound := intervalIntegral.integral_mono_on hab hVint hConst (fun t ht =>
      (realCountVariance_le_log hC hV (by linarith [ht.1])).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])) hC))
    rwa [intervalIntegral.integral_const, show 2 * b + s - (2 * b - s) = 2 * s by ring, smul_eq_mul]
      at hBound
  rw [hEq, hShift]
  linarith

/-- Off-diagonal upper bound. For disjoint geometric scales the shifted
profiles cancel except on two intervals, each of length `2s`. -/
theorem integral_rigidityPlateauDiscrepancy_mul_le {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b - a))))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * a ≤ b) :
    (∫ γ, rigidityPlateauDiscrepancy a γ * rigidityPlateauDiscrepancy b γ
      ∂(P : Measure Configuration)) ≤
        (4 * a / b) * (C * Real.log (2 + 3 * b)) := by
  let Q := C * Real.log (2 + 3 * b)
  have hQ : 0 ≤ Q := mul_nonneg hC (Real.log_nonneg (by linarith))
  obtain ⟨hOuter, hEq⟩ :=
    integral_rigidityPlateauDiscrepancy_mul_eq (countMoment_ne_top_of_log hV) ha hb
  have hBound := setIntegral_mono_on hOuter (integrable_const (4 * a * Q)) measurableSet_Icc
    (fun s hs =>
      (integral_plateauCovarianceKernel_le hS hI hC hV (ha.le.trans hs.1) (hs.2.trans hab)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hs.2]) hQ))
  rw [setIntegral_const, Real.volume_real_Icc, show 2 * a - a = a by ring,
    max_eq_left ha.le, smul_eq_mul] at hBound
  rw [hEq]
  apply (div_le_iff₀ (mul_pos ha hb)).mpr
  exact hBound.trans_eq (by
    change a * (4 * a * Q) = (4 * a / b) * Q * (a * b)
    field_simp [hb.ne'])

end

end SineBetaDLR

end
