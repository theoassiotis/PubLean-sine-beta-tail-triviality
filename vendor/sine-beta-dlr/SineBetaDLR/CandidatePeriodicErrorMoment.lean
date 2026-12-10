module

public import SineBetaDLR.CircularPeriodicErrorMoment
public import SineBetaDLR.DilationLaws
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- The actual neutral dilation of a restricted candidate, including its empty
sector. Its length is the observed integer particle count. -/
def candidateNeutralConfiguration (L : ℝ) (hL : 0 < L) (γ : Configuration) : Configuration :=
  if hn : 0 < γ.count (box L) then
    (γ.restrict (box L) (measurableSet_box L)).dilate
      ((γ.count (box L) : ℝ) / L) (div_pos (Nat.cast_pos.mpr hn) hL)
  else Configuration.empty

def candidatePeriodicError (L : ℝ) (hL : 0 < L) (γ : Configuration) : ℝ :=
  periodicConfigurationError (γ.count (box L) : ℝ) (candidateNeutralConfiguration L hL γ)

/-- The exact scaling of the uncapped curvature, including its prescribed
removable and endpoint values. -/
theorem periodicErrorKernel_mul_scale {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (t : ℝ) :
    periodicErrorKernel (a * L) (a * t) = a⁻¹ ^ 2 * periodicErrorKernel L t := by
  have ha0 := ha.ne'
  have hL0 := hL.ne'
  have hz : a * t = 0 ↔ t = 0 := mul_eq_zero.trans (by simp [ha0])
  have he : |a * t| = a * L ↔ |t| = L := by
    rw [abs_mul, abs_of_pos ha, mul_left_cancel_iff_of_pos ha]
  unfold periodicErrorKernel
  simp only [hz, he]
  split_ifs with ht hend
  · subst t
    field_simp
  · simp
  · unfold cyclicGapCurvature
    have hx : Real.pi / (a * L) * (a * t) = Real.pi / L * t := by field_simp
    rw [hx]
    field_simp

private theorem configurationDiscrepancy_dilate_scale
    {a : ℝ} (ha : 0 < a) (γ : Configuration) (t : ℝ) :
    configurationDiscrepancy (γ.dilate a ha) (a * t) =
      (γ.measure (Iio t)).toReal - a * t := by
  unfold configurationDiscrepancy
  change ((γ.measure.map (fun x => a * x)) (Iio (a * t))).toReal - a * t = _
  have hm : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  rw [Measure.map_apply hm measurableSet_Iio]
  congr 2
  congr 1
  ext x
  exact mul_lt_mul_iff_right₀ ha

/-- A closed time-independent discrepancy version on the original box. -/
def candidateLocalBridge (L : ℝ) (p : Configuration × ℝ) : ℝ :=
  (if 0 < p.2 then (p.1.measure.restrict (box L) (Icc 0 p.2)).toReal - p.2 else 0) -
    (p.2 / L) * boxCountDiscrepancy L p.1

theorem measurable_candidateLocalBridge (L : ℝ) : Measurable (candidateLocalBridge L) := by
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_restricted_Icc (box L) (measurableSet_box L) (isBounded_box L) 0).ennreal_toReal.sub
      measurable_snd) measurable_const).sub
    ((measurable_snd.div_const L).mul ((measurable_boxCountDiscrepancy L).comp measurable_fst))

theorem candidateLocalBridge_eq {L : ℝ} (hL : 0 < L) (γ : Configuration)
    {s : ℝ} (hs : s ∈ box L) :
    candidateLocalBridge L (γ, s) = bridgeCountDiscrepancy L s γ := by
  have hs' : s ∈ Icc 0 L := by simpa only [box_of_pos hL] using hs
  unfold candidateLocalBridge bridgeCountDiscrepancy
  congr 1
  by_cases hs0 : 0 < s
  · rw [ite_eq_left hs0, boxCountDiscrepancy_of_pos hs0,
      Measure.restrict_eq_self γ.measure (show Icc 0 s ⊆ box L by
        rw [box_of_pos hL]
        exact Icc_subset_Icc le_rfl hs'.2),
      γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp
  · have hz : s = 0 := le_antisymm (not_lt.mp hs0) hs'.1
    simp [hz]

private theorem integral_box_mul_scale {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (f : ℝ → ℝ) :
    (∫ u in box (a * L), f u) = a * ∫ u in box L, f (a * u) := by
  rw [box_of_pos (mul_pos ha hL), box_of_pos hL,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (mul_pos ha hL).le,
    ← intervalIntegral.integral_of_le hL.le]
  simpa only [mul_zero, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 0) (b := L) a).symm

private theorem dilate_measure_singleton_mul {a : ℝ} (ha : 0 < a)
    (γ : Configuration) (u : ℝ) :
    (γ.dilate a ha).measure {a * u} = γ.measure {u} := by
  change (γ.measure.map (fun x => a * x)) {a * u} = _
  have hm : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  congr 1
  ext x
  exact mul_left_cancel_iff_of_pos ha

/-- Equation (35) pulled back from the neutral cell to the original candidate
cell. This is the exact cancellation of curvature scaling and both Jacobians. -/
theorem periodicConfigurationError_dilate_eq_strict_bridge
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (η : Configuration)
    (hη : η ∈ Configuration.fibre (box L) N) (hs : η.Simple)
    (h0 : η.measure {0} = 0) (hLAtom : η.measure {L} = 0) :
    periodicConfigurationError (N : ℝ)
      (η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)) =
      ∫ u in box L, ∫ v in box L,
        ((η.measure (Iio u)).toReal - ((N : ℝ) / L) * u) *
        ((η.measure (Iio v)).toReal - ((N : ℝ) / L) * v) * periodicErrorKernel L (u - v) := by
  let a := (N : ℝ) / L
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hN) hL
  have han : a * L = (N : ℝ) := div_mul_cancel₀ _ hL.ne'
  have hd : η.dilate a ha ∈ Configuration.fibre (box (N : ℝ)) N := by
    simpa only [han] using Configuration.dilate_fibre ha hL hη
  have hdz : (η.dilate a ha).measure {0} = 0 := by
    simpa only [mul_zero] using (dilate_measure_singleton_mul ha η 0).trans h0
  have hdn : (η.dilate a ha).measure {(N : ℝ)} = 0 := by
    rw [← han, dilate_measure_singleton_mul ha η L, hLAtom]
  rw [periodicConfigurationError_eq_cumulative N hN _ hd
    (Configuration.dilate_simple ha hs) hdz hdn]
  rw [← han, integral_box_mul_scale ha hL]
  simp_rw [integral_box_mul_scale ha hL, configurationDiscrepancy_dilate_scale ha]
  simp_rw [show ∀ u v : ℝ, a * u - a * v = a * (u - v) by intros; ring,
    periodicErrorKernel_mul_scale ha hL]
  let F := fun u v : ℝ => ((η.measure (Iio u)).toReal - a * u) *
    ((η.measure (Iio v)).toReal - a * v) * periodicErrorKernel L (u - v)
  have he (u v : ℝ) : ((η.measure (Iio u)).toReal - a * u) *
      ((η.measure (Iio v)).toReal - a * v) *
        (a⁻¹ ^ 2 * periodicErrorKernel L (u - v)) = a⁻¹ ^ 2 * F u v := by
    dsimp [F]
    ring
  simp_rw [he, integral_const_mul]
  change a * (a * (a⁻¹ ^ 2 * ∫ u in box L, ∫ v in box L, F u v)) = _
  have hc : a * (a * a⁻¹ ^ 2) = 1 := by field_simp
  have heq : a * L / L = a := by field_simp
  rw [heq]
  change a * (a * (a⁻¹ ^ 2 * ∫ u in box L, ∫ v in box L, F u v)) =
    ∫ u in box L, ∫ v in box L, F u v
  calc
    _ = (a * (a * a⁻¹ ^ 2)) * ∫ u in box L, ∫ v in box L, F u v := by ring
    _ = _ := by rw [hc, one_mul]

/-- Jointly Borel strict bridge, appropriate to the uncapped Eq. (35). -/
def candidateStrictBridge (L : ℝ) (p : Configuration × ℝ) : ℝ :=
  (p.1.measure.restrict (box L) (Iio p.2)).toReal -
    (p.2 / L) * (p.1.count (box L) : ℝ)

theorem measurable_candidateStrictBridge (L : ℝ) : Measurable (candidateStrictBridge L) := by
  let κ := restrictedCountKernel (box L) (measurableSet_box L)
  let _ : IsSFiniteKernel κ := restrictedCountKernel_sFinite (measurableSet_box L) (isBounded_box L)
  let κ' : Kernel (Configuration × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ')
    (measurableSet_lt measurable_snd measurable_fst.snd)
  exact hm.ennreal_toReal.sub ((measurable_snd.div_const L).mul
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count (measurableSet_box L))).comp measurable_fst))

/-- Pathwise candidate identity. Empty cells have exactly zero error. -/
theorem candidatePeriodicError_eq_strict_bridge {L : ℝ} (hL : 0 < L)
    (γ : Configuration) (hs : γ.Simple) (h0 : γ.measure {0} = 0)
    (hLAtom : γ.measure {L} = 0) :
    candidatePeriodicError L hL γ = ∫ u in box L, ∫ v in box L,
      candidateStrictBridge L (γ, u) * candidateStrictBridge L (γ, v) *
        periodicErrorKernel L (u - v) := by
  let η := γ.restrict (box L) (measurableSet_box L)
  let N := γ.count (box L)
  have hη : η ∈ Configuration.fibre (box L) N := γ.restrict_fibre (measurableSet_box L) (isBounded_box L)
  have hηs : η.Simple := Configuration.restrict_simple hs (measurableSet_box L)
  have hz : η.measure {0} = 0 := (Measure.restrict_apply_le _ _).trans h0.le |>.antisymm (zero_le)
  have hLz : η.measure {L} = 0 := (Measure.restrict_apply_le _ _).trans hLAtom.le |>.antisymm (zero_le)
  by_cases hN : 0 < N
  · have he := periodicConfigurationError_dilate_eq_strict_bridge hL hN η hη hηs hz hLz
    change periodicConfigurationError (N : ℝ) (if hn : 0 < N then _ else _) = _
    rw [dite_eq_left hN, he]
    apply setIntegral_congr_fun (measurableSet_box L)
    intro u hu
    apply setIntegral_congr_fun (measurableSet_box L)
    intro v hv
    unfold candidateStrictBridge
    change _ = (((η.measure (Iio u)).toReal - u / L * N) *
      ((η.measure (Iio v)).toReal - v / L * N) * _)
    ring
  · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    have hzero : η.measure = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      change γ.measure.restrict (box L) univ = 0
      rw [Measure.restrict_apply_univ, γ.measure_eq_count (measurableSet_box L) (isBounded_box L)]
      change (N : ℝ≥0∞) = 0
      simp [hN0]
    change periodicConfigurationError (N : ℝ) (if hn : 0 < N then _ else _) = _
    rw [dite_eq_right hN, hN0, Nat.cast_zero, periodicConfigurationError_empty_zero]
    have he (u : ℝ) : candidateStrictBridge L (γ, u) = 0 := by
      change (η.measure (Iio u)).toReal - (u / L) * (N : ℝ) = 0
      simp [hzero, hN0]
    simp_rw [he]
    simp

private theorem candidateStrictBridge_eq_bridge_of_no_atom {L u : ℝ} (hL : 0 < L)
    (γ : Configuration) (hu : 0 < u) (huL : u ≤ L) (hAtom : γ.measure {u} = 0) :
    candidateStrictBridge L (γ, u) = bridgeCountDiscrepancy L u γ := by
  have hI : γ.measure.restrict (box L) (Iio u) = γ.measure (Ico 0 u) := by
    rw [Measure.restrict_apply measurableSet_Iio, box_of_pos hL]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨htu, ht0, _⟩
      exact ⟨ht0, htu⟩
    · rintro ⟨ht0, htu⟩
      exact ⟨htu, ht0, htu.le.trans huL⟩
  have hEq : γ.measure (Ico 0 u) = γ.measure (Icc 0 u) :=
    measure_congr (Ico_ae_eq_Icc' hAtom)
  rw [candidateStrictBridge, hI, hEq,
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
  simp only [ENNReal.toReal_natCast, bridgeCountDiscrepancy,
    boxCountDiscrepancy_of_pos hu, boxCountDiscrepancy_of_pos hL]
  rw [box_of_pos hL]
  field_simp
  ring

theorem candidateStrictBridge_secondMoment_eq {P : PointProcess}
    (hI : UnitIntensity P) {L u : ℝ} (hL : 0 < L) (hu : 0 < u) (huL : u ≤ L) :
    (∫⁻ γ, ENNReal.ofReal (candidateStrictBridge L (γ, u) ^ 2)
      ∂(P : Measure Configuration)) = bridgeCountDiscrepancySecondMoment P L u := by
  apply lintegral_congr_ae
  filter_upwards [ae_measure_singleton_eq_zero hI u] with γ hγ
  rw [candidateStrictBridge_eq_bridge_of_no_atom hL γ hu huL hγ]

/-- The exact first absolute error moment of the random-count dilated candidate. -/
def candidatePeriodicErrorFirstMoment (P : PointProcess) (L : ℝ) (hL : 0 < L) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)

/-- The variance envelope retains the actual tied-down discrepancy moments. -/
def candidatePeriodicBridgeEnvelope (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, (bridgeCountDiscrepancySecondMoment P L p.1) ^ (1 / 2 : ℝ) *
    (bridgeCountDiscrepancySecondMoment P L p.2) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal |periodicErrorKernel L (p.1 - p.2)|
        ∂(volume.restrict (box L)).prod (volume.restrict (box L))

private theorem measurable_candidate_absolute_integrand (L : ℝ) :
    Measurable (fun z : Configuration × (ℝ × ℝ) =>
      ENNReal.ofReal |candidateStrictBridge L (z.1, z.2.1) *
        candidateStrictBridge L (z.1, z.2.2) * periodicErrorKernel L (z.2.1 - z.2.2)|) := by
  have h1 : Measurable (fun z : Configuration × (ℝ × ℝ) => candidateStrictBridge L (z.1, z.2.1)) :=
    (measurable_candidateStrictBridge L).comp
    (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable (fun z : Configuration × (ℝ × ℝ) => candidateStrictBridge L (z.1, z.2.2)) :=
    (measurable_candidateStrictBridge L).comp
    (measurable_fst.prodMk measurable_snd.snd)
  have h3 : Measurable (fun z : Configuration × (ℝ × ℝ) => periodicErrorKernel L (z.2.1 - z.2.2)) :=
    (measurable_periodicErrorKernel L).comp (measurable_snd.fst.sub measurable_snd.snd)
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using ((h1.mul h2).mul h3).norm.ennreal_ofReal

/-- The precise stochastic first-moment reduction for the actual dilated
candidate. Simplicity is an explicit process premise; intensity removes fixed
endpoint atoms. No independence is used. -/
theorem candidatePeriodicErrorFirstMoment_le_bridgeEnvelope {P : PointProcess}
    (hI : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {L : ℝ} (hL : 0 < L) :
    candidatePeriodicErrorFirstMoment P L hL ≤ candidatePeriodicBridgeEnvelope P L := by
  let ν := (volume.restrict (box L)).prod (volume.restrict (box L))
  let F := fun γ (p : ℝ × ℝ) => ENNReal.ofReal
    |candidateStrictBridge L (γ, p.1) * candidateStrictBridge L (γ, p.2) *
      periodicErrorKernel L (p.1 - p.2)|
  have hF : Measurable (Function.uncurry F) := measurable_candidate_absolute_integrand L
  have hfirst : ∀ᵐ γ ∂(P : Measure Configuration),
      ENNReal.ofReal |candidatePeriodicError L hL γ| ≤ ∫⁻ p, F γ p ∂ν := by
    filter_upwards [hs, ae_measure_singleton_eq_zero hI 0,
      ae_measure_singleton_eq_zero hI L] with γ hγ h0 hLa
    rw [candidatePeriodicError_eq_strict_bridge hL γ hγ h0 hLa]
    have hFg : Measurable (F γ) := hF.of_uncurry_left
    change _ ≤ ∫⁻ p, F γ p ∂((volume.restrict (box L)).prod (volume.restrict (box L)))
    rw [lintegral_prod (F γ) hFg.aemeasurable]
    have hnorm := enorm_integral_le_lintegral_enorm
      (fun u => ∫ v in box L, candidateStrictBridge L (γ, u) *
        candidateStrictBridge L (γ, v) * periodicErrorKernel L (u - v))
      (μ := volume.restrict (box L))
    simp only [Real.enorm_eq_ofReal_abs] at hnorm
    apply hnorm.trans
    apply lintegral_mono
    intro u
    simpa only [Real.enorm_eq_ofReal_abs, F] using enorm_integral_le_lintegral_enorm
      (fun v => candidateStrictBridge L (γ, u) * candidateStrictBridge L (γ, v) *
        periodicErrorKernel L (u - v)) (μ := volume.restrict (box L))
  calc
    _ ≤ ∫⁻ γ, ∫⁻ p, F γ p ∂ν ∂(P : Measure Configuration) := lintegral_mono_ae hfirst
    _ = ∫⁻ p, ∫⁻ γ, F γ p ∂(P : Measure Configuration) ∂ν :=
      lintegral_lintegral_swap hF.aemeasurable
    _ ≤ _ := by
      apply lintegral_mono_ae
      have hm : ∀ᵐ p ∂ν, p.1 ∈ Ioo 0 L ∧ p.2 ∈ Ioo 0 L := by
        apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo.preimage measurable_fst).inter
          (measurableSet_Ioo.preimage measurable_snd))).mpr
        have hi : ∀ᵐ u ∂volume.restrict (box L), u ∈ Ioo 0 L := by
          rw [box_of_pos hL, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [hi] with u hu
        filter_upwards [hi] with v hv
        exact ⟨hu, hv⟩
      filter_upwards [hm] with p hp
      have hmeas (u : ℝ) : Measurable (fun γ => candidateStrictBridge L (γ, u)) :=
        (measurable_candidateStrictBridge L).comp (measurable_id.prodMk measurable_const)
      have hcs := lintegral_abs_mul_le_rpow (P : Measure Configuration) (hmeas p.1) (hmeas p.2)
      rw [candidateStrictBridge_secondMoment_eq hI hL hp.1.1 hp.1.2.le,
        candidateStrictBridge_secondMoment_eq hI hL hp.2.1 hp.2.2.le] at hcs
      have he (γ : Configuration) : F γ p =
          ENNReal.ofReal |candidateStrictBridge L (γ, p.1) * candidateStrictBridge L (γ, p.2)| *
            ENNReal.ofReal |periodicErrorKernel L (p.1 - p.2)| := by
        dsimp only [F]
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      simp_rw [he]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' hcs le_rfl

/-- The original-cell bridge profile in the explicit linear discrepancy bound. -/
def candidateBridgeProfile (L u : ℝ) : ℝ := u * (L - u) / L

def candidateLinearPeriodicEnvelope (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.sqrt (candidateBridgeProfile L p.1 * candidateBridgeProfile L p.2) *
    periodicKernelEnvelope L (p.1 - p.2))
      ∂(volume.restrict (box L)).prod (volume.restrict (box L))

private theorem candidate_sqrt_product {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal (C * a)) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (C * b)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C * Real.sqrt (a * b)) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg hC ha),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  congr 1
  rw [show C * a * (C * b) = C ^ 2 * (a * b) by ring,
    Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]

/-- Explicit linear-discrepancy specialization of the exact candidate envelope. -/
theorem candidatePeriodicBridgeEnvelope_le_linear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    candidatePeriodicBridgeEnvelope P L ≤
      ENNReal.ofReal (2 * C * periodicErrorKernelBound) * candidateLinearPeriodicEnvelope L := by
  let ν := (volume.restrict (box L)).prod (volume.restrict (box L))
  unfold candidatePeriodicBridgeEnvelope candidateLinearPeriodicEnvelope
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hm : ∀ᵐ p ∂ν, p.1 ∈ Ioo 0 L ∧ p.2 ∈ Ioo 0 L := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_Ioo.preimage measurable_snd))).mpr
    have hi : ∀ᵐ u ∂volume.restrict (box L), u ∈ Ioo 0 L := by
      rw [box_of_pos hL, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi] with u hu
    filter_upwards [hi] with v hv
    exact ⟨hu, hv⟩
  filter_upwards [hm] with p hp
  have hprof (u : ℝ) (hu : u ∈ Ioo 0 L) : 0 ≤ candidateBridgeProfile L u := by
    unfold candidateBridgeProfile
    exact div_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hL.le
  have hv (u : ℝ) (hu : u ∈ Ioo 0 L) : bridgeCountDiscrepancySecondMoment P L u ≤
      ENNReal.ofReal ((2 * C) * candidateBridgeProfile L u) := by
    convert bridgeCountDiscrepancySecondMoment_le_linear_bound hP hI hC hV hL hu.1.le hu.2.le using 1
    congr 1
    unfold candidateBridgeProfile
    ring
  have hgap : |p.1 - p.2| < L := by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hk := periodicErrorKernel_bounds hL hgap
  have hkabs : |periodicErrorKernel L (p.1 - p.2)| ≤
      periodicErrorKernelBound * periodicKernelEnvelope L (p.1 - p.2) := by
    simpa only [abs_of_nonneg hk.1, periodicKernelEnvelope] using hk.2
  calc
    _ ≤ ((ENNReal.ofReal ((2 * C) * candidateBridgeProfile L p.1)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal ((2 * C) * candidateBridgeProfile L p.2)) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (periodicErrorKernelBound * periodicKernelEnvelope L (p.1 - p.2)) := by
      apply mul_le_mul' _ (ENNReal.ofReal_le_ofReal hkabs)
      gcongr
      · exact hv p.1 hp.1
      · exact hv p.2 hp.2
    _ = _ := by
      rw [candidate_sqrt_product (by positivity) (hprof p.1 hp.1) (hprof p.2 hp.2),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) periodicErrorKernelBound_pos.le)]
      congr 1
      ring

/-- A complete first absolute bound for the actual candidate, with the precise
spatial envelope and the source's explicit linear discrepancy constant. -/
theorem candidatePeriodicErrorFirstMoment_le_linear_envelope {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    candidatePeriodicErrorFirstMoment P L hL ≤
      ENNReal.ofReal (2 * C * periodicErrorKernelBound) * candidateLinearPeriodicEnvelope L :=
  (candidatePeriodicErrorFirstMoment_le_bridgeEnvelope hI hs hL).trans
    (candidatePeriodicBridgeEnvelope_le_linear hP hI hC hV hL)

/-- The rescaled stochastic envelope vanishes at each fixed pair of interior
fractions under the explicit sublinear count-discrepancy premise. -/
theorem candidate_rescaled_bridge_envelope_tendsto_zero {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : SublinearCountDiscrepancy P)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    Tendsto (fun L : ℝ =>
      (bridgeCountDiscrepancySecondMoment P L (L * x) / ENNReal.ofReal L) ^ (1 / 2 : ℝ) *
      (bridgeCountDiscrepancySecondMoment P L (L * y) / ENNReal.ofReal L) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal |periodicErrorKernel 1 (x - y)|) atTop (𝓝 0) := by
  have h1 := (bridgeCountDiscrepancySecondMoment_sublinear hP hI hV hx.1 hx.2).ennrpow_const (1 / 2 : ℝ)
  have h2 := (bridgeCountDiscrepancySecondMoment_sublinear hP hI hV hy.1 hy.2).ennrpow_const (1 / 2 : ℝ)
  simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
  have ht := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) h2 (Or.inr ENNReal.zero_ne_top)
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr ENNReal.ofReal_ne_top)

private theorem box_measure_eq_scaled_unit {L : ℝ} (hL : 0 < L) :
    (volume : Measure ℝ).restrict (box L) = ENNReal.ofReal L •
      ((volume : Measure ℝ).restrict (box 1)).map (fun u => L * u) := by
  have hv (t : ℝ) (ht : 0 < t) : volume (box t) = ENNReal.ofReal t := by
    simp [box_of_pos ht, Real.volume_Icc]
  have hm := uniformOn_box_map_mul hL (by norm_num : (0 : ℝ) < 1)
  rw [mul_one] at hm
  simp only [uniformOn, hv 1 (by norm_num), hv L hL,
    ENNReal.ofReal_one, inv_one, one_smul] at hm
  rw [hm, smul_smul,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hL)) ENNReal.ofReal_ne_top, one_smul]

private theorem lintegral_pair_box_scale {L : ℝ} (hL : 0 < L)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(volume.restrict (box L)).prod (volume.restrict (box L))) =
      ENNReal.ofReal L ^ 2 * ∫⁻ p, f (L * p.1, L * p.2)
        ∂(volume.restrict (box 1)).prod (volume.restrict (box 1)) := by
  have hm : Measurable (fun u : ℝ => L * u) := measurable_id.const_mul L
  rw [box_measure_eq_scaled_unit hL, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.map_prod_map _ _ hm hm,
    lintegral_smul_measure, lintegral_map' hf.aemeasurable (by fun_prop)]
  simp only [smul_eq_mul, pow_two]
  congr 1

private theorem candidateBridgeProfile_scale {L : ℝ} (hL : 0 < L) (u : ℝ) :
    candidateBridgeProfile L (L * u) = L * candidateBridgeProfile 1 u := by
  unfold candidateBridgeProfile
  field_simp

private theorem periodicKernelEnvelope_scale {L : ℝ} (hL : 0 < L) (t : ℝ) :
    periodicKernelEnvelope L (L * t) = L⁻¹ ^ 2 * periodicKernelEnvelope 1 t := by
  unfold periodicKernelEnvelope
  rw [abs_mul, abs_of_pos hL, show L - L * |t| = L * (1 - |t|) by ring]
  by_cases ht : 1 - |t| = 0
  · simp only [ht, mul_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero, add_zero]
    field_simp
  · field_simp

/-- The deterministic linear-variance envelope scales exactly like length. -/
theorem candidateLinearPeriodicEnvelope_scale {L : ℝ} (hL : 0 < L) :
    candidateLinearPeriodicEnvelope L = ENNReal.ofReal L * candidateLinearPeriodicEnvelope 1 := by
  unfold candidateLinearPeriodicEnvelope
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
      (Real.sqrt (candidateBridgeProfile L p.1 * candidateBridgeProfile L p.2) *
        periodicKernelEnvelope L (p.1 - p.2))) := by
    unfold candidateBridgeProfile periodicKernelEnvelope
    fun_prop
  rw [lintegral_pair_box_scale hL hm]
  have he (p : ℝ × ℝ) : ENNReal.ofReal
      (Real.sqrt (candidateBridgeProfile L (L * p.1) * candidateBridgeProfile L (L * p.2)) *
        periodicKernelEnvelope L (L * p.1 - L * p.2)) =
      ENNReal.ofReal L⁻¹ * ENNReal.ofReal
        (Real.sqrt (candidateBridgeProfile 1 p.1 * candidateBridgeProfile 1 p.2) *
          periodicKernelEnvelope 1 (p.1 - p.2)) := by
    rw [candidateBridgeProfile_scale hL, candidateBridgeProfile_scale hL,
      show L * p.1 - L * p.2 = L * (p.1 - p.2) by ring,
      periodicKernelEnvelope_scale hL,
      show L * candidateBridgeProfile 1 p.1 * (L * candidateBridgeProfile 1 p.2) =
        L ^ 2 * (candidateBridgeProfile 1 p.1 * candidateBridgeProfile 1 p.2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hL,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    congr 1
    field_simp
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_pow hL.le 2, ← ENNReal.ofReal_mul (sq_nonneg _),
    show L ^ 2 * L⁻¹ = L by field_simp]

private theorem candidateBridgeProfile_le_unit_variance {u : ℝ} (hu : u ∈ Icc 0 1) :
    candidateBridgeProfile 1 u ≤ periodicVarianceProfile (periodicCellMargin 1 u) := by
  let m := periodicCellMargin 1 u
  have hm0 : 0 ≤ m := periodicCellMargin_nonneg hu
  have hm1 : m ≤ u := min_le_left _ _
  have hm2 : m ≤ 1 - u := min_le_right _ _
  have hmhalf : m ≤ 1 / 2 := by linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hmLog : m ≤ Real.log (2 + m) := hmhalf.trans (hlog.trans
    (Real.log_le_log (by norm_num) (by linarith)))
  change candidateBridgeProfile 1 u ≤ min m (Real.log (2 + m))
  rw [min_eq_left hmLog]
  change u * (1 - u) / 1 ≤ min u (1 - u)
  apply le_min <;> nlinarith [sq_nonneg u, sq_nonneg (1 - u)]

/-- A finite, explicit dominating constant for the unit-cell linear profile.
It follows from the already checked circular envelope at N=1. -/
theorem candidateLinearPeriodicEnvelope_one_le :
    candidateLinearPeriodicEnvelope 1 ≤
      ENNReal.ofReal (circularPeriodicEnvelopeConstant * Real.log 3 ^ 2) := by
  apply le_trans (b := circularPeriodicErrorEnvelope 1) _ (by
    simpa only [Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] using circularPeriodicErrorEnvelope_le 1 (by decide))
  unfold candidateLinearPeriodicEnvelope circularPeriodicErrorEnvelope
  have hmem : ∀ᵐ p ∂(volume.restrict (box 1)).prod (volume.restrict (box 1)),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd))).mpr
    have hi : ∀ᵐ u ∂volume.restrict (box 1), u ∈ Icc (0 : ℝ) 1 := by
      rw [box_of_pos (by norm_num : (0 : ℝ) < 1)]
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hi] with u hu
    filter_upwards [hi] with v hv
    exact ⟨hu, hv⟩
  simp only [Nat.cast_one]
  apply lintegral_mono_ae
  filter_upwards [hmem] with p hp
  apply ENNReal.ofReal_le_ofReal
  have hp1 : 0 ≤ candidateBridgeProfile 1 p.1 := by
    unfold candidateBridgeProfile
    exact div_nonneg (mul_nonneg hp.1.1 (sub_nonneg.mpr hp.1.2)) (by norm_num)
  have hp2 : 0 ≤ periodicVarianceProfile (periodicCellMargin 1 p.2) :=
    periodicVarianceProfile_nonneg (periodicCellMargin_nonneg hp.2)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul (candidateBridgeProfile_le_unit_variance hp.1)
    (candidateBridgeProfile_le_unit_variance hp.2) (by
      unfold candidateBridgeProfile
      exact div_nonneg (mul_nonneg hp.2.1 (sub_nonneg.mpr hp.2.2)) (by norm_num))
    (periodicVarianceProfile_nonneg (periodicCellMargin_nonneg hp.1)))
  have hk : 0 ≤ periodicKernelEnvelope 1 (p.1 - p.2) := by unfold periodicKernelEnvelope; positivity
  simpa only [circularPeriodicSpatialEnvelope, Nat.cast_one, mul_comm] using
    mul_le_mul_of_nonneg_right hsqrt hk

/-- The full deterministic envelope has linear growth, with an explicit finite
constant independent of the random particle count. -/
theorem candidateLinearPeriodicEnvelope_le {L : ℝ} (hL : 0 < L) :
    candidateLinearPeriodicEnvelope L ≤
      ENNReal.ofReal (L * circularPeriodicEnvelopeConstant * Real.log 3 ^ 2) := by
  rw [candidateLinearPeriodicEnvelope_scale hL]
  apply (mul_le_mul' le_rfl candidateLinearPeriodicEnvelope_one_le).trans_eq
  rw [← ENNReal.ofReal_mul hL.le]
  congr 1
  ring

/-- Closed first absolute bound for the actual dilated candidate. -/
theorem candidatePeriodicErrorFirstMoment_le_linear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    candidatePeriodicErrorFirstMoment P L hL ≤ ENNReal.ofReal
      (2 * C * periodicErrorKernelBound * circularPeriodicEnvelopeConstant * Real.log 3 ^ 2 * L) := by
  apply (candidatePeriodicErrorFirstMoment_le_linear_envelope hP hI hs hC hV hL).trans
  apply (mul_le_mul' le_rfl (candidateLinearPeriodicEnvelope_le hL)).trans_eq
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) periodicErrorKernelBound_pos.le)]
  congr 1
  ring

private theorem measurable_nat_select {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : α → ℕ} (hn : Measurable n) {f : ℕ → α → β} (hf : ∀ N, Measurable (f N)) :
    Measurable (fun a => f (n a) a) := by
  intro U hU
  have hPre : (fun a => f (n a) a) ⁻¹' U =
      ⋃ N : ℕ, n ⁻¹' {N} ∩ f N ⁻¹' U := by
    ext a
    constructor
    · intro ha
      exact mem_iUnion.mpr ⟨n a, rfl, ha⟩
    · intro ha
      obtain ⟨N, hN, hF⟩ := mem_iUnion.mp ha
      change n a = N at hN
      simpa only [mem_preimage, hN] using hF
  rw [hPre]
  exact MeasurableSet.iUnion (fun N => (hn (measurableSet_singleton N)).inter (hf N hU))

theorem measurable_candidateNeutralConfiguration {L : ℝ} (hL : 0 < L) :
    Measurable (candidateNeutralConfiguration L hL) := by
  let f : ℕ → Configuration → Configuration := fun N γ =>
    if hN : 0 < N then (γ.restrict (box L) (measurableSet_box L)).dilate
      ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL) else Configuration.empty
  have hm (N : ℕ) : Measurable (f N) := by
    by_cases hN : 0 < N
    · change Measurable (fun γ => if h : 0 < N then _ else _)
      simp only [dite_eq_left hN]
      exact (Configuration.measurable_dilate _).comp
        (Configuration.measurable_restrict (measurableSet_box L))
    · simpa only [f, dite_eq_right hN] using (measurable_const : Measurable (fun _ : Configuration => Configuration.empty))
  exact measurable_nat_select (Configuration.measurable_count (measurableSet_box L)) hm

theorem measurable_candidatePeriodicError {L : ℝ} (hL : 0 < L) :
    Measurable (candidatePeriodicError L hL) := by
  have hm (N : ℕ) : Measurable (fun γ =>
      periodicConfigurationError (N : ℝ) (candidateNeutralConfiguration L hL γ)) :=
    (measurable_periodicConfigurationError (N : ℝ)).comp (measurable_candidateNeutralConfiguration hL)
  exact measurable_nat_select (Configuration.measurable_count (measurableSet_box L)) hm

/-- The actual candidate error is L1 under the explicit linear discrepancy
premise. This conclusion covers the zero-count sector without conditioning. -/
theorem integrable_candidatePeriodicError {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) : Integrable (candidatePeriodicError L hL) (P : Measure Configuration) := by
  refine ⟨(measurable_candidatePeriodicError hL).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs, candidatePeriodicErrorFirstMoment] using
    (lt_of_le_of_lt (candidatePeriodicErrorFirstMoment_le_linear hP hI hs hC hV hL) ENNReal.ofReal_lt_top)

/-- Ordinary-expectation form of the closed candidate first-absolute bound. -/
theorem integral_abs_candidatePeriodicError_le_linear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    (∫ γ, |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)) ≤
      2 * C * periodicErrorKernelBound * circularPeriodicEnvelopeConstant * Real.log 3 ^ 2 * L := by
  have hk := periodicErrorKernelBound_pos.le
  have hc := circularPeriodicEnvelopeConstant_pos.le
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (candidatePeriodicErrorFirstMoment_le_linear hP hI hs hC hV hL)
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have he : (∫ γ, |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)) =
      (candidatePeriodicErrorFirstMoment P L hL).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _))
      (measurable_candidatePeriodicError hL).norm.aestronglyMeasurable
  rw [he]
  exact hb

/-- The complete linear-order candidate estimate, packaged with the paper's
explicit process discrepancy premise and an L1 conclusion. -/
theorem candidatePeriodicError_moment_linear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (hV : LinearCountDiscrepancy P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℝ) (hL : 0 < L),
      Integrable (candidatePeriodicError L hL) (P : Measure Configuration) ∧
      (∫ γ, |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)) ≤ K * L := by
  obtain ⟨C, hC, hV⟩ := hV
  have hk := periodicErrorKernelBound_pos.le
  have hc := circularPeriodicEnvelopeConstant_pos.le
  refine ⟨2 * C * periodicErrorKernelBound * circularPeriodicEnvelopeConstant * Real.log 3 ^ 2,
    by positivity, fun L hL => ⟨?_, ?_⟩⟩
  · exact integrable_candidatePeriodicError hP hI hs hC (fun t ht => by simpa using hV 0 t ht) hL
  · exact integral_abs_candidatePeriodicError_le_linear hP hI hs hC (fun t ht => by simpa using hV 0 t ht) hL

private def candidateLocalVariance (P : PointProcess) (L u : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal (candidateLocalBridge L (γ, u) ^ 2) ∂(P : Measure Configuration)

private theorem measurable_candidateLocalVariance (P : PointProcess) (L : ℝ) :
    Measurable (candidateLocalVariance P L) := by
  have hm : Measurable (fun z : ℝ × Configuration =>
      ENNReal.ofReal (candidateLocalBridge L (z.2, z.1) ^ 2)) :=
    ((measurable_candidateLocalBridge L).comp measurable_swap).pow_const 2 |>.ennreal_ofReal
  exact hm.lintegral_prod_right'

private theorem candidateLocalVariance_eq {P : PointProcess} {L u : ℝ}
    (hL : 0 < L) (hu : u ∈ box L) :
    candidateLocalVariance P L u = bridgeCountDiscrepancySecondMoment P L u := by
  unfold candidateLocalVariance bridgeCountDiscrepancySecondMoment
  exact lintegral_congr (fun γ => by rw [candidateLocalBridge_eq hL γ hu])

private def normalizedCandidateEnvelope (P : PointProcess) (L : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (candidateLocalVariance P L (L * p.1)) ^ (1 / 2 : ℝ) *
    (candidateLocalVariance P L (L * p.2)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal |periodicErrorKernel 1 (p.1 - p.2)| / ENNReal.ofReal L

private theorem measurable_normalizedCandidateEnvelope (P : PointProcess) (L : ℝ) :
    Measurable (normalizedCandidateEnvelope P L) := by
  unfold normalizedCandidateEnvelope
  exact ((((measurable_candidateLocalVariance P L).comp (measurable_fst.const_mul L)).pow_const _).mul
    (((measurable_candidateLocalVariance P L).comp (measurable_snd.const_mul L)).pow_const _)).mul
      (((measurable_periodicErrorKernel 1).comp (measurable_fst.sub measurable_snd)).norm.ennreal_ofReal)
      |>.div_const _

private theorem ennreal_sqrt_product_div (v w : ℝ≥0∞) {L : ℝ} (hL : 0 < L) :
    v ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ) / ENNReal.ofReal L =
      (v / ENNReal.ofReal L) ^ (1 / 2 : ℝ) * (w / ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
  let l := ENNReal.ofReal L
  have hl0 : l ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hL)
  have hlt : l ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ) = l := by
    rw [← ENNReal.rpow_add _ _ hl0 hlt]
    norm_num
  rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
  change _ = (v ^ (1 / 2 : ℝ) / l ^ (1 / 2 : ℝ)) * (w ^ (1 / 2 : ℝ) / l ^ (1 / 2 : ℝ))
  symm
  apply (ENNReal.eq_div_iff hl0 hlt).mpr
  have hr0 : l ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hrt : l ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hlt
  calc
    _ = (v ^ (1 / 2 : ℝ) / l ^ (1 / 2 : ℝ)) * (w ^ (1 / 2 : ℝ) / l ^ (1 / 2 : ℝ)) *
      (l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ)) := by rw [hs]; ac_rfl
    _ = (v ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) *
      (((l ^ (1 / 2 : ℝ))⁻¹ * l ^ (1 / 2 : ℝ)) *
        ((l ^ (1 / 2 : ℝ))⁻¹ * l ^ (1 / 2 : ℝ))) := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hr0 hrt]; simp

private theorem candidatePeriodicBridgeEnvelope_div_eq {P : PointProcess} {L : ℝ} (hL : 0 < L) :
    candidatePeriodicBridgeEnvelope P L / ENNReal.ofReal L =
      ∫⁻ p, normalizedCandidateEnvelope P L p
        ∂(volume.restrict (box 1)).prod (volume.restrict (box 1)) := by
  let f := fun p : ℝ × ℝ => (candidateLocalVariance P L p.1) ^ (1 / 2 : ℝ) *
    (candidateLocalVariance P L p.2) ^ (1 / 2 : ℝ) * ENNReal.ofReal |periodicErrorKernel L (p.1 - p.2)|
  have hf : Measurable f := by
    exact ((((measurable_candidateLocalVariance P L).comp measurable_fst).pow_const _).mul
      (((measurable_candidateLocalVariance P L).comp measurable_snd).pow_const _)).mul
      (((measurable_periodicErrorKernel L).comp (measurable_fst.sub measurable_snd)).norm.ennreal_ofReal)
  have he : candidatePeriodicBridgeEnvelope P L =
      ∫⁻ p, f p ∂(volume.restrict (box L)).prod (volume.restrict (box L)) := by
    apply lintegral_congr_ae
    have hm : ∀ᵐ p ∂(volume.restrict (box L)).prod (volume.restrict (box L)),
        p.1 ∈ box L ∧ p.2 ∈ box L :=
      (Measure.ae_prod_iff_ae_ae (((measurableSet_box L).preimage measurable_fst).inter
        ((measurableSet_box L).preimage measurable_snd))).mpr (by
          filter_upwards [ae_restrict_mem (measurableSet_box L)] with u hu
          filter_upwards [ae_restrict_mem (measurableSet_box L)] with v hv
          exact ⟨hu, hv⟩)
    filter_upwards [hm] with p hp
    dsimp only [f]
    rw [candidateLocalVariance_eq hL hp.1, candidateLocalVariance_eq hL hp.2]
  rw [he, lintegral_pair_box_scale hL hf]
  have hscale (p : ℝ × ℝ) : f (L * p.1, L * p.2) =
      ENNReal.ofReal (L⁻¹ ^ 2) * (candidateLocalVariance P L (L * p.1)) ^ (1 / 2 : ℝ) *
        (candidateLocalVariance P L (L * p.2)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal |periodicErrorKernel 1 (p.1 - p.2)| := by
    dsimp [f]
    have hk := periodicErrorKernel_mul_scale hL (by norm_num : (0 : ℝ) < 1) (p.1 - p.2)
    simp only [mul_one] at hk
    rw [show L * p.1 - L * p.2 = L * (p.1 - p.2) by ring, hk,
      abs_mul, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    ac_rfl
  simp_rw [hscale]
  simp_rw [mul_assoc (ENNReal.ofReal (L⁻¹ ^ 2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_pow hL.le 2, ← ENNReal.ofReal_mul (sq_nonneg _),
    show L ^ 2 * L⁻¹ ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul,
    div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hL)))]
  rfl

/-- Dominated convergence for the exact normalized candidate covariance
envelope. Both discrepancy hypotheses remain explicit process premises. -/
theorem candidatePeriodicBridgeEnvelope_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => candidatePeriodicBridgeEnvelope P L / ENNReal.ofReal L)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hV
  have hV' (t : ℝ) (ht : 0 ≤ t) : countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t) := by
    simpa using hV 0 t ht
  let ν := (volume.restrict (box 1)).prod (volume.restrict (box 1))
  let B := fun p : ℝ × ℝ => ENNReal.ofReal (2 * C * periodicErrorKernelBound) *
    ENNReal.ofReal (Real.sqrt (candidateBridgeProfile 1 p.1 * candidateBridgeProfile 1 p.2) *
      periodicKernelEnvelope 1 (p.1 - p.2))
  have hm : ∀ᵐ p ∂ν, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_Ioo.preimage measurable_snd))).mpr
    have hi : ∀ᵐ u ∂volume.restrict (box 1), u ∈ Ioo (0 : ℝ) 1 := by
      rw [box_of_pos (by norm_num : (0 : ℝ) < 1), Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi] with u hu
    filter_upwards [hi] with v hv
    exact ⟨hu, hv⟩
  have hfin : (∫⁻ p, B p ∂ν) ≠ ∞ := by
    rw [show (∫⁻ p, B p ∂ν) = ENNReal.ofReal (2 * C * periodicErrorKernelBound) *
      candidateLinearPeriodicEnvelope 1 by
        dsimp [B, ν, candidateLinearPeriodicEnvelope]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top candidateLinearPeriodicEnvelope_one_le)
  have hdom : ∀ᶠ L : ℝ in atTop, ∀ᵐ p ∂ν, normalizedCandidateEnvelope P L p ≤ B p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    filter_upwards [hm] with p hp
    have hprof (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ candidateBridgeProfile 1 u := by
      unfold candidateBridgeProfile
      exact div_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) (by norm_num)
    have hvar (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : candidateLocalVariance P L (L * u) ≤
        ENNReal.ofReal ((2 * C * L) * candidateBridgeProfile 1 u) := by
      have hmem : L * u ∈ box L := by
        rw [box_of_pos hL]
        exact ⟨mul_nonneg hL.le hu.1.le, by nlinarith [hu.2]⟩
      rw [candidateLocalVariance_eq hL hmem]
      have hmem' : L * u ∈ Icc 0 L := by simpa only [box_of_pos hL] using hmem
      convert bridgeCountDiscrepancySecondMoment_le_linear_bound hP hI hC hV' hL hmem'.1 hmem'.2 using 1
      congr 1
      unfold candidateBridgeProfile
      field_simp
    have hk := periodicErrorKernel_bounds (by norm_num : (0 : ℝ) < 1)
      (show |p.1 - p.2| < 1 by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
    have hkabs : |periodicErrorKernel 1 (p.1 - p.2)| ≤
        periodicErrorKernelBound * periodicKernelEnvelope 1 (p.1 - p.2) := by
      simpa only [abs_of_nonneg hk.1, periodicKernelEnvelope] using hk.2
    have hprod : (candidateLocalVariance P L (L * p.1)) ^ (1 / 2 : ℝ) *
        (candidateLocalVariance P L (L * p.2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 * C * L) * Real.sqrt (candidateBridgeProfile 1 p.1 * candidateBridgeProfile 1 p.2)) := by
      rw [← candidate_sqrt_product (by positivity) (hprof p.1 hp.1) (hprof p.2 hp.2)]
      gcongr
      · exact hvar p.1 hp.1
      · exact hvar p.2 hp.2
    unfold normalizedCandidateEnvelope B
    apply (ENNReal.div_le_div_right (mul_le_mul' hprod (ENNReal.ofReal_le_ofReal hkabs)) _).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hL,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) periodicErrorKernelBound_pos.le)]
    congr 1
    field_simp
  have hlim : ∀ᵐ p ∂ν, Tendsto (fun L => normalizedCandidateEnvelope P L p) atTop (𝓝 0) := by
    filter_upwards [hm] with p hp
    apply (candidate_rescaled_bridge_envelope_tendsto_zero hP hI hsub hp.1 hp.2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hmem (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : L * u ∈ box L := by
      rw [box_of_pos hL]
      exact ⟨mul_nonneg hL.le hu.1.le, by nlinarith [hu.2]⟩
    unfold normalizedCandidateEnvelope
    rw [candidateLocalVariance_eq hL (hmem p.1 hp.1), candidateLocalVariance_eq hL (hmem p.2 hp.2)]
    rw [← ennreal_sqrt_product_div _ _ hL]
    simp only [div_eq_mul_inv]
    ac_rfl
  have ht := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (f := fun _ => 0) B
    (Eventually.of_forall (fun L => measurable_normalizedCandidateEnvelope P L)) hdom hfin hlim
  simp only [lintegral_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (candidatePeriodicBridgeEnvelope_div_eq hL).symm

/-- Proposition 7.1's actual candidate periodic error is sublinear in first
absolute moment, with no new probabilistic assumption. -/
theorem candidatePeriodicErrorFirstMoment_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (hV : LinearCountDiscrepancy P) (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      candidatePeriodicErrorFirstMoment P L hL / ENNReal.ofReal L else 0) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (candidatePeriodicBridgeEnvelope_sublinear hP hI hV hsub)
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL]
  exact ENNReal.div_le_div_right (candidatePeriodicErrorFirstMoment_le_bridgeEnvelope hI hs hL) _

/-- ENNReal-to-real normalized form for the entropy comparison adapter. -/
theorem candidatePeriodicErrorFirstMoment_toReal_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (hV : LinearCountDiscrepancy P) (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (candidatePeriodicErrorFirstMoment P L hL).toReal / L else 0) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (candidatePeriodicErrorFirstMoment_sublinear hP hI hs hV hsub)
  simp only [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, dite_eq_left hL, ENNReal.toReal_div, ENNReal.toReal_ofReal hL.le]

/-- Equation (51) in ordinary absolute-expectation form, for the faithful
random-count neutral dilation of the original restricted configuration. -/
theorem integral_abs_candidatePeriodicError_sublinear {P : PointProcess}
    (hP : IsStationary P) (hI : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (hV : LinearCountDiscrepancy P) (hsub : SublinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (∫ γ, |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)) / L else 0)
      atTop (𝓝 0) := by
  apply (candidatePeriodicErrorFirstMoment_toReal_sublinear hP hI hs hV hsub).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [dite_eq_left hL]
  congr 1
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _))
    (measurable_candidatePeriodicError hL).norm.aestronglyMeasurable).symm

end
end SineBetaDLR
end
