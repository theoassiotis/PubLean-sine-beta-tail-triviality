module

public import SineBetaMom.SpectralWeightGammaDensity
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Finite product of real densities with ordinary product reference measure. -/
theorem pi_withDensity_ofReal {n : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) (hn : ∀ i, 0 ≤ᵐ[μ i] f i) :
    (Measure.pi fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  let _ (i : Fin n) : IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (f i x))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (hf i) (hn i)]
    exact ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s hs
  let μs (i : Fin n) := (μ i).restrict (s i)
  have hInt (i : Fin n) : Integrable (f i) (μs i) := (hf i).restrict
  have hNon (i : Fin n) : 0 ≤ᵐ[μs i] f i := Measure.restrict_le_self.absolutelyContinuous.ae_le (hn i)
  have hNonProd : 0 ≤ᵐ[Measure.pi μs] fun x => ∏ i, f i (x i) := by
    filter_upwards [Measure.ae_le_pi (μ := μs) hNon] with x hx
    exact Finset.prod_nonneg fun i _ => hx i
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hInt) hNonProd,
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg_of_ae (hNon i))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hInt i) (hNon i)]

theorem gammaMeasure_rate_one_eq_restrict_density (a : ℝ) :
    gammaMeasure a 1 =
      ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (gammaPDFReal a 1 x)) := by
  rw [gammaMeasure, ← withDensity_indicator measurableSet_Ioi]
  apply withDensity_congr_ae
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  by_cases hPos : 0 < x
  · rw [indicator_of_mem hPos, gammaPDF]
  · have hNeg : x < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hx
    rw [indicator_of_notMem hPos, gammaPDF_of_neg hNeg]

theorem integrable_gammaPDFReal_rate_one {a : ℝ} (ha : 0 < a) :
    Integrable (gammaPDFReal a 1) volume := by
  have hN : 0 ≤ᵐ[volume] gammaPDFReal a 1 :=
    Eventually.of_forall (gammaPDFReal_nonneg ha zero_lt_one)
  refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hN, ← show (fun x => gammaPDF a 1 x) =
    (fun x => ENNReal.ofReal (gammaPDFReal a 1 x)) from rfl, lintegral_gammaPDF_eq_one ha zero_lt_one]
  exact ENNReal.one_lt_top

noncomputable def spectralGammaRawWeightVolume (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioi 0)

def spectralGammaPositiveWeightSet (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ => Ioi 0

theorem isOpen_spectralGammaPositiveWeightSet (N : ℕ) : IsOpen (spectralGammaPositiveWeightSet N) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi

theorem spectralGammaRawWeightVolume_eq_restrict (N : ℕ) :
    spectralGammaRawWeightVolume N = volume.restrict (spectralGammaPositiveWeightSet N) := by
  rw [spectralGammaPositiveWeightSet, spectralGammaRawWeightVolume, volume_pi,
    Measure.restrict_pi_pi]

instance spectralGammaRawWeightVolume_sigmaFinite (N : ℕ) :
    SigmaFinite (spectralGammaRawWeightVolume N) := by
  unfold spectralGammaRawWeightVolume
  infer_instance

noncomputable def spectralGammaRawWeightLaw (a : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ => gammaMeasure a 1

theorem spectralGammaRawWeightLaw_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (N : ℕ) :
    IsProbabilityMeasure (spectralGammaRawWeightLaw a N) := by
  let _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  unfold spectralGammaRawWeightLaw
  infer_instance

theorem spectralGammaRawWeightLaw_eq_withDensity {a : ℝ} (ha : 0 < a) (N : ℕ) :
    spectralGammaRawWeightLaw a N = (spectralGammaRawWeightVolume N).withDensity
      (fun w => ENNReal.ofReal (∏ i, gammaPDFReal a 1 (w i))) := by
  unfold spectralGammaRawWeightLaw spectralGammaRawWeightVolume
  simp_rw [gammaMeasure_rate_one_eq_restrict_density]
  apply pi_withDensity_ofReal
  · exact fun _ => (integrable_gammaPDFReal_rate_one ha).restrict
  · exact fun _ => Eventually.of_forall (gammaPDFReal_nonneg ha zero_lt_one)

theorem spectralGammaDiskShape_eq_verblunsky {n : ℕ} (β : ℝ) (j : Fin n) :
    β * (((n - j.val - 1 : ℕ) : ℝ) + 1) / 2 = spectralGammaDiskShape β j := by
  have hNat : n - j.val - 1 + 1 = n - j.val :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt j.isLt))
  have hReal : ((n - j.val - 1 : ℕ) : ℝ) + 1 = ((n - j.val : ℕ) : ℝ) := by exact_mod_cast hNat
  rw [hReal, spectralGammaDiskShape]
  ring

theorem measurable_spectralGammaDiskDensity (β : ℝ) {n : ℕ} (j : Fin n) :
    Measurable (spectralGammaDiskDensity β j) := by
  unfold spectralGammaDiskDensity
  fun_prop

theorem spectralGammaDiskDensity_pos {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (j : Fin n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < spectralGammaDiskDensity β j z := by
  have h : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hR : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z, mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖z‖ by positivity)]
  exact mul_pos (div_pos (spectralGammaDiskShape_pos hβ j) Real.pi_pos) (Real.rpow_pos_of_pos hR _)

theorem spectralGammaDiskLaw_eq_withDensity {β : ℝ} (hβ : 0 < β) {n : ℕ} (j : Fin n) :
    verblunskyLaw β (n - j.val - 1) =
      ((volume : Measure ℂ).restrict (Metric.ball 0 1)).withDensity
        (fun z => ENNReal.ofReal (spectralGammaDiskDensity β j z)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_spectralGammaDiskDensity β j).ennreal_ofReal hf]
  simpa only [Pi.mul_apply, spectralGammaDiskDensity, spectralGammaDiskShape_eq_verblunsky β j] using
    lintegral_verblunskyLaw_disk β hβ (n - j.val - 1) hf

theorem integrable_spectralGammaDiskDensity {β : ℝ} (hβ : 0 < β) {n : ℕ} (j : Fin n) :
    Integrable (spectralGammaDiskDensity β j) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
  have hn : 0 ≤ᵐ[(volume : Measure ℂ).restrict (Metric.ball 0 1)] spectralGammaDiskDensity β j :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx =>
      (spectralGammaDiskDensity_pos hβ j hx).le
  refine ⟨(measurable_spectralGammaDiskDensity β j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn, ← Measure.restrict_univ (μ := volume.restrict (Metric.ball (0 : ℂ) 1)),
    ← withDensity_apply _ MeasurableSet.univ, ← spectralGammaDiskLaw_eq_withDensity hβ j]
  have := verblunskyLaw_isProbabilityMeasure hβ (n - j.val - 1)
  rw [measure_univ]
  exact ENNReal.one_lt_top

theorem uniformAngle_eq_open_withDensity :
    uniformAngle = ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)).withDensity
      (fun _ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) := by
  rw [uniformAngle, withDensity_const, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hVol : angleVolume = (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi) := by
    exact (Measure.restrict_congr_set Ioo_ae_eq_Ico).symm
  rw [hVol]

noncomputable def spectralGammaTargetVolume (n : ℕ) : Measure (SpectralGammaTarget n) :=
  ((volume : Measure ℝ).restrict (Ioi 0)).prod
    ((Measure.pi fun _ : Fin n => (volume : Measure ℂ).restrict (Metric.ball 0 1)).prod
      ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)))

noncomputable def spectralGammaTargetDomain (n : ℕ) : Set (SpectralGammaTarget n) :=
  Ioi 0 ×ˢ ((Set.univ.pi fun _ : Fin n => Metric.ball (0 : ℂ) 1) ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_spectralGammaTargetDomain (n : ℕ) : IsOpen (spectralGammaTargetDomain n) :=
  isOpen_Ioi.prod ((isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball).prod isOpen_Ioo)

theorem spectralGammaTargetVolume_eq_restrict (n : ℕ) :
    spectralGammaTargetVolume n = volume.restrict (spectralGammaTargetDomain n) := by
  rw [spectralGammaTargetVolume, spectralGammaTargetDomain,
    Measure.volume_eq_prod ℝ ((Fin n → ℂ) × ℝ), ← Measure.prod_restrict,
    Measure.volume_eq_prod (Fin n → ℂ) ℝ, ← Measure.prod_restrict,
    volume_pi, Measure.restrict_pi_pi]

/-- Independent total mass, descending disk parameters and terminal phase. -/
noncomputable def spectralGammaTargetLaw (β : ℝ) (n : ℕ) : Measure (SpectralGammaTarget n) :=
  (gammaMeasure ((n + 1 : ℕ) * (β / 2)) 1).prod
    ((Measure.pi fun j : Fin n => verblunskyLaw β (n - j.val - 1)).prod uniformAngle)

theorem spectralGammaTargetLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (spectralGammaTargetLaw β n) := by
  have hA : 0 < ((n + 1 : ℕ) : ℝ) * (β / 2) := mul_pos (by positivity) (half_pos hβ)
  let _ : IsProbabilityMeasure (gammaMeasure ((n + 1 : ℕ) * (β / 2)) 1) :=
    isProbabilityMeasure_gammaMeasure hA zero_lt_one
  let _ (j : Fin n) : IsProbabilityMeasure (verblunskyLaw β (n - j.val - 1)) :=
    verblunskyLaw_isProbabilityMeasure hβ _
  unfold spectralGammaTargetLaw
  infer_instance

theorem spectralGammaTargetLaw_eq_withDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    spectralGammaTargetLaw β n = (spectralGammaTargetVolume n).withDensity
      (fun p => ENNReal.ofReal (spectralGammaTargetDensity β p.1 p.2.1)) := by
  let A := ((n + 1 : ℕ) : ℝ) * (β / 2)
  have hA : 0 < A := mul_pos (by positivity) (half_pos hβ)
  have hDisk : (Measure.pi fun j : Fin n => verblunskyLaw β (n - j.val - 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℂ).restrict (Metric.ball 0 1)).withDensity
        (fun α => ENNReal.ofReal (∏ j, spectralGammaDiskDensity β j (α j))) := by
    simp_rw [spectralGammaDiskLaw_eq_withDensity hβ]
    apply pi_withDensity_ofReal
    · exact integrable_spectralGammaDiskDensity hβ
    · exact fun j => (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hz =>
        (spectralGammaDiskDensity_pos hβ j hz).le
  have hmDisk : Measurable (fun α : Fin n → ℂ => ENNReal.ofReal
      (∏ j, spectralGammaDiskDensity β j (α j))) :=
    (Finset.measurable_prod _ fun j _ =>
      (measurable_spectralGammaDiskDensity β j).comp (measurable_pi_apply j)).ennreal_ofReal
  have hmGamma := (measurable_gammaPDFReal A 1).ennreal_ofReal
  have hmTerminal : Measurable (fun _ : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹)) := measurable_const
  have hmInner : Measurable (fun p : (Fin n → ℂ) × ℝ =>
      ENNReal.ofReal (∏ j, spectralGammaDiskDensity β j (p.1 j)) * ENNReal.ofReal ((2 * Real.pi)⁻¹)) :=
    (hmDisk.comp measurable_fst).mul (hmTerminal.comp measurable_snd)
  unfold spectralGammaTargetLaw
  rw [gammaMeasure_rate_one_eq_restrict_density, hDisk, uniformAngle_eq_open_withDensity,
    prod_withDensity hmDisk hmTerminal, prod_withDensity hmGamma hmInner,
    spectralGammaTargetVolume]
  congr 1
  funext p
  have hTerm : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [mul_comm _ (ENNReal.ofReal ((2 * Real.pi)⁻¹)), ← ENNReal.ofReal_mul hTerm,
    ← ENNReal.ofReal_mul (gammaPDFReal_nonneg hA zero_lt_one _)]
  congr 1
  unfold spectralGammaTargetDensity
  ring

end SineBetaMom

end
