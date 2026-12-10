module

public import SineBetaDLR.PeriodicCurvatureLimit
public import SineBetaDLR.PeriodicErrorIntegrable
public import SineBetaDLR.DilationMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- The exact variance profile in the pinned Equation (37). -/
def periodicVarianceProfile (s : ℝ) : ℝ := min s (Real.log (2 + s))

def periodicCellMargin (n u : ℝ) : ℝ := min u (n - u)

                                                                            
                                                                              
def LogarithmicCircularCumulativeBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
    (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤
        ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u))

/-- The strict cumulative count, restricted to the deterministic cell, has a
jointly measurable version in configuration and spatial coordinate. -/
def circularCumulativeDiscrepancy (N : ℕ) (p : Configuration × ℝ) : ℝ :=
  (p.1.measure.restrict (box (N : ℝ)) (Iio p.2)).toReal - p.2

theorem measurable_circularCumulativeDiscrepancy (N : ℕ) :
    Measurable (circularCumulativeDiscrepancy N) := by
  let κ := restrictedCountKernel (box (N : ℝ)) (measurableSet_box _)
  let _ : IsSFiniteKernel κ := restrictedCountKernel_sFinite (measurableSet_box _) (isBounded_box _)
  let κ' : Kernel (Configuration × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  let T : Set ((Configuration × ℝ) × ℝ) := {p | p.2 < p.1.2}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst.snd
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ') hT
  exact hm.ennreal_toReal.sub measurable_snd

theorem circularCumulativeDiscrepancy_eq (N : ℕ) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box (N : ℝ))) (u : ℝ) :
    circularCumulativeDiscrepancy N (γ,u) = configurationDiscrepancy γ u := by
  unfold circularCumulativeDiscrepancy configurationDiscrepancy
  have hr : γ.measure.restrict (box (N : ℝ)) = γ.measure := Measure.restrict_eq_self_of_ae_mem hi
  change ((γ.measure.restrict (box (N : ℝ))) (Iio u)).toReal - u = _
  rw [hr]

theorem periodicVarianceProfile_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ periodicVarianceProfile s :=
  le_min hs (Real.log_nonneg (by linarith))

theorem periodicCellMargin_nonneg {n u : ℝ} (hu : u ∈ Icc 0 n) :
    0 ≤ periodicCellMargin n u := le_min hu.1 (sub_nonneg.mpr hu.2)

private theorem ae_periodicGibbs_no_atom {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) (u : ℝ) :
    ∀ᵐ γ ∂periodicGibbsConfigurationLaw β N, γ.measure {u} = 0 := by
  apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton u))).mp
  rw [periodicGibbsConfigurationLaw_intensity hβ N hN (measurableSet_singleton u)]
  exact measure_mono_null inter_subset_left (measure_singleton u)

private theorem cumulative_eq_closed_of_no_atom (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (_hi : γ ∈ Configuration.Inside (box (N : ℝ)))
    {u : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) (hAtom : γ.measure {u} = 0) :
    circularCumulativeDiscrepancy N (γ,u) = (γ.count (Icc 0 u) : ℝ) - u := by
  have hsub : Icc 0 u ⊆ box (N : ℝ) := by
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    exact Icc_subset_Icc le_rfl hu.2
  have hI : γ.measure.restrict (box (N : ℝ)) (Iio u) = γ.measure (Ico 0 u) := by
    rw [Measure.restrict_apply measurableSet_Iio]
    congr 1
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨htu, ht0, _⟩
      exact ⟨ht0, htu⟩
    · rintro ⟨ht0, htu⟩
      exact ⟨htu, ht0, htu.le.trans hu.2⟩
  have hEq : γ.measure (Ico 0 u) = γ.measure (Icc 0 u) := by
    apply measure_congr
    apply ae_iff.mpr
    have hset : {t : ℝ | ¬((t ∈ Ico 0 u) = (t ∈ Icc 0 u))} ⊆ {u} := by
      intro t ht
      by_contra htu
      apply ht
      simp only [eq_iff_iff, mem_Ico, mem_Icc]
      constructor
      · exact fun h => ⟨h.1, h.2.le⟩
      · exact fun h => ⟨h.1, lt_of_le_of_ne h.2 (by simpa using htu)⟩
    exact measure_mono_null hset hAtom
  rw [circularCumulativeDiscrepancy, hI, hEq,
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
  simp

theorem circularCumulativeDiscrepancy_secondMoment_le {β C : ℝ} (hβ : 0 < β) (_hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤
          ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u)))
    (N : ℕ) (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal ((circularCumulativeDiscrepancy N (γ,u)) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤
        ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u)) := by
  apply le_trans (le_of_eq (lintegral_congr_ae ?_)) (hV N hN u hu)
  filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN,
    ae_periodicGibbs_no_atom hβ N hN u] with γ hγ hAtom
  rw [cumulative_eq_closed_of_no_atom N hN γ hγ.1.1 hu hAtom]


private theorem ofReal_half_product {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal (C * a)) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (C * b)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C * Real.sqrt (a * b)) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg hC ha),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  congr 1
  rw [show C * a * (C * b) = C ^ 2 * (a * b) by ring,
    Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]

theorem circularCumulativeDiscrepancy_abs_mul_le {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤
          ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u)))
    (N : ℕ) (hN : 0 < N) {u v : ℝ} (hu : u ∈ Icc 0 (N : ℝ)) (hv : v ∈ Icc 0 (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal |circularCumulativeDiscrepancy N (γ,u) * circularCumulativeDiscrepancy N (γ,v)|
      ∂periodicGibbsConfigurationLaw β N) ≤
        ENNReal.ofReal (C * Real.sqrt (periodicVarianceProfile (periodicCellMargin (N : ℝ) u) *
          periodicVarianceProfile (periodicCellMargin (N : ℝ) v))) := by
  have hm (t : ℝ) : Measurable (fun γ : Configuration => circularCumulativeDiscrepancy N (γ,t)) :=
    (measurable_circularCumulativeDiscrepancy N).comp (measurable_id.prodMk measurable_const)
  apply (lintegral_abs_mul_le_rpow (periodicGibbsConfigurationLaw β N) (hm u) (hm v)).trans
  calc
    _ ≤ (ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u))) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) v))) ^ (1 / 2 : ℝ) := by
      gcongr
      · exact circularCumulativeDiscrepancy_secondMoment_le hβ hC hV N hN hu
      · exact circularCumulativeDiscrepancy_secondMoment_le hβ hC hV N hN hv
    _ = _ := ofReal_half_product hC
      (periodicVarianceProfile_nonneg (periodicCellMargin_nonneg hu))
      (periodicVarianceProfile_nonneg (periodicCellMargin_nonneg hv))

/-- The deterministic positive envelope from (36). -/
def periodicKernelEnvelope (n t : ℝ) : ℝ := 1 / n ^ 2 + 1 / (n - |t|) ^ 2

def circularPeriodicSpatialEnvelope (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  periodicKernelEnvelope (N : ℝ) (p.1 - p.2) *
    Real.sqrt (periodicVarianceProfile (periodicCellMargin (N : ℝ) p.1) *
      periodicVarianceProfile (periodicCellMargin (N : ℝ) p.2))

def circularPeriodicErrorEnvelope (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (circularPeriodicSpatialEnvelope N p)
    ∂(volume.restrict (box (N : ℝ))).prod (volume.restrict (box (N : ℝ)))

def circularPeriodicErrorFirstMoment (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N

private theorem measurable_periodic_absolute_integrand (N : ℕ) :
    Measurable (fun p : Configuration × (ℝ × ℝ) => ENNReal.ofReal
      |circularCumulativeDiscrepancy N (p.1,p.2.1) * circularCumulativeDiscrepancy N (p.1,p.2.2) *
        periodicErrorKernel (N : ℝ) (p.2.1 - p.2.2)|) := by
  have h1 : Measurable (fun p : Configuration × (ℝ × ℝ) => circularCumulativeDiscrepancy N (p.1,p.2.1)) :=
    (measurable_circularCumulativeDiscrepancy N).comp
    (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable (fun p : Configuration × (ℝ × ℝ) => circularCumulativeDiscrepancy N (p.1,p.2.2)) :=
    (measurable_circularCumulativeDiscrepancy N).comp
    (measurable_fst.prodMk measurable_snd.snd)
  have h3 : Measurable (fun p : Configuration × (ℝ × ℝ) => periodicErrorKernel (N : ℝ) (p.2.1-p.2.2)) :=
    (measurable_periodicErrorKernel (N : ℝ)).comp (measurable_snd.fst.sub measurable_snd.snd)
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using ((h1.mul h2).mul h3).norm.ennreal_ofReal

/-- Stochastic Eq. (34) reduced to its exact deterministic envelope integral.
The only probabilistic imported result is the explicitly supplied Eq. (37). -/
theorem circularPeriodicErrorFirstMoment_le_envelope {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ) - u) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤
          ENNReal.ofReal (C * periodicVarianceProfile (periodicCellMargin (N : ℝ) u)))
    (N : ℕ) (hN : 0 < N) :
    circularPeriodicErrorFirstMoment β N ≤
      ENNReal.ofReal (C * periodicErrorKernelBound) * circularPeriodicErrorEnvelope N := by
  have : IsProbabilityMeasure (periodicGibbsConfigurationLaw β N) :=
    periodicGibbsConfigurationLaw_probability hβ N
  let P := periodicGibbsConfigurationLaw β N
  let ν := (volume.restrict (box (N : ℝ))).prod (volume.restrict (box (N : ℝ)))
  let F := fun γ (p : ℝ × ℝ) => ENNReal.ofReal
    |circularCumulativeDiscrepancy N (γ,p.1) * circularCumulativeDiscrepancy N (γ,p.2) *
      periodicErrorKernel (N : ℝ) (p.1 - p.2)|
  have hfirst : ∀ᵐ γ ∂P, ENNReal.ofReal |periodicConfigurationError (N : ℝ) γ| ≤ ∫⁻ p, F γ p ∂ν := by
    filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN] with γ hγ
    rw [periodicConfigurationError_eq_cumulative N hN γ hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2,
      ← integral_prod _ (integrable_configurationDiscrepancy_periodicErrorKernel N hN γ
        hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2)]
    have he := enorm_integral_le_lintegral_enorm
      (fun p : ℝ × ℝ => configurationDiscrepancy γ p.1 * configurationDiscrepancy γ p.2 *
        periodicErrorKernel (N : ℝ) (p.1 - p.2)) (μ := ν)
    simpa only [Real.enorm_eq_ofReal_abs, F, circularCumulativeDiscrepancy_eq N γ hγ.1.1] using he
  calc
    _ ≤ ∫⁻ γ, ∫⁻ p, F γ p ∂ν ∂P := lintegral_mono_ae hfirst
    _ = ∫⁻ p, ∫⁻ γ, F γ p ∂P ∂ν :=
      lintegral_lintegral_swap (measurable_periodic_absolute_integrand N).aemeasurable
    _ ≤ ∫⁻ p, ENNReal.ofReal (C * periodicErrorKernelBound) *
        ENNReal.ofReal (circularPeriodicSpatialEnvelope N p) ∂ν := by
      apply lintegral_mono_ae
      have hmem : ∀ᵐ p ∂ν, p.1 ∈ Ioo 0 (N : ℝ) ∧ p.2 ∈ Ioo 0 (N : ℝ) := by
        apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo.preimage measurable_fst).inter
          (measurableSet_Ioo.preimage measurable_snd))).mpr
        have hbox : ∀ᵐ t ∂volume.restrict (box (N : ℝ)), t ∈ Ioo 0 (N : ℝ) := by
          rw [box_of_pos (Nat.cast_pos.mpr hN), Measure.restrict_congr_set
            (Ioo_ae_eq_Icc.symm : Icc (0 : ℝ) (N : ℝ) =ᵐ[volume] Ioo 0 (N : ℝ))]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [hbox] with u hu
        filter_upwards [hbox] with v hv
        exact ⟨hu, hv⟩
      filter_upwards [hmem] with p hp
      have hu : p.1 ∈ Icc 0 (N : ℝ) := ⟨hp.1.1.le, hp.1.2.le⟩
      have hv : p.2 ∈ Icc 0 (N : ℝ) := ⟨hp.2.1.le, hp.2.2.le⟩
      have hgap : |p.1 - p.2| < (N : ℝ) := by
        rw [abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hk := periodicErrorKernel_bounds (Nat.cast_pos.mpr hN) hgap
      have hcs := circularCumulativeDiscrepancy_abs_mul_le hβ hC hV N hN hu hv
      dsimp [F]
      have hmul (γ : Configuration) : ENNReal.ofReal
          |circularCumulativeDiscrepancy N (γ,p.1) * circularCumulativeDiscrepancy N (γ,p.2) *
            periodicErrorKernel (N : ℝ) (p.1-p.2)| =
          ENNReal.ofReal |circularCumulativeDiscrepancy N (γ,p.1) * circularCumulativeDiscrepancy N (γ,p.2)| *
            ENNReal.ofReal |periodicErrorKernel (N : ℝ) (p.1-p.2)| := by
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      simp_rw [hmul]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hkabs : |periodicErrorKernel (N : ℝ) (p.1 - p.2)| ≤
          periodicErrorKernelBound * periodicKernelEnvelope (N : ℝ) (p.1 - p.2) := by
        simpa only [abs_of_nonneg hk.1, periodicKernelEnvelope] using hk.2
      calc
        _ ≤ ENNReal.ofReal (C * Real.sqrt (periodicVarianceProfile (periodicCellMargin (N : ℝ) p.1) *
            periodicVarianceProfile (periodicCellMargin (N : ℝ) p.2))) *
          ENNReal.ofReal (periodicErrorKernelBound * periodicKernelEnvelope (N : ℝ) (p.1 - p.2)) :=
            mul_le_mul' hcs (ENNReal.ofReal_le_ofReal hkabs)
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.sqrt_nonneg _)),
            ← ENNReal.ofReal_mul (mul_nonneg hC periodicErrorKernelBound_pos.le)]
          congr 1
          unfold circularPeriodicSpatialEnvelope
          ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl


/-- The one-dimensional logarithmic envelope controlling the opposite corners. -/
def periodicVarianceRatio (s : ℝ) : ℝ := periodicVarianceProfile s/s

theorem periodicVarianceRatio_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ periodicVarianceRatio s :=
  div_nonneg (periodicVarianceProfile_nonneg hs) hs

theorem periodicVarianceProfile_mono : MonotoneOn periodicVarianceProfile (Ici 0) := by
  intro a ha b hb hab
  exact min_le_min hab (Real.log_le_log (by linarith [ha.out]) (by linarith))

private theorem integrable_periodicVarianceRatio {n : ℝ} (_hn : 0 ≤ n) :
    IntegrableOn periodicVarianceRatio (Icc 0 n) := by
  have hm : Measurable periodicVarianceRatio := by unfold periodicVarianceRatio periodicVarianceProfile; fun_prop
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 n) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (periodicVarianceRatio_nonneg hs.1)]
  by_cases hzero : s = 0
  · simp [periodicVarianceRatio,hzero]
  · change periodicVarianceProfile s/s ≤ 1
    exact (div_le_one (lt_of_le_of_ne hs.1 (Ne.symm hzero))).mpr (min_le_left _ _)

private theorem periodicVarianceRatio_le_logderiv {s : ℝ} (hs : 0 < s) :
    periodicVarianceRatio s ≤ (3+3/Real.log 2)*Real.log (2+s)/(2+s) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2+s) := Real.log_le_log (by norm_num) (by linarith)
  have hden : 0 < 2+s := by linarith
  by_cases hs1 : s ≤ 1
  · have hratio : periodicVarianceRatio s ≤ 1 := (div_le_one hs).mpr (min_le_left _ _)
    apply hratio.trans
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3/Real.log 2 by positivity)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hm
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 2+s)]
  · have hs1' : 1 ≤ s := le_of_lt (lt_of_not_ge hs1)
    calc
      periodicVarianceRatio s ≤ Real.log (2+s)/s := div_le_div_of_nonneg_right (min_le_right _ _) hs.le
      _ ≤ 3*Real.log (2+s)/(2+s) := by
        apply (div_le_div_iff₀ hs hden).mpr
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ 2+s)]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hden.le
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ 2+s), div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlog2.le]

private theorem integral_logderiv (n : ℝ) (hn : 0 ≤ n) :
    (∫ s in Icc (0 : ℝ) n, Real.log (2+s)/(2+s)) =
      (Real.log (2+n)^2-Real.log 2^2)/2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hn]
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) n) :
      HasDerivAt (fun t : ℝ => Real.log (2+t)^2/2) (Real.log (2+s)/(2+s)) s := by
    have hne : 2+s ≠ 0 := by linarith [hs.1]
    convert ((((hasDerivAt_id s).const_add 2).log hne).pow 2).div_const 2 using 1
    · funext t; simp only [id_eq, Pi.pow_apply]
    · simp only [id_eq, Nat.cast_ofNat]
      field_simp
      ring
  have hi : IntervalIntegrable (fun s : ℝ => Real.log (2+s)/(2+s)) volume 0 n := by
    apply ContinuousOn.intervalIntegrable_of_Icc hn
    exact (((continuous_const.add continuous_id).continuousOn.log (fun s hs => by change 2+s ≠ 0; linarith [hs.1])).div
      (continuous_const.add continuous_id).continuousOn (fun s hs => by change 2+s ≠ 0; linarith [hs.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by simpa [uIcc_of_le hn] using hs)) hi]
  simp
  ring

/-- The exact scalar envelope has the pinned logarithm-squared order. -/
theorem integral_periodicVarianceRatio_le {n : ℝ} (hn : 0 ≤ n) :
    (∫ s in Icc (0 : ℝ) n, periodicVarianceRatio s) ≤
      ((3+3/Real.log 2)/2)*Real.log (2+n)^2 := by
  have hcoef : 0 ≤ 3+3/Real.log 2 := by positivity
  have hci : IntegrableOn (fun s : ℝ => (3+3/Real.log 2)*Real.log (2+s)/(2+s)) (Icc 0 n) := by
    have hc : ContinuousOn (fun s : ℝ => Real.log (2+s)/(2+s)) (Icc 0 n) :=
      ((continuous_const.add continuous_id).continuousOn.log (fun s hs => by change 2+s ≠ 0; linarith [hs.1])).div
        (continuous_const.add continuous_id).continuousOn (fun s hs => by change 2+s ≠ 0; linarith [hs.1])
    have he : (fun s : ℝ => (3+3/Real.log 2)*Real.log (2+s)/(2+s)) =
        (fun s : ℝ => (3+3/Real.log 2)*(Real.log (2+s)/(2+s))) := by funext s; ring
    rw [he]
    exact (hc.integrableOn_Icc (μ := volume)).const_mul (3+3/Real.log 2)
  calc
    _ ≤ ∫ s in Icc (0 : ℝ) n, (3+3/Real.log 2)*Real.log (2+s)/(2+s) := by
      apply integral_mono_ae (integrable_periodicVarianceRatio hn) hci
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      by_cases hzero : s = 0
      · subst s; simp [periodicVarianceRatio]; positivity
      · exact periodicVarianceRatio_le_logderiv (lt_of_le_of_ne hs.1 (Ne.symm hzero))
    _ = (3+3/Real.log 2)*((Real.log (2+n)^2-Real.log 2^2)/2) := by
      simp_rw [mul_div_assoc]
      rw [integral_const_mul, integral_logderiv n hn]
    _ ≤ _ := by nlinarith [sq_nonneg (Real.log 2)]


private theorem lintegral_inv_sum_sq_le {s n : ℝ} (hs : 0 < s) (hn : 0 ≤ n) :
    (∫⁻ t in Icc (0 : ℝ) n, ENNReal.ofReal (1/(s+t)^2)) ≤ ENNReal.ofReal (1/s) := by
  have hc : ContinuousOn (fun t : ℝ => 1/(s+t)^2) (Icc 0 n) := by
    apply continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro t ht
    change (s+t)^2 ≠ 0
    exact pow_ne_zero 2 (by linarith [ht.1])
  have hi := hc.integrableOn_Icc (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t => by positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hn]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) :
      HasDerivAt (fun u : ℝ => -(s+u)⁻¹) (1/(s+t)^2) t := by
    have hne : s+t ≠ 0 := by linarith [ht.1]
    convert (((hasDerivAt_id t).const_add s).inv hne).neg using 1
    · funext u; simp only [id_eq, Pi.neg_apply, Pi.inv_apply]
    · simp only [id_eq, one_div]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [uIcc_of_le hn] using ht)) (hc.intervalIntegrable_of_Icc hn)]
  simp only [add_zero]
  have hp : 0 ≤ (s+n)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [one_div]
  linarith

private def periodicCellMeasure (n : ℝ) : Measure ℝ := volume.restrict (Icc 0 n)

private def periodicCornerIntegrand (p : ℝ × ℝ) : ℝ :=
  periodicVarianceProfile p.1/(p.1+p.2)^2

private theorem measurable_periodicCornerIntegrand : Measurable periodicCornerIntegrand := by
  unfold periodicCornerIntegrand periodicVarianceProfile
  fun_prop

private theorem lintegral_periodicCorner_le {n : ℝ} (hn : 0 ≤ n) :
    (∫⁻ p, ENNReal.ofReal (periodicCornerIntegrand p)
      ∂(periodicCellMeasure n).prod (periodicCellMeasure n)) ≤
        ENNReal.ofReal (((3+3/Real.log 2)/2)*Real.log (2+n)^2) := by
  let _ : SFinite (periodicCellMeasure n) := by unfold periodicCellMeasure; infer_instance
  rw [lintegral_prod _ measurable_periodicCornerIntegrand.ennreal_ofReal.aemeasurable]
  have hrow : (∫⁻ s, ∫⁻ t, ENNReal.ofReal (periodicCornerIntegrand (s,t))
      ∂periodicCellMeasure n ∂periodicCellMeasure n) ≤
      ∫⁻ s, ENNReal.ofReal (periodicVarianceRatio s) ∂periodicCellMeasure n := by
    apply lintegral_mono_ae
    have hpos : ∀ᵐ s ∂periodicCellMeasure n, 0 < s ∧ s ≤ n := by
      change ∀ᵐ s ∂volume.restrict (Icc 0 n), 0 < s ∧ s ≤ n
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hpos] with s hs
    have hprofile := periodicVarianceProfile_nonneg hs.1.le
    simp only [periodicCornerIntegrand, div_eq_mul_inv]
    have he (t : ℝ) : ENNReal.ofReal (periodicVarianceProfile s*((s+t)^2)⁻¹) =
        ENNReal.ofReal (periodicVarianceProfile s)*ENNReal.ofReal (1/(s+t)^2) := by
      rw [ENNReal.ofReal_mul hprofile, one_div]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right (lintegral_inv_sum_sq_le hs.1 hn) (ENNReal.ofReal (periodicVarianceProfile s))).trans
    rw [← ENNReal.ofReal_mul hprofile]
    exact le_of_eq (by congr 1; simp [periodicVarianceRatio, div_eq_mul_inv])
  apply hrow.trans
  change (∫⁻ s in Icc (0 : ℝ) n, ENNReal.ofReal (periodicVarianceRatio s)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_periodicVarianceRatio hn)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact periodicVarianceRatio_nonneg hs.1)]
  exact ENNReal.ofReal_le_ofReal (integral_periodicVarianceRatio_le hn)


private def periodicCellReflection (n : ℝ) : ℝ ≃ᵐ ℝ where
  toFun := fun x => n-x
  invFun := fun x => n-x
  left_inv := by intro x; dsimp; ring
  right_inv := by intro x; dsimp; ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private theorem map_periodicCellReflection (n : ℝ) :
    (periodicCellMeasure n).map (periodicCellReflection n) = periodicCellMeasure n := by
  have hp : (fun x : ℝ => n-x) ⁻¹' Icc 0 n = Icc 0 n := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hm := (volume : Measure ℝ).measurePreserving_sub_left n
  have hh := Measure.restrict_map (μ := (volume : Measure ℝ)) hm.measurable (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) n))
  rw [hm.map_eq,hp] at hh
  exact hh.symm

private theorem periodicCell_lintegral_reflect_left (n : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p, f (n-p.1,p.2) ∂(periodicCellMeasure n).prod (periodicCellMeasure n)) =
      ∫⁻ p, f p ∂(periodicCellMeasure n).prod (periodicCellMeasure n) := by
  let e := (periodicCellReflection n).prodCongr (MeasurableEquiv.refl ℝ)
  let _ : SFinite (periodicCellMeasure n) := by unfold periodicCellMeasure; infer_instance
  have he : ((periodicCellMeasure n).prod (periodicCellMeasure n)).map e =
      (periodicCellMeasure n).prod (periodicCellMeasure n) := by
    change ((periodicCellMeasure n).prod (periodicCellMeasure n)).map
      (Prod.map (periodicCellReflection n) id) = _
    rw [← Measure.map_prod_map _ _ (periodicCellReflection n).measurable measurable_id,
      map_periodicCellReflection, Measure.map_id]
  have hh := lintegral_map_equiv f e (μ := (periodicCellMeasure n).prod (periodicCellMeasure n))
  rw [he] at hh
  exact hh.symm

private theorem periodicCell_lintegral_reflect_right (n : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p, f (p.1,n-p.2) ∂(periodicCellMeasure n).prod (periodicCellMeasure n)) =
      ∫⁻ p, f p ∂(periodicCellMeasure n).prod (periodicCellMeasure n) := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr (periodicCellReflection n)
  let _ : SFinite (periodicCellMeasure n) := by unfold periodicCellMeasure; infer_instance
  have he : ((periodicCellMeasure n).prod (periodicCellMeasure n)).map e =
      (periodicCellMeasure n).prod (periodicCellMeasure n) := by
    change ((periodicCellMeasure n).prod (periodicCellMeasure n)).map
      (Prod.map id (periodicCellReflection n)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (periodicCellReflection n).measurable,
      map_periodicCellReflection, Measure.map_id]
  have hh := lintegral_map_equiv f e (μ := (periodicCellMeasure n).prod (periodicCellMeasure n))
  rw [he] at hh
  exact hh.symm

private theorem periodicCell_lintegral_swap (n : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p, f (p.2,p.1) ∂(periodicCellMeasure n).prod (periodicCellMeasure n)) =
      ∫⁻ p, f p ∂(periodicCellMeasure n).prod (periodicCellMeasure n) := by
  let _ : SFinite (periodicCellMeasure n) := by unfold periodicCellMeasure; infer_instance
  have hh := lintegral_map_equiv f (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
    (μ := (periodicCellMeasure n).prod (periodicCellMeasure n))
  change (∫⁻ p, f p ∂((periodicCellMeasure n).prod (periodicCellMeasure n)).map Prod.swap) =
    (∫⁻ p, f (p.2,p.1) ∂(periodicCellMeasure n).prod (periodicCellMeasure n)) at hh
  rw [Measure.prod_swap] at hh
  exact hh.symm

private theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (a+b)/2 := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have hn := Real.sqrt_nonneg (a*b)
  nlinarith [sq_nonneg (a-b)]

private theorem periodicSpatialEnvelope_le_four_corners {n u v : ℝ} (hn : 0 < n)
    (hu : u ∈ Ioo 0 n) (hv : v ∈ Ioo 0 n) :
    periodicKernelEnvelope n (u-v) *
      Real.sqrt (periodicVarianceProfile (periodicCellMargin n u)*periodicVarianceProfile (periodicCellMargin n v)) ≤
      Real.log (2+n)/n^2 + (1/2 : ℝ)*
        (periodicCornerIntegrand (n-u,v) + periodicCornerIntegrand (v,n-u) +
          periodicCornerIntegrand (u,n-v) + periodicCornerIntegrand (n-v,u)) := by
  have hu0 := hu.1
  have hun := hu.2
  have hv0 := hv.1
  have hvn := hv.2
  let a := periodicVarianceProfile (periodicCellMargin n u)
  let b := periodicVarianceProfile (periodicCellMargin n v)
  have ha : 0 ≤ a := periodicVarianceProfile_nonneg (periodicCellMargin_nonneg ⟨hu.1.le,hu.2.le⟩)
  have hb : 0 ≤ b := periodicVarianceProfile_nonneg (periodicCellMargin_nonneg ⟨hv.1.le,hv.2.le⟩)
  have hlog : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  have hau : a ≤ periodicVarianceProfile u := periodicVarianceProfile_mono
    (le_min hu.1.le (by linarith)) hu.1.le (min_le_left _ _)
  have han : a ≤ periodicVarianceProfile (n-u) := periodicVarianceProfile_mono
    (le_min hu.1.le (by linarith)) (show 0 ≤ n-u by linarith) (min_le_right _ _)
  have hbv : b ≤ periodicVarianceProfile v := periodicVarianceProfile_mono
    (le_min hv.1.le (by linarith)) hv.1.le (min_le_left _ _)
  have hbn : b ≤ periodicVarianceProfile (n-v) := periodicVarianceProfile_mono
    (le_min hv.1.le (by linarith)) (show 0 ≤ n-v by linarith) (min_le_right _ _)
  have haL : a ≤ Real.log (2+n) := (min_le_right _ _).trans
    (Real.log_le_log (by linarith [periodicCellMargin_nonneg (n := n) (u := u) ⟨hu.1.le,hu.2.le⟩])
      (by dsimp [periodicCellMargin]; linarith [min_le_left u (n-u)]))
  have hbL : b ≤ Real.log (2+n) := (min_le_right _ _).trans
    (Real.log_le_log (by linarith [periodicCellMargin_nonneg (n := n) (u := v) ⟨hv.1.le,hv.2.le⟩])
      (by dsimp [periodicCellMargin]; linarith [min_le_left v (n-v)]))
  have hsL : Real.sqrt (a*b) ≤ Real.log (2+n) :=
    (Real.sqrt_le_sqrt (mul_le_mul haL hbL hb hlog)).trans_eq (Real.sqrt_mul_self hlog)
  have hnn (x y : ℝ) (hx : 0 ≤ x) : 0 ≤ periodicCornerIntegrand (x,y) :=
    div_nonneg (periodicVarianceProfile_nonneg hx) (sq_nonneg _)
  have hconst : (1/n^2)*Real.sqrt (a*b) ≤ Real.log (2+n)/n^2 := by
    simpa only [div_eq_mul_inv,mul_comm,one_mul,mul_one] using mul_le_mul_of_nonneg_left hsL (by positivity : 0 ≤ 1/n^2)
  have hsing : (1/(n-|u-v|)^2)*Real.sqrt (a*b) ≤ (1/2 : ℝ)*
      (periodicCornerIntegrand (n-u,v)+periodicCornerIntegrand (v,n-u)+
        periodicCornerIntegrand (u,n-v)+periodicCornerIntegrand (n-v,u)) := by
    have hs := sqrt_mul_le_half_add ha hb
    by_cases huv : v ≤ u
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      have hsum : a+b ≤ periodicVarianceProfile (n-u)+periodicVarianceProfile v := add_le_add han hbv
      have hh := div_le_div_of_nonneg_right (hs.trans (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)))
        (sq_nonneg (n-u+v))
      dsimp only [periodicCornerIntegrand]
      have hp1 := hnn u (n-v) hu.1.le
      have hp2 := hnn (n-v) u (by linarith)
      dsimp only [periodicCornerIntegrand] at hp1 hp2
      have he : n-(u-v) = n-u+v := by ring
      rw [he]
      rw [show v+(n-u) = n-u+v by ring]
      ring_nf at hh hp1 hp2 ⊢
      linarith only [hh,hp1,hp2]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge huv))]
      have hsum : a+b ≤ periodicVarianceProfile u+periodicVarianceProfile (n-v) := add_le_add hau hbn
      have hh := div_le_div_of_nonneg_right (hs.trans (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)))
        (sq_nonneg (u+(n-v)))
      dsimp only [periodicCornerIntegrand]
      have hp1 := hnn (n-u) v (by linarith)
      have hp2 := hnn v (n-u) hv.1.le
      dsimp only [periodicCornerIntegrand] at hp1 hp2
      have he : n- -(u-v) = u+(n-v) := by ring
      rw [he]
      rw [show n-v+u = u+(n-v) by ring]
      ring_nf at hh hp1 hp2 ⊢
      linarith only [hh,hp1,hp2]
  simpa only [periodicKernelEnvelope,add_mul,a,b] using add_le_add hconst hsing


/-- A numerical constant for the positive spatial envelope. -/
def circularPeriodicEnvelopeConstant : ℝ := 6+7/Real.log 2

theorem circularPeriodicEnvelopeConstant_pos : 0 < circularPeriodicEnvelopeConstant := by
  unfold circularPeriodicEnvelopeConstant
  positivity

/-- The exact positive envelope in the stochastic Fubini estimate has the
logarithm-squared size stated in the pinned proof of (34). -/
theorem circularPeriodicErrorEnvelope_le (N : ℕ) (hN : 0 < N) :
    circularPeriodicErrorEnvelope N ≤ ENNReal.ofReal
      (circularPeriodicEnvelopeConstant*Real.log (2+(N : ℝ))^2) := by
  let n := (N : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hN
  let ν := (periodicCellMeasure n).prod (periodicCellMeasure n)
  let _ : SFinite (periodicCellMeasure n) := by unfold periodicCellMeasure; infer_instance
  let H := fun p : ℝ × ℝ => ENNReal.ofReal (periodicCornerIntegrand p)
  let f1 := fun p : ℝ × ℝ => H (n-p.1,p.2)
  let f2 := fun p : ℝ × ℝ => H (p.2,n-p.1)
  let f3 := fun p : ℝ × ℝ => H (p.1,n-p.2)
  let f4 := fun p : ℝ × ℝ => H (n-p.2,p.1)
  have hm : Measurable H := measurable_periodicCornerIntegrand.ennreal_ofReal
  have hm1 : Measurable f1 := hm.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable f2 := hm.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))
  have hm3 : Measurable f3 := hm.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hm4 : Measurable f4 := hm.comp ((measurable_const.sub measurable_snd).prodMk measurable_fst)
  have hI1 : (∫⁻ p, f1 p ∂ν) = ∫⁻ p, H p ∂ν := periodicCell_lintegral_reflect_left n H
  have hI2 : (∫⁻ p, f2 p ∂ν) = ∫⁻ p, H p ∂ν := by
    calc
      _ = ∫⁻ p, H (p.2,p.1) ∂ν := periodicCell_lintegral_reflect_left n (fun p => H (p.2,p.1))
      _ = _ := periodicCell_lintegral_swap n H
  have hI3 : (∫⁻ p, f3 p ∂ν) = ∫⁻ p, H p ∂ν := periodicCell_lintegral_reflect_right n H
  have hI4 : (∫⁻ p, f4 p ∂ν) = ∫⁻ p, H p ∂ν := by
    calc
      _ = ∫⁻ p, H (p.2,p.1) ∂ν := periodicCell_lintegral_reflect_right n (fun p => H (p.2,p.1))
      _ = _ := periodicCell_lintegral_swap n H
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ Real.log (2+n)/n^2 := by positivity
  have hvol : ν univ = ENNReal.ofReal (n^2) := by
    change ((periodicCellMeasure n).prod (periodicCellMeasure n)) univ = _
    rw [← univ_prod_univ,Measure.prod_prod]
    simp [periodicCellMeasure,Real.volume_Icc,pow_two,ENNReal.ofReal_mul hn.le]
  have hconst : (∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (Real.log (2+n)/n^2) ∂ν) =
      ENNReal.ofReal (Real.log (2+n)) := by
    rw [lintegral_const,hvol,← ENNReal.ofReal_mul hc]
    congr 1
    field_simp
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ Ioo 0 n ∧ p.2 ∈ Ioo 0 n := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_Ioo.preimage measurable_snd))).mpr
    have hmemb : ∀ᵐ u ∂periodicCellMeasure n, u ∈ Ioo 0 n := by
      unfold periodicCellMeasure
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmemb] with u hu
    filter_upwards [hmemb] with v hv
    exact ⟨hu,hv⟩
  have hmajor : circularPeriodicErrorEnvelope N ≤
      ∫⁻ p, ENNReal.ofReal (Real.log (2+n)/n^2) + f1 p+f2 p+f3 p+f4 p ∂ν := by
    unfold circularPeriodicErrorEnvelope
    rw [box_of_pos hn]
    change (∫⁻ p, ENNReal.ofReal (circularPeriodicSpatialEnvelope N p) ∂ν) ≤ _
    apply lintegral_mono_ae
    filter_upwards [hmem] with p hp
    have hnn (x y : ℝ) (hx : 0 ≤ x) : 0 ≤ periodicCornerIntegrand (x,y) :=
      div_nonneg (periodicVarianceProfile_nonneg hx) (sq_nonneg _)
    have h1 := hnn (n-p.1) p.2 (by linarith [hp.1.2])
    have h2 := hnn p.2 (n-p.1) hp.2.1.le
    have h3 := hnn p.1 (n-p.2) hp.1.1.le
    have h4 := hnn (n-p.2) p.1 (by linarith [hp.2.2])
    have hh := periodicSpatialEnvelope_le_four_corners hn hp.1 hp.2
    have hh' : circularPeriodicSpatialEnvelope N p ≤ Real.log (2+n)/n^2 +
        periodicCornerIntegrand (n-p.1,p.2)+periodicCornerIntegrand (p.2,n-p.1)+
        periodicCornerIntegrand (p.1,n-p.2)+periodicCornerIntegrand (n-p.2,p.1) := by
      change periodicKernelEnvelope n (p.1-p.2)*
        Real.sqrt (periodicVarianceProfile (periodicCellMargin n p.1)*periodicVarianceProfile (periodicCellMargin n p.2)) ≤ _
      linarith
    apply (ENNReal.ofReal_le_ofReal hh').trans
    exact le_of_eq (by
      dsimp only [f1,f2,f3,f4,H]
      rw [ENNReal.ofReal_add (by positivity) h4, ENNReal.ofReal_add (by positivity) h3,
        ENNReal.ofReal_add (by positivity) h2, ENNReal.ofReal_add hc h1])
  have hB := lintegral_periodicCorner_le hn.le
  have hcoef : 0 ≤ (3+3/Real.log 2)/2 := by positivity
  calc
    _ ≤ _ := hmajor
    _ = ENNReal.ofReal (Real.log (2+n)) + (∫⁻ p, H p ∂ν) + (∫⁻ p, H p ∂ν) +
        (∫⁻ p, H p ∂ν) + (∫⁻ p, H p ∂ν) := by
      have hm01 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.log (2+n)/n^2)+f1 p) :=
        measurable_const.add hm1
      have hm012 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.log (2+n)/n^2)+f1 p+f2 p) := hm01.add hm2
      have hm0123 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.log (2+n)/n^2)+f1 p+f2 p+f3 p) := hm012.add hm3
      rw [lintegral_add_left hm0123, lintegral_add_left hm012,
        lintegral_add_left hm01, lintegral_add_left measurable_const,
        hconst,hI1,hI2,hI3,hI4]
    _ ≤ ENNReal.ofReal (Real.log (2+n)) + ENNReal.ofReal (((3+3/Real.log 2)/2)*Real.log (2+n)^2) +
        ENNReal.ofReal (((3+3/Real.log 2)/2)*Real.log (2+n)^2) +
        ENNReal.ofReal (((3+3/Real.log 2)/2)*Real.log (2+n)^2) +
        ENNReal.ofReal (((3+3/Real.log 2)/2)*Real.log (2+n)^2) := by
      gcongr
    _ = ENNReal.ofReal (Real.log (2+n)+2*(3+3/Real.log 2)*Real.log (2+n)^2) := by
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hL : Real.log 2 ≤ Real.log (2+n) := Real.log_le_log (by norm_num) (by linarith)
      have hsmall : Real.log (2+n) ≤ Real.log (2+n)^2/Real.log 2 := by
        apply (le_div_iff₀ hlog2).mpr
        nlinarith
      change Real.log (2+n)+2*(3+3/Real.log 2)*Real.log (2+n)^2 ≤
        circularPeriodicEnvelopeConstant*Real.log (2+n)^2
      calc
        _ ≤ Real.log (2+n)^2/Real.log 2 + 2*(3+3/Real.log 2)*Real.log (2+n)^2 :=
          add_le_add_left hsmall _
        _ = _ := by unfold circularPeriodicEnvelopeConstant; field_simp; ring


@[simp] theorem circularPeriodicErrorFirstMoment_zero (β : ℝ) : circularPeriodicErrorFirstMoment β 0 = 0 := by
  unfold circularPeriodicErrorFirstMoment
  rw [periodicGibbsConfigurationLaw_zero]
  simp only [Nat.cast_zero]
  have hm : Measurable (fun γ : Configuration => ENNReal.ofReal |periodicConfigurationError 0 γ|) := by
    simpa only [Real.norm_eq_abs] using (measurable_periodicConfigurationError 0).norm.ennreal_ofReal
  change (∫⁻ γ, ENNReal.ofReal |periodicConfigurationError 0 γ| ∂Measure.dirac (Configuration.ofTuple (n := 0) Fin.elim0)) = 0
  rw [lintegral_dirac' _ hm]
  change ENNReal.ofReal |periodicConfigurationError 0 Configuration.empty| = 0
  simp

/-- Equation (34), with the circular variance input kept explicit and the
zero sector included. -/
theorem circularPeriodicErrorFirstMoment_le_log_sq {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ u ∈ Icc (0 : ℝ) (N : ℝ),
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc 0 u) : ℝ)-u)^2)
        ∂periodicGibbsConfigurationLaw β N) ≤
          ENNReal.ofReal (C*periodicVarianceProfile (periodicCellMargin (N : ℝ) u)))
    (N : ℕ) :
    circularPeriodicErrorFirstMoment β N ≤ ENNReal.ofReal
      (C*periodicErrorKernelBound*circularPeriodicEnvelopeConstant*Real.log (2+(N : ℝ))^2) := by
  by_cases hN : N = 0
  · subst N
    rw [circularPeriodicErrorFirstMoment_zero]
    exact zero_le
  · have hn := Nat.pos_of_ne_zero hN
    calc
      _ ≤ ENNReal.ofReal (C*periodicErrorKernelBound)*circularPeriodicErrorEnvelope N :=
        circularPeriodicErrorFirstMoment_le_envelope hβ hC hV N hn
      _ ≤ ENNReal.ofReal (C*periodicErrorKernelBound)*ENNReal.ofReal
          (circularPeriodicEnvelopeConstant*Real.log (2+(N : ℝ))^2) :=
        mul_le_mul_right (circularPeriodicErrorEnvelope_le N hn) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC periodicErrorKernelBound_pos.le)]
        congr 1
        ring

/-- Ordinary expectation and integrability version of pinned Lemma 5.3 (34).
The only imported probabilistic estimate is (37). -/
theorem circularPeriodicError_moment_log_sq {β : ℝ} (hβ : 0 < β)
    (hV : LogarithmicCircularCumulativeBound β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      Integrable (periodicConfigurationError (N : ℝ)) (periodicGibbsConfigurationLaw β N) ∧
      (∫ γ, |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N) ≤
        K*Real.log (2+(N : ℝ))^2 := by
  obtain ⟨C,hC,hV⟩ := hV
  let K := C*periodicErrorKernelBound*circularPeriodicEnvelopeConstant
  have hK : 0 ≤ K := by dsimp [K]; exact mul_nonneg (mul_nonneg hC periodicErrorKernelBound_pos.le) circularPeriodicEnvelopeConstant_pos.le
  refine ⟨K,hK,fun N => ⟨integrable_periodicConfigurationError_gibbs_all hβ N,?_⟩⟩
  have hbound := circularPeriodicErrorFirstMoment_le_log_sq hβ hC hV N
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg hK (sq_nonneg _))] at hreal
  have he : (∫ γ, |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N) =
      (circularPeriodicErrorFirstMoment β N).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun γ => abs_nonneg _))
      (measurable_periodicConfigurationError (N : ℝ)).norm.aestronglyMeasurable
  rw [he]
  exact hreal

/-- The circular-reference periodic error is sublinear in expectation. -/
theorem circularPeriodicErrorFirstMoment_sublinear {β : ℝ} (hβ : 0 < β)
    (hV : LogarithmicCircularCumulativeBound β) :
    Tendsto (fun N : ℕ =>
      (∫ γ, |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N)/(N : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := circularPeriodicError_moment_log_sq hβ hV
  have hreal : Tendsto (fun x : ℝ => Real.log (2+x)^2/x) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 (by norm_num)).comp
      (tendsto_atTop_add_const_left _ 2 (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
    apply ht.congr'
    filter_upwards [] with x
    simp only [Function.comp_apply,one_mul,id_eq]
    congr 1
    ring
  have ht := (hreal.comp tendsto_natCast_atTop_atTop).const_mul K
  simp only [mul_zero] at ht
  apply squeeze_zero _ _ ht
  · intro N
    exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · intro N
    have hh := div_le_div_of_nonneg_right (hbound N).2 (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
    simpa only [mul_div_assoc,Function.comp_def] using hh

end
end SineBetaDLR
end
