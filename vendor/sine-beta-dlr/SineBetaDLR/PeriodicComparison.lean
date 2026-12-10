module

public import SineBetaDLR.PeriodicEnergy
public import SineBetaDLR.PeriodicErrorKernel
public import SineBetaDLR.DilationIntegrals
public import SineBetaDLR.DilationAlgebra
public import SineBetaDLR.CountingIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

                                                                         
                                                                   
def periodicComparisonKernel (n t : ℝ) : ℝ :=
  if t = 0 then 0 else normalizedPeriodicKernel n t

theorem measurable_periodicComparisonKernel (n : ℝ) : Measurable (periodicComparisonKernel n) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  unfold normalizedPeriodicKernel periodicLogSineKernel periodicNormalization
  fun_prop

theorem measurable_periodicErrorPotential (n : ℝ) : Measurable (periodicErrorPotential n) := by
  unfold periodicErrorPotential
  fun_prop

private theorem periodic_comparison_sin_ne_zero {n t : ℝ} (hn : 0 < n)
    (ht0 : t ≠ 0) (ht : |t| < n) : Real.sin ((Real.pi / n) * t) ≠ 0 := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have h := cyclicGap_sin_pos hn (r := -t) ⟨neg_pos.mpr hneg,
      by simpa only [abs_of_neg hneg] using ht⟩
    rw [mul_neg, Real.sin_neg] at h
    linarith
  · exact (cyclicGap_sin_pos hn ⟨hpos, by simpa only [abs_of_pos hpos] using ht⟩).ne'

/-- The exact scalar identity, including the shared zero diagonal convention. -/
theorem logKernel_eq_periodicComparison_add_error {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    logKernel t = periodicComparisonKernel n t + periodicErrorPotential n t := by
  by_cases ht0 : t = 0
  · simp [ht0, logKernel, periodicComparisonKernel]
  have hs : Real.sin (Real.pi * t / n) ≠ 0 := by
    simpa only [div_mul_eq_mul_div] using periodic_comparison_sin_ne_zero hn ht0 ht
  have hid := logKernel_sub_periodicErrorPotential hn ht
  have hper := normalizedPeriodicKernel_eq_log_scaled_sine n hn t hs
  have harg : (Real.pi / n) * t = Real.pi * t / n := by ring
  rw [harg] at hid
  rw [periodicComparisonKernel, ite_eq_right ht0, hper]
  linarith

theorem periodicComparisonKernel_eq_normalized_ae (n x : ℝ) :
    (fun y => periodicComparisonKernel n (x - y)) =ᵐ[volume]
      (fun y => normalizedPeriodicKernel n (x - y)) := by
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with y hy
  exact ite_eq_right (sub_ne_zero.mpr (Ne.symm hy))

theorem integrableOn_logKernel_sub_box (n : ℝ) (hn : 0 < n) (x : ℝ) :
    IntegrableOn (fun y => logKernel (x - y)) (box n) volume := by
  change Integrable _ (volume.restrict (box n))
  rw [box_of_pos hn, Measure.restrict_congr_set
    (Ioc_ae_eq_Icc.symm : Icc (0 : ℝ) n =ᵐ[volume] Ioc 0 n)]
  have h := (intervalIntegral.intervalIntegrable_log' :
    IntervalIntegrable Real.log volume (x - n) x).comp_sub_left x
  have h' : IntervalIntegrable (fun y => logKernel (x - y)) volume 0 n := by
    have hneg := h.neg.symm
    change IntervalIntegrable (fun y => -Real.log (x - y)) volume (x - x) (x - (x - n)) at hneg
    simpa only [sub_self, sub_sub_cancel, logKernel, Real.log_abs] using hneg
  exact h'.1

theorem integrableOn_periodicComparisonKernel_sub_box (n : ℝ) (hn : 0 < n) (x : ℝ) :
    IntegrableOn (fun y => periodicComparisonKernel n (x - y)) (box n) volume := by
  have h := (periodicLogSineKernel_intervalIntegrable n hn (x - n) x).comp_sub_left x
  have h' : IntervalIntegrable (fun y => normalizedPeriodicKernel n (x - y)) volume 0 n := by
    change IntervalIntegrable (fun y => periodicLogSineKernel n (x - y) - periodicNormalization n) volume 0 n
    have hbase : IntervalIntegrable (fun y => periodicLogSineKernel n (x - y)) volume 0 n := by
      simpa only [sub_self, sub_sub_cancel] using h.symm
    exact hbase.sub intervalIntegrable_const
  have hi : IntegrableOn (fun y => normalizedPeriodicKernel n (x - y)) (box n) volume := by
    change Integrable _ (volume.restrict (box n))
    rw [box_of_pos hn, Measure.restrict_congr_set
      (Ioc_ae_eq_Icc.symm : Icc (0 : ℝ) n =ᵐ[volume] Ioc 0 n)]
    exact h'.1
  exact hi.congr (ae_restrict_of_ae (periodicComparisonKernel_eq_normalized_ae n x).symm)

def periodicComparisonPointPotential (n x : ℝ) : ℝ :=
  ∫ y in box n, periodicComparisonKernel n (x - y)

def periodicErrorPointPotential (n x : ℝ) : ℝ :=
  ∫ y in box n, periodicErrorPotential n (x - y)

theorem periodicComparisonPointPotential_eq (n : ℝ) (hn : 0 < n) (x : ℝ) :
    periodicComparisonPointPotential n x = -n * periodicNormalization n := by
  unfold periodicComparisonPointPotential
  rw [integral_congr_ae (ae_restrict_of_ae (periodicComparisonKernel_eq_normalized_ae n x)), box_of_pos hn,
    setIntegral_congr_set (Ico_ae_eq_Icc.symm : Icc (0 : ℝ) n =ᵐ[volume] Ico 0 n)]
  exact normalizedPeriodicKernel_point_background n hn x

private theorem abs_sub_lt_period {n x y : ℝ} (hx : x ∈ Ioo 0 n) (hy : y ∈ Icc 0 n) : |x - y| < n := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem integrableOn_periodicErrorPotential_sub_box (n : ℝ) (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Ioo 0 n) :
    IntegrableOn (fun y => periodicErrorPotential n (x - y)) (box n) volume := by
  apply ((integrableOn_logKernel_sub_box n hn x).sub
    (integrableOn_periodicComparisonKernel_sub_box n hn x)).congr
  filter_upwards [ae_restrict_mem (measurableSet_box n)] with y hy
  have hy' : y ∈ Icc 0 n := by simpa only [box_of_pos hn] using hy
  have heq := logKernel_eq_periodicComparison_add_error hn (abs_sub_lt_period hx hy')
  change logKernel (x - y) - periodicComparisonKernel n (x - y) = periodicErrorPotential n (x - y)
  linarith

theorem intervalPotential_eq_periodic_add_error (n : ℝ) (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Ioo 0 n) :
    intervalPotential n x = periodicComparisonPointPotential n x + periodicErrorPointPotential n x := by
  unfold intervalPotential periodicComparisonPointPotential periodicErrorPointPotential
  rw [← integral_add (integrableOn_periodicComparisonKernel_sub_box n hn x)
    (integrableOn_periodicErrorPotential_sub_box n hn hx)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_box n)] with y hy
  exact logKernel_eq_periodicComparison_add_error hn
    (abs_sub_lt_period hx (by simpa only [box_of_pos hn] using hy))

private theorem ae_box_interior (n : ℝ) (hn : 0 < n) :
    ∀ᵐ x ∂volume.restrict (box n), x ∈ Ioo 0 n := by
  rw [box_of_pos hn, Measure.restrict_congr_set
    (Ioo_ae_eq_Icc.symm : Icc (0 : ℝ) n =ᵐ[volume] Ioo 0 n)]
  exact ae_restrict_mem measurableSet_Ioo

theorem periodicErrorPointPotential_eq_ae (n : ℝ) (hn : 0 < n) :
    periodicErrorPointPotential n =ᵐ[volume.restrict (box n)]
      (fun x => intervalPotential n x + n * periodicNormalization n) := by
  filter_upwards [ae_box_interior n hn] with x hx
  have h := intervalPotential_eq_periodic_add_error n hn hx
  rw [periodicComparisonPointPotential_eq n hn] at h
  linarith

private theorem integrableOn_intervalPotential_box (n : ℝ) (hn : 0 < n) :
    IntegrableOn (intervalPotential n) (box n) volume := by
  have hc : Continuous (intervalPotential n) := by
    rw [show intervalPotential n = (fun x =>
      n - x * Real.log x - (n - x) * Real.log (n - x)) from funext (intervalPotential_eq hn)]
    exact (continuous_const.sub Real.continuous_mul_log).sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  rw [box_of_pos hn]
  exact hc.continuousOn.integrableOn_Icc

theorem integrableOn_periodicErrorPointPotential_box (n : ℝ) (hn : 0 < n) :
    IntegrableOn (periodicErrorPointPotential n) (box n) volume :=
  ((integrableOn_intervalPotential_box n hn).add
    (integrableOn_const (by rw [box_of_pos hn, Real.volume_Icc]; finiteness))).congr
      (periodicErrorPointPotential_eq_ae n hn).symm

theorem backgroundEnergy_eq_periodic_add_error (n : ℝ) (hn : 0 < n) :
    backgroundEnergy n =
      (∫ x in box n, periodicComparisonPointPotential n x) +
        ∫ x in box n, periodicErrorPointPotential n x := by
  have hp : IntegrableOn (periodicComparisonPointPotential n) (box n) volume := by
    have heq : periodicComparisonPointPotential n = fun _ => -n * periodicNormalization n :=
      funext (periodicComparisonPointPotential_eq n hn)
    rw [heq]
    exact integrableOn_const (by rw [box_of_pos hn, Real.volume_Icc]; finiteness)
  unfold backgroundEnergy
  rw [← integral_add hp (integrableOn_periodicErrorPointPotential_box n hn)]
  apply integral_congr_ae
  filter_upwards [ae_box_interior n hn] with x hx
  exact intervalPotential_eq_periodic_add_error n hn hx

/-- The genuine point/background expansion of a bounded restriction for a
specified real kernel; all atomic integrals are finite counting sums. -/
def restrictedKernelEnergy (n : ℝ) (k : ℝ → ℝ) (γ : Configuration) : ℝ :=
  (∫ x, ∫ y, k (x - y) ∂γ.measure.restrict (box n) ∂γ.measure.restrict (box n)) -
    2 * (∫ x, (∫ y in box n, k (x - y)) ∂γ.measure.restrict (box n)) +
    ∫ x in box n, ∫ y in box n, k (x - y)

theorem measurable_restrictedKernelEnergy (n : ℝ) {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (restrictedKernelEnergy n k) := by
  have hpair : Measurable (fun p : ℝ × ℝ => k (p.1 - p.2)) := hk.comp (measurable_fst.sub measurable_snd)
  have hatom := (measurable_restricted_interaction (box n) (box n) (measurableSet_box n)
    (measurableSet_box n) (isBounded_box n) (isBounded_box n) hpair).comp
      (measurable_id.prodMk measurable_id)
  have hpot : Measurable (fun x : ℝ => ∫ y in box n, k (x - y)) :=
    hpair.stronglyMeasurable.integral_prod_right'.measurable
  have hmixed := measurable_integral_restrict (measurableSet_box n) hpot
  exact (hatom.sub (hmixed.const_mul 2)).add_const _

                                                                             
                                                                     
def periodicConfigurationEnergy (n : ℝ) (γ : Configuration) : EReal :=
  if γ ∈ Configuration.Inside (box n) ∧ γ.Simple then
    (restrictedKernelEnergy n (periodicComparisonKernel n) γ : EReal) else ⊤

/-- Equation (33)'s actual signed point/background error expansion. -/
def periodicConfigurationError (n : ℝ) (γ : Configuration) : ℝ :=
  restrictedKernelEnergy n (periodicErrorPotential n) γ

theorem measurable_periodicConfigurationEnergy (n : ℝ) : Measurable (periodicConfigurationEnergy n) := by
  exact Measurable.ite ((Configuration.measurableSet_inside (measurableSet_box n)).inter
    Configuration.measurableSet_simple)
    (measurable_restrictedKernelEnergy n (measurable_periodicComparisonKernel n)).coe_real_ereal
    measurable_const

theorem measurable_periodicConfigurationError (n : ℝ) : Measurable (periodicConfigurationError n) :=
  measurable_restrictedKernelEnergy n (measurable_periodicErrorPotential n)

theorem Configuration.ae_mem_box_interior {γ : Configuration} {n : ℝ} (hn : 0 < n)
    (hi : γ ∈ Configuration.Inside (box n)) (h0 : γ.measure {0} = 0) (hnn : γ.measure {n} = 0) :
    ∀ᵐ x ∂γ.measure, x ∈ Ioo 0 n := by
  have hx0 : ∀ᵐ x ∂γ.measure, x ≠ (0 : ℝ) := by
    change γ.measure {x | ¬x ≠ 0} = 0
    simpa using h0
  have hxn : ∀ᵐ x ∂γ.measure, x ≠ n := by
    change γ.measure {x | ¬x ≠ n} = 0
    simpa using hnn
  have hib : ∀ᵐ x ∂γ.measure, x ∈ box n := hi
  filter_upwards [hib, hx0, hxn] with x hx hx0 hxn
  have hx' : x ∈ Icc 0 n := by simpa only [box_of_pos hn] using hx
  exact ⟨lt_of_le_of_ne hx'.1 hx0.symm, lt_of_le_of_ne hx'.2 hxn⟩

theorem Configuration.integrable_of_inside_box {γ : Configuration} {n : ℝ}
    (hi : γ ∈ Configuration.Inside (box n)) (f : ℝ → ℝ) : Integrable f γ.measure := by
  rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂γ.measure, x ∈ box n from hi)]
  exact γ.integrable_restrict_bounded (measurableSet_box n) (isBounded_box n) f

                                                                          
                                                                          
                                                                         
                                      
theorem intrinsicEnergy_eq_periodic_add_error (n : ℝ) (hn : 0 < n) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) (hsimple : γ.Simple)
    (h0 : γ.measure {0} = 0) (hnn : γ.measure {n} = 0) :
    intrinsicEnergy n γ = periodicConfigurationEnergy n γ +
      ((periodicConfigurationError n γ : ℝ) : EReal) := by
  have hr : γ.measure.restrict (box n) = γ.measure :=
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂γ.measure, x ∈ box n from hi)
  have hμ := γ.ae_mem_box_interior hn hi h0 hnn
  have hint (f : ℝ → ℝ) : Integrable f γ.measure := γ.integrable_of_inside_box hi f
  have hinner (x : ℝ) (hx : x ∈ Ioo 0 n) :
      (∫ y, logKernel (x - y) ∂γ.measure) =
        (∫ y, periodicComparisonKernel n (x - y) ∂γ.measure) +
          ∫ y, periodicErrorPotential n (x - y) ∂γ.measure := by
    rw [← integral_add (hint _) (hint _)]
    apply integral_congr_ae
    filter_upwards [hμ] with y hy
    exact logKernel_eq_periodicComparison_add_error hn (abs_sub_lt_period hx ⟨hy.1.le, hy.2.le⟩)
  have hatom : (∫ x, ∫ y, logKernel (x - y) ∂γ.measure ∂γ.measure) =
      (∫ x, ∫ y, periodicComparisonKernel n (x - y) ∂γ.measure ∂γ.measure) +
        ∫ x, ∫ y, periodicErrorPotential n (x - y) ∂γ.measure ∂γ.measure := by
    rw [← integral_add (hint _) (hint _)]
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    exact hinner x hx
  have hpoint : (∫ x, intervalPotential n x ∂γ.measure) =
      (∫ x, periodicComparisonPointPotential n x ∂γ.measure) +
        ∫ x, periodicErrorPointPotential n x ∂γ.measure := by
    rw [← integral_add (hint _) (hint _)]
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    exact intervalPotential_eq_periodic_add_error n hn hx
  have hreal : ((∫ x, ∫ y, logKernel (x - y) ∂γ.measure ∂γ.measure) -
      2 * (∫ x, intervalPotential n x ∂γ.measure) + backgroundEnergy n) =
      restrictedKernelEnergy n (periodicComparisonKernel n) γ + periodicConfigurationError n γ := by
    unfold periodicConfigurationError restrictedKernelEnergy
    simp only [hr]
    change ((∫ x, ∫ y, logKernel (x - y) ∂γ.measure ∂γ.measure) -
      2 * (∫ x, intervalPotential n x ∂γ.measure) + backgroundEnergy n) =
      ((∫ x, ∫ y, periodicComparisonKernel n (x - y) ∂γ.measure ∂γ.measure) -
        2 * (∫ x, periodicComparisonPointPotential n x ∂γ.measure) +
        ∫ x in box n, periodicComparisonPointPotential n x) +
      ((∫ x, ∫ y, periodicErrorPotential n (x - y) ∂γ.measure ∂γ.measure) -
        2 * (∫ x, periodicErrorPointPotential n x ∂γ.measure) +
        ∫ x in box n, periodicErrorPointPotential n x)
    rw [hatom, hpoint, backgroundEnergy_eq_periodic_add_error n hn]
    ring
  rw [intrinsicEnergy, periodicConfigurationEnergy, ite_eq_left ⟨hi, hsimple⟩,
    ite_eq_left ⟨hi, hsimple⟩, ← EReal.coe_add]
  exact congrArg (fun x : ℝ => (x : EReal)) hreal

@[simp] theorem periodicConfigurationEnergy_empty_zero :
    periodicConfigurationEnergy 0 Configuration.empty = 0 := by
  rw [periodicConfigurationEnergy,
    ite_eq_left ⟨Configuration.empty_inside _, Configuration.empty_simple⟩]
  simp [restrictedKernelEnergy, box_zero]

@[simp] theorem periodicConfigurationError_empty_zero :
    periodicConfigurationError 0 Configuration.empty = 0 := by
  simp [periodicConfigurationError, restrictedKernelEnergy, box_zero]

theorem intrinsicEnergy_eq_periodic_add_error_empty :
    intrinsicEnergy 0 Configuration.empty = periodicConfigurationEnergy 0 Configuration.empty +
      ((periodicConfigurationError 0 Configuration.empty : ℝ) : EReal) := by
  rw [periodicConfigurationEnergy_empty_zero, periodicConfigurationError_empty_zero]
  simp [intrinsicEnergy, Configuration.empty_inside, Configuration.empty_simple, backgroundEnergy_of_nonpos]

theorem restricted_periodic_energy_eq_atomic (n : ℝ) (hn : 0 < n) (γ : Configuration) :
    restrictedKernelEnergy n (periodicComparisonKernel n) γ =
      (∫ x, ∫ y, periodicComparisonKernel n (x - y)
        ∂γ.measure.restrict (box n) ∂γ.measure.restrict (box n)) +
      2 * n * periodicNormalization n * (γ.measure (box n)).toReal - n ^ 2 * periodicNormalization n := by
  unfold restrictedKernelEnergy
  change _ - 2 * (∫ x, periodicComparisonPointPotential n x ∂γ.measure.restrict (box n)) +
    (∫ x in box n, periodicComparisonPointPotential n x) = _
  simp_rw [periodicComparisonPointPotential_eq n hn]
  rw [integral_const, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, box_of_pos hn,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hn.le]
  ring

theorem integral_ofTuple {N : ℕ} (u : Fin N → ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(Configuration.ofTuple u).measure) = ∑ i, f (u i) := by
  change (∫ x, f x ∂(∑ i, Measure.dirac (u i))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_dirac]
  · exact fun _ _ => integrable_dirac (by simp)

theorem periodicConfigurationEnergy_ofTuple (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ)
    (hinj : Function.Injective u) (hmem : ∀ i, u i ∈ Ioo 0 (N : ℝ)) :
    periodicConfigurationEnergy (N : ℝ) (Configuration.ofTuple u) = periodicCoordinateEnergy N u := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi : Configuration.ofTuple u ∈ Configuration.Inside (box (N : ℝ)) :=
    (ofTuple_mem_fibre u (fun i => by rw [box_of_pos hn]; exact ⟨(hmem i).1.le, (hmem i).2.le⟩)).1
  have hs := ofTuple_simple_of_injective u hinj
  have hr : (Configuration.ofTuple u).measure.restrict (box (N : ℝ)) = (Configuration.ofTuple u).measure :=
    Measure.restrict_eq_self_of_ae_mem hi
  have hm : (Configuration.ofTuple u).measure (box (N : ℝ)) = N :=
    (ofTuple_mem_fibre u (fun i => by rw [box_of_pos hn]; exact ⟨(hmem i).1.le, (hmem i).2.le⟩)).2
  have hq : Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
    have : Fact (0 < (N : ℝ)) := ⟨hn⟩
    intro i j hij
    apply hinj
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := (N : ℝ))
      (by simpa using (show u i ∈ Ico 0 (N : ℝ) from ⟨(hmem i).1.le, (hmem i).2⟩))
      (by simpa using (show u j ∈ Ico 0 (N : ℝ) from ⟨(hmem j).1.le, (hmem j).2⟩))).mp hij
  have hatom : (∫ x, ∫ y, periodicComparisonKernel (N : ℝ) (x - y)
      ∂(Configuration.ofTuple u).measure ∂(Configuration.ofTuple u).measure) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then normalizedPeriodicKernel (N : ℝ) (u i - u j) else 0 := by
    simp_rw [integral_ofTuple]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij, periodicComparisonKernel]
    · simp only [periodicComparisonKernel, ite_eq_right (sub_ne_zero.mpr (hinj.ne hij)), ite_eq_left hij]
  have hreal : restrictedKernelEnergy (N : ℝ) (periodicComparisonKernel (N : ℝ)) (Configuration.ofTuple u) =
      periodicEnergyValue N u := by
    rw [restricted_periodic_energy_eq_atomic _ hn, hr, hm, hatom,
      normalizedPeriodicKernel_atomic_sum, periodicEnergyValue_eq_two_hamiltonian N hN]
    simp only [ENNReal.toReal_natCast]
    ring
  rw [periodicConfigurationEnergy, ite_eq_left ⟨hi, hs⟩,
    periodicCoordinateEnergy, ite_eq_left hq, hreal]

/-- Finite representation bridge for the exact closed-box and endpoint
conventions used in (33). -/
theorem exists_tuple_periodicComparisonBridge (N : ℕ) (hN : 0 < N) (γ : Configuration)
    (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) :
    ∃ u : Fin N → ℝ, Function.Injective u ∧ (∀ i, u i ∈ Ioo 0 (N : ℝ)) ∧
      γ = Configuration.ofTuple u ∧
      periodicConfigurationEnergy (N : ℝ) γ = periodicCoordinateEnergy N u := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨u, hinj, hmem, hμ⟩ := γ.exists_injective_tuple_of_inside
    (measurableSet_box (N : ℝ)) hγ.1 hγ.2 hs
  have hsingle (i : Fin N) : γ.measure {u i} = 1 := by
    rw [hμ]
    simp [Configuration.ofTuple, Measure.finsetSum_apply, Pi.single_apply, hinj.eq_iff]
  have hu (i : Fin N) : u i ∈ Ioo 0 (N : ℝ) := by
    have hc : u i ∈ Icc 0 (N : ℝ) := by simpa only [box_of_pos hn] using hmem i
    have hn0 : u i ≠ 0 := by
      intro h
      have he := hsingle i
      rw [h, h0] at he
      norm_num at he
    have hnn : u i ≠ (N : ℝ) := by
      intro h
      have he := hsingle i
      rw [h, hNN] at he
      norm_num at he
    exact ⟨lt_of_le_of_ne hc.1 hn0.symm, lt_of_le_of_ne hc.2 hnn⟩
  have heq : γ = Configuration.ofTuple u := Configuration.ext_measure hμ
  refine ⟨u, hinj, hu, heq, ?_⟩
  rw [heq]
  exact periodicConfigurationEnergy_ofTuple N hN u hinj hu

theorem intrinsicEnergy_eq_coordinate_periodic_add_error (N : ℕ) (hN : 0 < N) (γ : Configuration)
    (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) :
    ∃ u : Fin N → ℝ, Function.Injective u ∧ (∀ i, u i ∈ Ioo 0 (N : ℝ)) ∧
      γ = Configuration.ofTuple u ∧
      intrinsicEnergy (N : ℝ) γ = periodicCoordinateEnergy N u +
        ((periodicConfigurationError (N : ℝ) γ : ℝ) : EReal) := by
  obtain ⟨u, hu, hmem, heq, henergy⟩ := exists_tuple_periodicComparisonBridge N hN γ hγ hs h0 hNN
  refine ⟨u, hu, hmem, heq, ?_⟩
  rw [intrinsicEnergy_eq_periodic_add_error (N : ℝ) (Nat.cast_pos.mpr hN) γ hγ.1 hs h0 hNN, henergy]

end
end SineBetaDLR

end
