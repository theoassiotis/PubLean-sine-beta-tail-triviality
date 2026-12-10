module

public import SineBetaDLR.CircularTilt

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- A bounded circular Gibbs density transfers every integrable coordinate test. -/
theorem integrable_periodicCoordinateGibbs_of_reference {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) {f : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (independentCoordinates N (uniformOn (Ico 0 (N : ℝ))))) :
    Integrable f (periodicCoordinateGibbs β N) := by
  let μ := independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))
  let B : ℝ := ((max 1 ((2 : ℝ) ^ β)) ^ N) ^ N
  have hB : 0 ≤ B := by positivity
  have hb : ∀ᵐ u ∂μ, ‖(periodicCoordinateWeight β N u).toReal‖ ≤ B := by
    filter_upwards [ae_periodicCoordinateWeight_le hβ N hN] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have h := ENNReal.toReal_mono (by finiteness) hu
    change (periodicCoordinateWeight β N u).toReal ≤ (ENNReal.ofReal B).toReal at h
    rwa [ENNReal.toReal_ofReal hB] at h
  have hw : Integrable f (μ.withDensity (periodicCoordinateWeight β N)) := by
    apply (integrable_withDensity_iff (measurable_periodicCoordinateWeight β N)
      (ae_of_all μ (periodicCoordinateWeight_lt_top β N))).mpr
    exact hf.mul_bdd (measurable_periodicCoordinateWeight β N).ennreal_toReal.aestronglyMeasurable hb
  apply hw.smul_measure
  apply ENNReal.inv_ne_top.mpr
  rw [periodicCoordinatePartition_eq_circular β N hN]
  exact (circularPartition_pos β N).ne'

private theorem integrable_logKernel_uniform_row (p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun y => logKernel (x - y)) (uniformOn (Ico 0 p)) := by
  have hset : IntegrableOn (fun y => logKernel (x - y)) (Ico 0 p) volume :=
    (integrableOn_logKernel_sub_box p hp x).mono_set (by
      rw [box_of_pos hp]; exact Ico_subset_Icc_self)
  apply hset.smul_measure
  rw [Real.volume_Ico, sub_zero]
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne'

private theorem integral_norm_logKernel_uniform_row_le (p : ℝ) (hp : 0 < p)
    {x : ℝ} (hx : x ∈ Ico 0 p) :
    (∫ y, ‖logKernel (x - y)‖ ∂uniformOn (Ico 0 p)) ≤
      (volume (Ico 0 p))⁻¹.toReal * ∫ z in -p..p, ‖logKernel z‖ := by
  rw [uniformOn, integral_smul_measure]
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc : Ico (0 : ℝ) p =ᵐ[volume] Ioc 0 p),
    ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_sub_left (f := fun z : ℝ => ‖logKernel z‖) x]
  have hi : IntervalIntegrable (fun z => ‖logKernel z‖) volume (-p) p := by
    simpa only [logKernel, Real.log_abs, Pi.neg_apply] using
      (intervalIntegral.intervalIntegrable_log' : IntervalIntegrable Real.log volume (-p) p).neg.norm
  exact intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith)
    (by linarith [hx.2]) (ae_of_all _ (fun _ => norm_nonneg _)) hi

/-- Actual logarithmic integrability on the product of the uniform cell law. -/
theorem integrable_logKernel_uniform_pair (N : ℕ) (hN : 0 < N) :
    Integrable (fun p : ℝ × ℝ => logKernel (p.1 - p.2))
      ((uniformOn (Ico 0 (N : ℝ))).prod (uniformOn (Ico 0 (N : ℝ)))) := by
  let μ := uniformOn (Ico 0 (N : ℝ))
  have : IsProbabilityMeasure μ := uniformOn_probability (uncenteredCircularWindow N hN)
  have hf : Measurable (fun p : ℝ × ℝ => logKernel (p.1 - p.2)) :=
    measurable_logKernel.comp (measurable_fst.sub measurable_snd)
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (integrable_logKernel_uniform_row (N : ℝ) (Nat.cast_pos.mpr hN)), ?_⟩
  have hm : Measurable (fun x : ℝ => ∫ y, ‖logKernel (x - y)‖ ∂μ) :=
    hf.norm.stronglyMeasurable.integral_prod_right'.measurable
  apply (integrable_const ((volume (Ico 0 (N : ℝ)))⁻¹.toReal *
    ∫ z in -(N : ℝ)..(N : ℝ), ‖logKernel z‖)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_uniformOn_mem (uncenteredCircularWindow N hN)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact integral_norm_logKernel_uniform_row_le (N : ℝ) (Nat.cast_pos.mpr hN) hx

/-- The finite-coordinate expansion of the intrinsic logarithmic energy. -/
def intrinsicCoordinateValue (N : ℕ) (u : Fin N → ℝ) : ℝ :=
  (∑ i, ∑ j, logKernel (u i - u j)) -
    2 * (∑ i, intervalPotential (N : ℝ) (u i)) + backgroundEnergy (N : ℝ)

private theorem integrable_intervalPotential_uniform (N : ℕ) (hN : 0 < N) :
    Integrable (intervalPotential (N : ℝ)) (uniformOn (Ico 0 (N : ℝ))) := by
  have hc : Continuous (intervalPotential (N : ℝ)) := by
    rw [show intervalPotential (N : ℝ) = (fun x =>
      (N : ℝ) - x * Real.log x - ((N : ℝ) - x) * Real.log ((N : ℝ) - x)) from
      funext (intervalPotential_eq (Nat.cast_pos.mpr hN))]
    exact (continuous_const.sub Real.continuous_mul_log).sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hi : IntegrableOn (intervalPotential (N : ℝ)) (Ico 0 (N : ℝ)) volume :=
    hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  apply hi.smul_measure
  rw [Real.volume_Ico, sub_zero]
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hN)).ne'

/-- Both atomic logarithms and the point/background terms are integrable under
independent uniform coordinates, including the shared zero-diagonal convention. -/
theorem integrable_intrinsicCoordinateValue_reference (N : ℕ) (hN : 0 < N) :
    Integrable (intrinsicCoordinateValue N)
      (independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))) := by
  let μ := uniformOn (Ico 0 (N : ℝ))
  have : IsProbabilityMeasure μ := uniformOn_probability (uncenteredCircularWindow N hN)
  have hpair (i j : Fin N) (hij : i ≠ j) :
      MeasurePreserving (fun u : Fin N → ℝ => (u i, u j))
        (independentCoordinates N μ) (μ.prod μ) := by
    have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
      (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
    have hmap := hind.map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq,
      (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq] at hmap
    exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), hmap⟩
  have hatom : Integrable (fun u : Fin N → ℝ => ∑ i, ∑ j, logKernel (u i - u j))
      (independentCoordinates N μ) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    by_cases hij : i = j
    · simp only [hij, sub_self, logKernel_zero]
      exact integrable_zero _ _ _
    · exact ((hpair i j hij).integrable_comp
        (measurable_logKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
          (integrable_logKernel_uniform_pair N hN)
  have hpot : Integrable (fun u : Fin N → ℝ => ∑ i, intervalPotential (N : ℝ) (u i))
      (independentCoordinates N μ) := by
    apply integrable_finsetSum
    intro i _
    exact ((measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp
      (integrable_intervalPotential_uniform N hN).aestronglyMeasurable).mpr
        (integrable_intervalPotential_uniform N hN)
  exact (hatom.sub (hpot.const_mul 2)).add (integrable_const _)


theorem restrictedLogEnergy_ofTuple (N : ℕ) (u : Fin N → ℝ)
    (hmem : ∀ i, u i ∈ box (N : ℝ)) :
    restrictedKernelEnergy (N : ℝ) logKernel (Configuration.ofTuple u) =
      intrinsicCoordinateValue N u := by
  have hi := (ofTuple_mem_fibre u hmem).1
  have hr : (Configuration.ofTuple u).measure.restrict (box (N : ℝ)) =
      (Configuration.ofTuple u).measure := Measure.restrict_eq_self_of_ae_mem hi
  unfold restrictedKernelEnergy intrinsicCoordinateValue
  rw [hr]
  simp_rw [integral_ofTuple]
  rfl

/-- The actual intrinsic logarithmic expansion is integrable under the circular
configuration law. No stochastic estimate enters this finite-volume statement. -/
theorem integrable_restrictedLogEnergy_gibbs {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    Integrable (restrictedKernelEnergy (N : ℝ) logKernel)
      (periodicGibbsConfigurationLaw β N) := by
  have hmap : MeasurePreserving (@Configuration.ofTuple N)
      (periodicCoordinateGibbs β N) (periodicGibbsConfigurationLaw β N) :=
    ⟨Configuration.measurable_ofTuple N, rfl⟩
  apply (hmap.integrable_comp
    (measurable_restrictedKernelEnergy (N : ℝ) measurable_logKernel).aestronglyMeasurable).mp
  apply (integrable_periodicCoordinateGibbs_of_reference hβ N hN
    (integrable_intrinsicCoordinateValue_reference N hN)).congr
  filter_upwards [(periodicCoordinateGibbs_absolutelyContinuous β N).ae_le
    (ae_circularReference_tuple_good N hN)] with u hu
  exact (restrictedLogEnergy_ofTuple N u (fun i => by
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    exact ⟨(hu.2 i).1.le, (hu.2 i).2.le⟩)).symm

theorem intrinsicEnergy_eq_coe_restrictedLogEnergy (n : ℝ) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) (hs : γ.Simple) :
    intrinsicEnergy n γ = (restrictedKernelEnergy n logKernel γ : EReal) := by
  have hr : γ.measure.restrict (box n) = γ.measure :=
    Measure.restrict_eq_self_of_ae_mem hi
  rw [intrinsicEnergy, ite_eq_left ⟨hi, hs⟩]
  unfold restrictedKernelEnergy
  rw [hr]
  rfl

theorem periodicConfigurationError_eq_sub (n : ℝ) (hn : 0 < n) (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (box n)) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hnn : γ.measure {n} = 0) :
    periodicConfigurationError n γ = restrictedKernelEnergy n logKernel γ -
      (periodicConfigurationEnergy n γ).toReal := by
  have he := intrinsicEnergy_eq_periodic_add_error n hn γ hi hs h0 hnn
  rw [intrinsicEnergy_eq_coe_restrictedLogEnergy n γ hi hs,
    periodicConfigurationEnergy, ite_eq_left ⟨hi, hs⟩, ← EReal.coe_add] at he
  have hr : restrictedKernelEnergy n logKernel γ =
      restrictedKernelEnergy n (periodicComparisonKernel n) γ + periodicConfigurationError n γ :=
    EReal.coe_injective he
  rw [periodicConfigurationEnergy, ite_eq_left ⟨hi, hs⟩, EReal.toReal_coe]
  linarith

theorem integrable_restrictedLogEnergy_binomial (N : ℕ) (hN : 0 < N) :
    Integrable (restrictedKernelEnergy (N : ℝ) logKernel)
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N) := by
  rw [← binomial_uncenteredCircularWindow_eq N hN N]
  have hmap : MeasurePreserving (@Configuration.ofTuple N)
      (independentCoordinates N (uniformOn (Ico 0 (N : ℝ))))
      (binomial (uncenteredCircularWindow N hN) N) :=
    ⟨Configuration.measurable_ofTuple N, rfl⟩
  apply (hmap.integrable_comp
    (measurable_restrictedKernelEnergy (N : ℝ) measurable_logKernel).aestronglyMeasurable).mp
  apply (integrable_intrinsicCoordinateValue_reference N hN).congr
  filter_upwards [ae_circularReference_tuple_good N hN] with u hu
  exact (restrictedLogEnergy_ofTuple N u (fun i => by
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    exact ⟨(hu.2 i).1.le, (hu.2 i).2.le⟩)).symm

theorem integrable_periodicConfigurationError_binomial (N : ℕ) (hN : 0 < N) :
    Integrable (periodicConfigurationError (N : ℝ))
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N) := by
  apply ((integrable_restrictedLogEnergy_binomial N hN).sub
    (integrable_periodicConfigurationEnergy_binomial N hN)).congr
  filter_upwards [ae_binomial_periodicComparison_good N hN] with γ hγ
  exact (periodicConfigurationError_eq_sub (N : ℝ) (Nat.cast_pos.mpr hN) γ
    hγ.1.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2).symm

/-- Equation (33)'s periodic error is L¹ under the finite circular Gibbs law.
This is a finite-volume integrability result, with no growth-rate assertion. -/
theorem integrable_periodicConfigurationError_gibbs {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    Integrable (periodicConfigurationError (N : ℝ)) (periodicGibbsConfigurationLaw β N) := by
  apply ((integrable_restrictedLogEnergy_gibbs hβ N hN).sub
    (integrable_periodicConfigurationEnergy_gibbs hβ N hN)).congr
  filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN] with γ hγ
  exact (periodicConfigurationError_eq_sub (N : ℝ) (Nat.cast_pos.mpr hN) γ
    hγ.1.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2).symm


                                                                            
                                                       
theorem integrable_intrinsicEnergy_gibbs {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    Integrable (fun γ => (intrinsicEnergy (N : ℝ) γ).toReal)
      (periodicGibbsConfigurationLaw β N) := by
  apply (integrable_restrictedLogEnergy_gibbs hβ N hN).congr
  filter_upwards [ae_periodicGibbs_periodicComparison_good hβ N hN] with γ hγ
  rw [intrinsicEnergy_eq_coe_restrictedLogEnergy (N : ℝ) γ hγ.1.1 hγ.2.1, EReal.toReal_coe]

/-- The empty sector is included: its error is integrable under the Dirac law. -/
theorem integrable_periodicConfigurationError_gibbs_all {β : ℝ} (hβ : 0 < β)
    (N : ℕ) :
    Integrable (periodicConfigurationError (N : ℝ)) (periodicGibbsConfigurationLaw β N) := by
  by_cases hN : N = 0
  · subst N
    rw [periodicGibbsConfigurationLaw_zero]
    simpa only [Nat.cast_zero] using
      (integrable_dirac' (measurable_periodicConfigurationError 0).stronglyMeasurable
        (a := Configuration.ofTuple (n := 0) Fin.elim0) (by simp))
  · exact integrable_periodicConfigurationError_gibbs hβ N (Nat.pos_of_ne_zero hN)

end
end SineBetaDLR
end
