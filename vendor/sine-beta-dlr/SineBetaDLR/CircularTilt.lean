module

public import SineBetaDLR.PeriodicComparison
public import SineBetaDLR.GibbsEntropy
public import SineBetaDLR.ReplacementLaw

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

def circularExponent (β : ℝ) (N : ℕ) (η : Configuration) : ℝ :=
  -(β / 2) * (periodicConfigurationEnergy (N : ℝ) η).toReal

theorem measurable_circularExponent (β : ℝ) (N : ℕ) : Measurable (circularExponent β N) :=
  (measurable_periodicConfigurationEnergy (N : ℝ)).ereal_toReal.const_mul _

theorem ae_circularReference_tuple_good (N : ℕ) (hN : 0 < N) :
    ∀ᵐ u ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ))),
      Function.Injective u ∧ ∀ i, u i ∈ Ioo 0 (N : ℝ) := by
  have : IsProbabilityMeasure (uniformOn (Ico 0 (N : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow N hN)
  have hzero : ∀ᵐ u ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ))), ∀ i, u i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin N => uniformOn (Ico 0 (N : ℝ))) i 0
  filter_upwards [ae_independentCoordinates_injective N (uniformOn (Ico 0 (N : ℝ))),
    ae_independentCoordinates_mem (uncenteredCircularWindow N hN) N, hzero] with u hu hmem hz
  refine ⟨hu, fun i => ⟨?_, (hmem i).2⟩⟩
  exact lt_of_le_of_ne (hmem i).1 (hz i).symm

private theorem quotient_injective_of_good_tuple (N : ℕ) (hN : 0 < N)
    (u : Fin N → ℝ) (hu : Function.Injective u) (hmem : ∀ i, u i ∈ Ioo 0 (N : ℝ)) :
    Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
  have : Fact (0 < (N : ℝ)) := ⟨Nat.cast_pos.mpr hN⟩
  intro i j hij
  apply hu
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := (N : ℝ))
    (by simpa using (show u i ∈ Ico 0 (N : ℝ) from ⟨(hmem i).1.le, (hmem i).2⟩))
    (by simpa using (show u j ∈ Ico 0 (N : ℝ) from ⟨(hmem j).1.le, (hmem j).2⟩))).mp hij

theorem circularExponent_ofTuple (β : ℝ) (N : ℕ) (hN : 0 < N)
    (u : Fin N → ℝ) (hu : Function.Injective u) (hmem : ∀ i, u i ∈ Ioo 0 (N : ℝ)) :
    circularExponent β N (Configuration.ofTuple u) =
      -β * periodicHamiltonianValue (N : ℝ) u -
        (β / 2) * (N : ℝ) * periodicNormalization (N : ℝ) := by
  rw [circularExponent, periodicConfigurationEnergy_ofTuple N hN u hu hmem,
    periodicCoordinateEnergy, ite_eq_left (quotient_injective_of_good_tuple N hN u hu hmem),
    EReal.toReal_coe, periodicEnergyValue_eq_two_hamiltonian N hN]
  ring

theorem ae_circularExponent_weight (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (fun u => ENNReal.ofReal (Real.exp (circularExponent β N (Configuration.ofTuple u)))) =ᵐ[
      independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))]
      (fun u => ENNReal.ofReal (Real.exp (-(β / 2) * (N : ℝ) * periodicNormalization (N : ℝ))) *
        periodicCoordinateWeight β N u) := by
  filter_upwards [ae_circularReference_tuple_good N hN] with u hu
  rw [circularExponent_ofTuple β N hN u hu.1 hu.2,
    periodicCoordinateWeight, ite_eq_left (quotient_injective_of_good_tuple N hN u hu.1 hu.2),
    sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show -(β / 2 * (N : ℝ) * periodicNormalization (N : ℝ)) =
    -(β / 2) * (N : ℝ) * periodicNormalization (N : ℝ) by ring, mul_comm]

private theorem map_withDensity_comp_of_measurePreserving {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {μ : Measure α} {ν : Measure δ}
    {f : α → δ} (hf : MeasurePreserving f μ ν) {g : δ → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  calc
    (∫⁻ x in f ⁻¹' s, (g ∘ f) x ∂μ) = ∫⁻ x, (s.indicator g) (f x) ∂μ := by
      rw [← lintegral_indicator (hf.measurable hs)]
      rfl
    _ = ∫⁻ y, s.indicator g y ∂ν := hf.lintegral_comp (hg.indicator hs)
    _ = _ := lintegral_indicator hs g

theorem circular_exponential_partition (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (∫⁻ η, ENNReal.ofReal (Real.exp (circularExponent β N η))
      ∂binomial (uncenteredCircularWindow N hN) N) =
      ENNReal.ofReal (Real.exp (-(β / 2) * (N : ℝ) * periodicNormalization (N : ℝ))) *
        periodicCoordinatePartition β N := by
  rw [binomial, lintegral_map ((measurable_circularExponent β N).exp.ennreal_ofReal)
    (Configuration.measurable_ofTuple N)]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (circularExponent β N (Configuration.ofTuple u)))
    ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))) = _
  rw [lintegral_congr_ae (ae_circularExponent_weight β N hN),
    lintegral_const_mul _ (measurable_periodicCoordinateWeight β N)]
  rfl

theorem integrable_exp_circularExponent {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (fun η => Real.exp (circularExponent β N η))
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N) := by
  rw [← binomial_uncenteredCircularWindow_eq N hN N]
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_circularExponent β N).exp.aestronglyMeasurable
    (ae_of_all _ (fun _ => Real.exp_nonneg _))).mp
  rw [circular_exponential_partition β N hN, periodicCoordinatePartition_eq_circular β N hN]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (circularPartition_lt_top hβ.le N)).ne

/-- The circular side of (58), on the exact neutral closed-box binomial fibre. -/
theorem periodicGibbsConfigurationLaw_eq_tilted {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    periodicGibbsConfigurationLaw β N =
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N).tilted (circularExponent β N) := by
  let μ := independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))
  let ν := binomial (uncenteredCircularWindow N hN) N
  let w := fun η => ENNReal.ofReal (Real.exp (circularExponent β N η))
  let c := ENNReal.ofReal (Real.exp (-(β / 2) * (N : ℝ) * periodicNormalization (N : ℝ)))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : Measurable w := (measurable_circularExponent β N).exp.ennreal_ofReal
  have hmap : MeasurePreserving (@Configuration.ofTuple N) μ ν :=
    ⟨Configuration.measurable_ofTuple N, rfl⟩
  have hwAE : w ∘ (@Configuration.ofTuple N) =ᵐ[μ] c • periodicCoordinateWeight β N :=
    ae_circularExponent_weight β N hN
  have hdensity : ν.withDensity w = c • (μ.withDensity (periodicCoordinateWeight β N)).map Configuration.ofTuple := by
    rw [← map_withDensity_comp_of_measurePreserving hmap hw,
      withDensity_congr_ae hwAE,
      withDensity_smul _ (measurable_periodicCoordinateWeight β N),
      Measure.map_smul _ (Configuration.measurable_ofTuple N).aemeasurable]
  have hpart : (∫⁻ η, w η ∂ν) = c * periodicCoordinatePartition β N := circular_exponential_partition β N hN
  have hcancel : (c * periodicCoordinatePartition β N)⁻¹ * c = (periodicCoordinatePartition β N)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    calc
      c⁻¹ * (periodicCoordinatePartition β N)⁻¹ * c = (periodicCoordinatePartition β N)⁻¹ * c⁻¹ * c := by ac_rfl
      _ = _ := ENNReal.inv_mul_cancel_right hc0 hct
  rw [← binomial_uncenteredCircularWindow_eq N hN N,
    ← normalized_withDensity_exp_eq_tilted ν (circularExponent β N)
      (by simpa only [ν, binomial_uncenteredCircularWindow_eq N hN N] using integrable_exp_circularExponent hβ N hN)]
  change periodicGibbsConfigurationLaw β N = (∫⁻ η, w η ∂ν)⁻¹ • ν.withDensity w
  rw [hpart, hdensity, smul_smul, hcancel, periodicGibbsConfigurationLaw, periodicCoordinateGibbs,
    Measure.map_smul _ (Configuration.measurable_ofTuple N).aemeasurable]

theorem integrable_periodicConfigurationEnergy_gibbs {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (fun η => (periodicConfigurationEnergy (N : ℝ) η).toReal)
      (periodicGibbsConfigurationLaw β N) := by
  have hmap : MeasurePreserving (@Configuration.ofTuple N) (periodicCoordinateGibbs β N)
      (periodicGibbsConfigurationLaw β N) := ⟨Configuration.measurable_ofTuple N, rfl⟩
  apply (hmap.integrable_comp (measurable_periodicConfigurationEnergy (N : ℝ)).ereal_toReal.aestronglyMeasurable).mp
  apply (integrable_periodicCoordinateEnergy_toReal hβ N hN).congr
  filter_upwards [(periodicCoordinateGibbs_absolutelyContinuous β N).ae_le
    (ae_circularReference_tuple_good N hN)] with u hu
  exact (congrArg EReal.toReal (periodicConfigurationEnergy_ofTuple N hN u hu.1 hu.2)).symm

theorem integrable_circularExponent_gibbs {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (circularExponent β N) (periodicGibbsConfigurationLaw β N) :=
  (integrable_periodicConfigurationEnergy_gibbs hβ N hN).const_mul _

private theorem integrable_periodicKernel_uniform_row (p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun y => periodicLogSineKernel p (x - y)) (uniformOn (Ico 0 p)) := by
  have hi := (periodicLogSineKernel_intervalIntegrable p hp (x - p) x).comp_sub_left x
  have hi' : IntervalIntegrable (fun y => periodicLogSineKernel p (x - y)) volume 0 p := by
    simpa only [sub_self, sub_sub_cancel] using hi.symm
  have hset : Integrable (fun y => periodicLogSineKernel p (x - y)) (volume.restrict (Ico 0 p)) := by
    rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0 : ℝ) p =ᵐ[volume] Ioc 0 p)]
    exact hi'.1
  apply hset.smul_measure
  rw [Real.volume_Ico, sub_zero]
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne'

private theorem integral_norm_periodicKernel_uniform_row (p : ℝ) (hp : 0 < p) (x : ℝ) :
    (∫ y, ‖periodicLogSineKernel p (x - y)‖ ∂uniformOn (Ico 0 p)) =
      (volume (Ico 0 p))⁻¹.toReal * ∫ y in (0 : ℝ)..p, ‖periodicLogSineKernel p y‖ := by
  rw [uniformOn, integral_smul_measure]
  simp only [smul_eq_mul]
  congr 1
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc : Ico (0 : ℝ) p =ᵐ[volume] Ioc 0 p),
    ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_sub_left (f := fun z : ℝ => ‖periodicLogSineKernel p z‖) x]
  have hper := (periodicLogSineKernel_periodic p hp).comp (fun r : ℝ => ‖r‖)
  have hs := hper.intervalIntegral_add_eq (x - p) 0
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, sub_zero] using hs

private theorem integrable_periodicKernel_uniform_pair (N : ℕ) (hN : 0 < N) :
    Integrable (fun p : ℝ × ℝ => periodicLogSineKernel (N : ℝ) (p.1 - p.2))
      ((uniformOn (Ico 0 (N : ℝ))).prod (uniformOn (Ico 0 (N : ℝ)))) := by
  have : IsProbabilityMeasure (uniformOn (Ico 0 (N : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow N hN)
  have hf : Measurable (fun p : ℝ × ℝ => periodicLogSineKernel (N : ℝ) (p.1 - p.2)) := by
    unfold periodicLogSineKernel
    fun_prop
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (integrable_periodicKernel_uniform_row (N : ℝ) (Nat.cast_pos.mpr hN)), ?_⟩
  have heq : (fun x : ℝ => ∫ y, ‖periodicLogSineKernel (N : ℝ) (x - y)‖
      ∂uniformOn (Ico 0 (N : ℝ))) = fun _ =>
      (volume (Ico 0 (N : ℝ)))⁻¹.toReal * ∫ y in (0 : ℝ)..(N : ℝ), ‖periodicLogSineKernel (N : ℝ) y‖ :=
    funext (integral_norm_periodicKernel_uniform_row (N : ℝ) (Nat.cast_pos.mpr hN))
  rw [heq]
  exact integrable_const _

theorem integrable_periodicHamiltonianValue_circularReference (N : ℕ) (hN : 0 < N) :
    Integrable (periodicHamiltonianValue (N : ℝ))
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
  unfold periodicHamiltonianValue
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    change Integrable (fun u : Fin N → ℝ => periodicLogSineKernel (N : ℝ) (u i - u j))
      (independentCoordinates N μ)
    have hm : Measurable (fun p : ℝ × ℝ => periodicLogSineKernel (N : ℝ) (p.1 - p.2)) := by
      unfold periodicLogSineKernel
      fun_prop
    exact ((hpair i j (ne_of_lt hij)).integrable_comp hm.aestronglyMeasurable).mpr
      (integrable_periodicKernel_uniform_pair N hN)
  · simp only [ite_eq_right hij]
    exact integrable_zero _ _ _

theorem integrable_circularExponent_binomial (β : ℝ) (N : ℕ) (hN : 0 < N) :
    Integrable (circularExponent β N)
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N) := by
  have : IsProbabilityMeasure (uniformOn (Ico 0 (N : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow N hN)
  rw [← binomial_uncenteredCircularWindow_eq N hN N]
  have hmap : MeasurePreserving (@Configuration.ofTuple N)
      (independentCoordinates N (uniformOn (Ico 0 (N : ℝ))))
      (binomial (uncenteredCircularWindow N hN) N) := ⟨Configuration.measurable_ofTuple N, rfl⟩
  apply (hmap.integrable_comp (measurable_circularExponent β N).aestronglyMeasurable).mp
  apply (((integrable_periodicHamiltonianValue_circularReference N hN).const_mul (-β)).sub
    (integrable_const ((β / 2) * (N : ℝ) * periodicNormalization (N : ℝ)))).congr
  filter_upwards [ae_circularReference_tuple_good N hN] with u hu
  exact (circularExponent_ofTuple β N hN u hu.1 hu.2).symm

theorem integrable_periodicConfigurationEnergy_binomial (N : ℕ) (hN : 0 < N) :
    Integrable (fun η => (periodicConfigurationEnergy (N : ℝ) η).toReal)
      (binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N) := by
  convert integrable_circularExponent_binomial (-2) N hN using 1
  ext η
  norm_num [circularExponent]

theorem ae_binomial_periodicComparison_good (N : ℕ) (hN : 0 < N) :
    ∀ᵐ η ∂binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N,
      η ∈ Configuration.fibre (box (N : ℝ)) N ∧ η.Simple ∧
        η.measure {0} = 0 ∧ η.measure {(N : ℝ)} = 0 := by
  rw [← binomial_uncenteredCircularWindow_eq N hN N]
  have hevent : MeasurableSet {η : Configuration |
      η ∈ Configuration.fibre (box (N : ℝ)) N ∧ η.Simple ∧
        η.measure {0} = 0 ∧ η.measure {(N : ℝ)} = 0} :=
    (Configuration.measurableSet_fibre (measurableSet_box _) N).inter
      (Configuration.measurableSet_simple.inter
        ((measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton 0)) measurable_const).inter
          (measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton (N : ℝ))) measurable_const)))
  apply (ae_map_iff (Configuration.measurable_ofTuple N).aemeasurable hevent).mpr
  filter_upwards [ae_circularReference_tuple_good N hN] with u hu
  have hmem : ∀ i, u i ∈ box (N : ℝ) := by
    intro i
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    exact ⟨(hu.2 i).1.le, (hu.2 i).2.le⟩
  refine ⟨ofTuple_mem_fibre u hmem, ofTuple_simple_of_injective u hu.1, ?_, ?_⟩
  · have hne : ∀ i, u i ≠ (0 : ℝ) := fun i => (hu.2 i).1.ne'
    simp [Configuration.ofTuple, Measure.finsetSum_apply, hne]
  · have hne : ∀ i, u i ≠ (N : ℝ) := fun i => (hu.2 i).2.ne
    simp [Configuration.ofTuple, Measure.finsetSum_apply, hne]

theorem ae_periodicGibbs_periodicComparison_good {β : ℝ} (_hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ η ∂periodicGibbsConfigurationLaw β N,
      η ∈ Configuration.fibre (box (N : ℝ)) N ∧ η.Simple ∧
        η.measure {0} = 0 ∧ η.measure {(N : ℝ)} = 0 := by
  apply (periodicGibbsConfigurationLaw_absolutelyContinuous_binomial β N hN).ae_le
  rw [binomial_uncenteredCircularWindow_eq N hN N]
  exact ae_binomial_periodicComparison_good N hN

theorem integrable_circularExponent_tilted {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (circularExponent β N)
      ((binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N).tilted (circularExponent β N)) := by
  rw [← periodicGibbsConfigurationLaw_eq_tilted hβ N hN]
  exact integrable_circularExponent_gibbs hβ N hN
