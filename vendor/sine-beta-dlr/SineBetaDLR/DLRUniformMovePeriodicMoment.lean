module

public import SineBetaDLR.DLRUniformMovePeriodicComparison

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The same finite arc-variance bound in the centered cell, including its
right endpoint which carries no particle under the finite law. -/
theorem circularConfigurationLaw_centered_arc_variance_le {β C : ℝ}
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : -(N : ℝ)/2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (N : ℝ)/2) :
    (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
      ∂circularConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)) := by
  let a' := a+(N : ℝ)/2
  let b' := b+(N : ℝ)/2
  let f := fun γ : Configuration => ENNReal.ofReal (((γ.count (Icc a' b') : ℝ)-(b'-a'))^2)
  have ha' : 0 ≤ a' := by dsimp [a']; linarith
  have hab' : a' ≤ b' := add_le_add_left hab _
  have hb' : b' ≤ N := by dsimp [b']; linarith
  have hd : b'-a' = b-a := by dsimp [b',a']; ring
  have hm : Measurable f :=
    ((((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const (b'-a')).pow_const 2).ennreal_ofReal
  have h := hV N hN a' b' ha' hab' hb'
  change (∫⁻ γ, f γ ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b'-a')) at h
  rw [hd] at h
  rw [periodicGibbsConfigurationLaw_eq_translated_circular β N hN,
    lintegral_map hm (Configuration.measurable_translate _)] at h
  apply le_trans (le_of_eq ?_) h
  apply lintegral_congr_ae
  filter_upwards [ae_circularConfigurationLaw_mem_fibre β N] with γ hγ
  have hAtom : γ.measure {(N : ℝ)/2} = 0 := by
    apply measure_mono_null _ hγ.1
    rintro x (rfl : x = (N : ℝ)/2)
    exact fun hx => (lt_irrefl _ hx.2)
  have hRest : γ.restrict (circularCell N) measurableSet_Ico = γ := by
    apply Configuration.ext_measure
    exact Measure.restrict_eq_self_of_ae_mem hγ.1
  have hc := count_circularCenteredToUncentered_arc N γ ha' hb' hAtom
  rw [circularCenteredToUncentered, hRest,
    show a'-(N : ℝ)/2 = a by dsimp [a']; ring,
    show b'-(N : ℝ)/2 = b by dsimp [b']; ring] at hc
  dsimp only [f]
  rw [hc, hd]

private theorem lintegral_abs_dlrCenteredDiscrepancy_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    (∫⁻ γ, ENNReal.ofReal |dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t)|
      ∂circularConfigurationLaw β N) ≤ ENNReal.ofReal (Real.sqrt (C * (N : ℝ))) := by
  let μ := circularConfigurationLaw β N
  have : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let D := fun γ : Configuration => dlrFarSideDiscrepancy .right (-(N : ℝ)/2) (γ,t)
  have hm : Measurable D :=
    (measurable_dlrFarSideDiscrepancy .right (-(N : ℝ)/2)).comp (measurable_id.prodMk measurable_const)
  have hM := lintegral_abs_mul_le_rpow μ (f := D) (g := fun _ => (1 : ℝ)) hm measurable_const
  simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ,
    mul_one, ENNReal.one_rpow] at hM
  calc
    _ ≤ (∫⁻ γ, ENNReal.ofReal ((D γ)^2) ∂μ) ^ (1/2 : ℝ) := hM
    _ ≤ ENNReal.ofReal (C * (N : ℝ)) ^ (1/2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      have hb : -(N : ℝ)/2+t ≤ (N : ℝ)/2 := by linarith [ht.2]
      have hVar := circularConfigurationLaw_centered_arc_variance_le hV hN
        (a := -(N : ℝ)/2) (b := -(N : ℝ)/2+t) le_rfl (le_add_of_nonneg_right ht.1) hb
      rw [add_sub_cancel_left] at hVar
      exact hVar.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht.2 hC))
    _ = _ := by rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (by norm_num),
      Real.sqrt_eq_rpow]

private theorem lintegral_dlrCircularCellDiscrepancyIntegral_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) :
    (∫⁻ γ, ENNReal.ofReal (dlrCircularCellDiscrepancyIntegral N γ) ∂circularConfigurationLaw β N) ≤
      ENNReal.ofReal ((N : ℝ) * Real.sqrt (C * (N : ℝ))) := by
  let μ := circularConfigurationLaw β N
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (N : ℝ))
  let _ : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let F : Configuration × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |dlrFarSideDiscrepancy .right (-(N : ℝ)/2) p|
  have hm : Measurable F := by
    simpa only [F, Real.norm_eq_abs] using
      (measurable_dlrFarSideDiscrepancy .right (-(N : ℝ)/2)).norm.ennreal_ofReal
  have hEq (γ : Configuration) :
      ENNReal.ofReal (dlrCircularCellDiscrepancyIntegral N γ) = ∫⁻ t, F (γ,t) ∂ν := by
    exact ofReal_integral_eq_lintegral_ofReal (integrable_dlrFarSideDiscrepancy_norm_cell N γ)
      (ae_of_all _ fun _ => abs_nonneg _)
  simp_rw [hEq]
  rw [← lintegral_prod F hm.aemeasurable, lintegral_prod_symm F hm.aemeasurable]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (Real.sqrt (C*(N : ℝ))) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (N : ℝ)) measurableSet_Ioc]
        with t ht
      exact lintegral_abs_dlrCenteredDiscrepancy_le hβ hC hV hN ⟨ht.1.le, ht.2⟩
    _ = _ := by
      rw [lintegral_const, show ν univ = ENNReal.ofReal (N : ℝ) from by
        simp [ν, Real.volume_Ioc], mul_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The error envelope for the finite periodic exterior has vanishing
expectation. The only probabilistic input is the finite circular arc variance. -/
theorem tendsto_lintegral_dlrCircularCorrectionEnvelope {β B : ℝ} (hβ : 0 < β)
    (hV : LinearCircularArcCountBound β) (hB : 0 ≤ B) :
    Tendsto (fun N : ℕ => ∫⁻ γ, ENNReal.ofReal (dlrCircularCorrectionEnvelope N B γ)
      ∂circularConfigurationLaw β N) atTop (𝓝 0) := by
  obtain ⟨C, hC, hVar⟩ := hV
  let K := 17 * periodicErrorKernelBound
  let U := fun N : ℕ => K*B*Real.sqrt C / Real.sqrt (N : ℝ) + 3*K*B^2/(N : ℝ)
  have hNat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLimit : Tendsto U atTop (𝓝 0) := by
    dsimp [U]
    simpa only [zero_add, Function.comp_apply] using
      (((Real.tendsto_sqrt_atTop.comp hNat).const_div_atTop (K*B*Real.sqrt C)).add
        (hNat.const_div_atTop (3*K*B^2)))
  have hLimit' : Tendsto (fun N => ENNReal.ofReal (U N)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hLimit
    rw [ENNReal.ofReal_zero] at h
    convert h using 1; rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  let μ := circularConfigurationLaw β N
  let _ : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let a := dlrPeriodicCurvatureBound (N : ℝ)*B
  let c := 3*dlrPeriodicCurvatureBound (N : ℝ)*B^2*(N : ℝ)
  have ha : 0 ≤ a := mul_nonneg (dlrPeriodicCurvatureBound_nonneg _) hB
  have hc : 0 ≤ c := by dsimp [c]; positivity [dlrPeriodicCurvatureBound_nonneg (N : ℝ)]
  have hPoint (γ : Configuration) : ENNReal.ofReal (dlrCircularCorrectionEnvelope N B γ) =
      ENNReal.ofReal a * ENNReal.ofReal (dlrCircularCellDiscrepancyIntegral N γ) + ENNReal.ofReal c := by
    change ENNReal.ofReal (a * dlrCircularCellDiscrepancyIntegral N γ+c) = _
    rw [ENNReal.ofReal_add (mul_nonneg ha (dlrCircularCellDiscrepancyIntegral_nonneg N γ)) hc,
      ENNReal.ofReal_mul ha]
  have hm := (measurable_dlrCircularCellDiscrepancyIntegral N).ennreal_ofReal
  simp_rw [hPoint]
  change (∫⁻ γ, ENNReal.ofReal a * ENNReal.ofReal (dlrCircularCellDiscrepancyIntegral N γ) +
    ENNReal.ofReal c ∂μ) ≤ _
  rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm, lintegral_const, measure_univ, mul_one]
  have hh := lintegral_dlrCircularCellDiscrepancyIntegral_le hβ hC hVar hN
  refine (add_le_add (mul_le_mul' le_rfl hh) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add
      (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) hc]
  congr 1
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos_of_pos hn
  dsimp [a,c,U, K, dlrPeriodicCurvatureBound]
  rw [Real.sqrt_mul hC]
  field_simp
  generalize hS : Real.sqrt (N : ℝ) = s
  have hs' := Real.sq_sqrt hn.le
  rw [hS] at hs'
  rw [← hs']
  ring

/-- The uniform envelope vanishes in probability for the finite circular
laws, with no assumption on a coupling of different ranks. -/
theorem tendsto_measure_dlrCircularCorrectionEnvelope_ge {β B ε : ℝ} (hβ : 0 < β)
    (hV : LinearCircularArcCountBound β) (hB : 0 ≤ B) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => circularConfigurationLaw β N
      {γ | ε ≤ dlrCircularCorrectionEnvelope N B γ}) atTop (𝓝 0) := by
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  have h := tendsto_lintegral_dlrCircularCorrectionEnvelope hβ hV hB
  have ht := ENNReal.Tendsto.mul_const (b := (ENNReal.ofReal ε)⁻¹)
    h (Or.inr (ENNReal.inv_ne_top.mpr hε'))
  simp only [← div_eq_mul_inv, ENNReal.zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro N
  have hSet : {γ | ε ≤ dlrCircularCorrectionEnvelope N B γ} =
      {γ | ENNReal.ofReal ε ≤ ENNReal.ofReal (dlrCircularCorrectionEnvelope N B γ)} := by
    ext γ
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (dlrCircularCorrectionEnvelope_nonneg N hB γ)]
  change circularConfigurationLaw β N {γ | ε ≤ dlrCircularCorrectionEnvelope N B γ} ≤ _
  rw [hSet]
  exact meas_ge_le_lintegral_div (measurable_dlrCircularCorrectionEnvelope N B).ennreal_ofReal.aemeasurable
    hε' ENNReal.ofReal_ne_top

end

end SineBetaDLR

end
