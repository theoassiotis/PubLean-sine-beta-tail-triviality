module

public import SineBetaDLR.AnnularField
public import SineBetaDLR.AnnularChargeBounds
public import SineBetaDLR.VacuumEnergyCoercivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

private theorem finiteAnnularTest_nonpos {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    finiteAnnularTest u α η X ≤ 0 :=
  Finset.sum_nonpos fun _ _ => annularTest_nonpos hα hαη _

private theorem smeared_finiteAnnularTest_nonpos {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (ρ x : ℝ) : smearedChargeTest ρ (finiteAnnularTest u α η) x ≤ 0 := by
  obtain ⟨h⟩ := nonempty_finiteAnnularApproximation u hα hαη
  rw [smearedChargeTest_eq_integral ρ h.measurable]
  exact integral_nonpos fun X => finiteAnnularTest_nonpos u hα hαη _

private theorem integral_inner_smeared_finiteAnnularTest_le {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    (∫ x, smearedChargeTest α (finiteAnnularTest u α η) x ∂(Configuration.ofTuple u).measure) ≤
      -(n : ℝ) * Real.log (η / α) := by
  rw [Configuration.integral_ofTuple]
  exact sum_planeCircleAverage_annularTest_inner_le_diagonal hα hαη (fun i => onAxis (u i))

private theorem integral_background_finiteAnnularTest_ge {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    -((2 : ℝ) * n * η) ≤ ∫ x, finiteAnnularTest u α η (onAxis x) := by
  have h := integral_sum_neg_annularTest_axis_sub_le hα hαη u
  have he : (∫ x, ∑ i, -annularTest α η (onAxis x - onAxis (u i))) =
      -(∫ x, finiteAnnularTest u α η (onAxis x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => Finset.sum_neg_distrib (fun i => annularTest α η (onAxis x - onAxis (u i)))
  rw [he] at h
  linarith

/-- The exact signed gain when the cutoff is increased for a finite list
of labels. All cross terms, including coincident labels, have the favorable
sign. The background contribution is at most four times the cutoff per point. -/
theorem finiteAnnularField_energy_gain {γ : Configuration} {F : Plane → Plane}
    {α η r : ℝ} (hα : 0 < α) (hαη : α < η)
    (hF : SmearedDivergenceCompatible α γ F) (hL : LocallyIntegrable F volume)
    {n : ℕ} (u : Fin n → ℝ)
    (hu : Configuration.ofTuple u = γ.restrict (Icc (-r) r) measurableSet_Icc) :
    let K := finiteAnnularField u α η
    2 * (∫ X, ⟪K X, F X⟫) + (∫ X, ‖K X‖ ^ 2) ≤
      2 * Real.pi * (-Real.log (η / α) + 4*η) * (n : ℝ) := by
  let K := finiteAnnularField u α η
  let φ := finiteAnnularTest u α η
  let γ₁ := Configuration.ofTuple u
  let S := Icc (-r) r
  obtain ⟨h⟩ := nonempty_finiteAnnularApproximation u hα hαη
  have hη := hα.trans hαη
  have hp : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall _ _) h.limit_zero
  have hPair := hF.pairing_of_smoothApproximation hL hα h
  have hK := h.integral_pairing_finiteAnnularField u hα hη
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hPair hK
  change 2 * (∫ X, ⟪K X, F X⟫) + (∫ X, ‖K X‖ ^ 2) ≤ _
  rw [hPair, hK]
  have hSplit : (∫ x, smearedChargeTest α φ x ∂γ.measure) =
      (∫ x, smearedChargeTest α φ x ∂γ₁.measure) +
      (∫ x in Sᶜ, smearedChargeTest α φ x ∂γ.measure) := by
    have hI := integrable_smearedChargeTest γ hα hp
    have h₁ : γ₁.measure = γ.measure.restrict S := congrArg Configuration.measure hu
    rw [h₁]
    nth_rw 1 [← Measure.restrict_add_restrict_compl (μ := γ.measure)
      (show MeasurableSet S from measurableSet_Icc)]
    exact integral_add_measure hI.restrict hI.restrict
  rw [hSplit]
  have hSelf := integral_inner_smeared_finiteAnnularTest_le u hα hαη
  have hOut : (∫ x, smearedChargeTest η φ x ∂γ₁.measure) ≤ 0 :=
    integral_nonpos (smeared_finiteAnnularTest_nonpos u hα hαη η)
  have hExt : (∫ x in Sᶜ, smearedChargeTest α φ x ∂γ.measure) ≤ 0 :=
    integral_nonpos (smeared_finiteAnnularTest_nonpos u hα hαη α)
  have hb := integral_background_finiteAnnularTest_ge u hα hαη
  dsimp only [φ, γ₁] at hOut hExt ⊢
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hSelf Real.pi_pos.le,
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hOut,
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hExt,
    mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

private theorem integrable_inner_of_memLp_two {μ : Measure Plane} {K F : Plane → Plane}
    (hK : MemLp K 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun X => ⟪K X, F X⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hK.toLp K) (hF.toLp F)).congr
  filter_upwards [hK.coeFn_toLp, hF.coeFn_toLp] with X hk hf
  rw [hk, hf]

private theorem ofReal_integral_sqNorm_eq {μ : Measure Plane} {F : Plane → Plane}
    (hF : Integrable (fun X => ‖F X‖ ^ 2) μ) :
    ENNReal.ofReal (∫ X, ‖F X‖ ^ 2 ∂μ) = ∫⁻ X, ENNReal.ofReal (‖F X‖ ^ 2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ => sq_nonneg _)

/-- Compare the two raw strip energies. The finite charge change has full
support in the enlarged strip and is exact on the narrower strip. -/
theorem raw_truncation_comparison {q α η : ℝ} {γ : Configuration} {E : Plane → Plane}
    (hα : 0 < α) (hαη : α < η) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hL : LocallyLq q E) (hD : DivergenceCompatible γ E)
    (hfinite : cutoffEnergy γ E α < ⊤) (r : ℝ) :
    let A := vacuumStripNorm (truncatedField γ E α) (r+η)
    let B := vacuumStripNorm (truncatedField γ E η) (r-η)
    B < ⊤ ∧ A < ⊤ ∧
      B.toReal ≤ A.toReal + 2 * Real.pi * (-Real.log (η / α) + 4*η) *
        (γ.count (Icc (-r) r) : ℝ) := by
  let S := Icc (-r) r
  let μ := (volume : Measure Plane).restrict (strip (r+η))
  let μ₀ := (volume : Measure Plane).restrict (strip (r-η))
  let n := γ.count S
  let F := truncatedField γ E α
  let G := truncatedField γ E η
  have hη := hα.trans hαη
  obtain ⟨u, hu⟩ := Configuration.exists_tuple_of_mem_fibre measurableSet_Icc
    (γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc (-r) r))
  let v : Fin n → ℝ := fun i => u i
  let K := finiteAnnularField v α η
  have hF := (hL.truncatedField (zero_lt_one.trans_le hq) hq₂ (γ := γ) (ε := α)).locallyIntegrable hq
  have hF₂ : MemLp F 2 μ := memLp_two_truncatedField_in_strip_of_cutoff_lt_top
    hF.aestronglyMeasurable hfinite
  have hFi := (memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂
  have hKi := integrable_sqNorm_finiteAnnularField v hα hαη
  have hK₂ : MemLp K 2 μ :=
    (memLp_two_iff_integrable_sq_norm (measurable_finiteAnnularField v α η).aestronglyMeasurable).mpr
      hKi.restrict
  have hPlusLp := hF₂.add hK₂
  have hPlus := (memLp_two_iff_integrable_sq_norm hPlusLp.aestronglyMeasurable).mp hPlusLp
  have hCross := integrable_inner_of_memLp_two hK₂ hF₂
  have hKoff {X : Plane} (hX : X ∉ strip (r+η)) : K X = 0 :=
    finiteAnnularField_eq_zero_of_notMem_strip v hαη (fun i => (u i).property) hX
  have hCrossEq : (∫ X, ⟪K X, F X⟫ ∂μ) = ∫ X, ⟪K X, F X⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hX => by rw [hKoff hX, inner_zero_left]
  have hKEq : (∫ X, ‖K X‖ ^ 2 ∂μ) = ∫ X, ‖K X‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hX => by simp [hKoff hX]
  have hRawAux :
      (∫ X, ‖F X + K X‖ ^ 2 ∂μ) ≤
        (∫ X, ‖F X‖ ^ 2 ∂μ) + 2 * Real.pi * (-Real.log (η / α) + 4*η) * n := by
    simp_rw [norm_add_sq_real, fun X => real_inner_comm (K X) (F X)]
    have hPairInt : Integrable (fun X => ‖F X‖ ^ 2 + 2 * ⟪K X, F X⟫) μ :=
      hFi.add (hCross.const_mul 2)
    have hKint : Integrable (fun X => ‖K X‖ ^ 2) μ := hKi.restrict
    rw [integral_add hPairInt hKint, integral_add hFi (hCross.const_mul 2),
      integral_const_mul, hCrossEq, hKEq]
    have hh := finiteAnnularField_energy_gain hα hαη (hD.truncated hL hq hq₂ hα) hF v hu
    exact (by linarith [hh])
  have hInside : vacuumStripNorm G (r-η) ≤
      ENNReal.ofReal (∫ X, ‖F X + K X‖ ^ 2 ∂μ) := by
    have hPlus' : Integrable (fun X => ‖F X + K X‖ ^ 2) μ := hPlus
    rw [ofReal_integral_sqNorm_eq hPlus']
    have ht : μ₀ ≤ μ := Measure.restrict_mono (strip_mono (by linarith)) le_rfl
    calc
      _ = ∫⁻ X, ENNReal.ofReal (‖F X + K X‖ ^ 2) ∂μ₀ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_strip (r-η))] with X hX
        exact congrArg (fun Y : Plane => ENNReal.ofReal (‖Y‖ ^ 2))
          (truncatedField_eq_add_finiteAnnularField_on_inner v hu hαη hX)
      _ ≤ _ := lintegral_mono' ht le_rfl
  have hAeval : vacuumStripNorm F (r+η) = ENNReal.ofReal (∫ X, ‖F X‖ ^ 2 ∂μ) :=
    (ofReal_integral_sqNorm_eq hFi).symm
  have hBfin := hInside.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hBfin, hAeval.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hCnonneg : 0 ≤ ∫ X, ‖F X + K X‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hAnonneg : 0 ≤ ∫ X, ‖F X‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [show vacuumStripNorm (truncatedField γ E α) (r+η) = _ from hAeval,
    ENNReal.toReal_ofReal hAnonneg]
  exact (ENNReal.toReal_le_of_le_ofReal hCnonneg hInside).trans hRawAux

end

end SineBetaDLR

end
