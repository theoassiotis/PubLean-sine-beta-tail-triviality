module

public import SineBetaDLR.VacuumEnergy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory Set Function
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Local field measurability suffices for the global strip estimates. -/
theorem LocallyLq.aestronglyMeasurable {q : ℝ} {E : Plane → Plane} (hE : LocallyLq q E) :
    AEStronglyMeasurable E (volume : Measure Plane) := by
  have h : ∀ n : ℕ, AEStronglyMeasurable E
      (volume.restrict (Metric.closedBall 0 (n+1 : ℝ))) :=
    fun n => (hE (n+1) (by positivity)).aestronglyMeasurable
  have hU : (⋃ n : ℕ, Metric.closedBall (0 : Plane) (n+1 : ℝ)) = univ := by
    apply Set.eq_univ_of_forall
    intro X
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X‖
    exact mem_iUnion.mpr ⟨n, by simpa only [Metric.mem_closedBall, dist_zero_right, vacuumEnergyBump] using hn.le.trans (by linarith : (n : ℝ) ≤ n+1)⟩
  have hh := AEStronglyMeasurable.iUnion h
  rwa [hU, Measure.restrict_univ] at hh

/-- The derivative of a dilated test acquires the inverse length. -/
theorem fderiv_vacuumEnergyTest {R : ℝ} (_hR : 0 < R) (X : Plane) :
    fderiv ℝ (vacuumEnergyTest R) X =
      R⁻¹ • fderiv ℝ vacuumEnergyBump (R⁻¹ • X) := by
  have hb : Differentiable ℝ (vacuumEnergyBump : Plane → ℝ) :=
    (vacuumEnergyBump.contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) _).differentiable (by simp)
  have hs : HasFDerivAt (fun X : Plane => R⁻¹ • X)
      (R⁻¹ • ContinuousLinearMap.id ℝ Plane) X :=
    (hasFDerivAt_id X).const_smul R⁻¹
  change fderiv ℝ ((vacuumEnergyBump : Plane → ℝ) ∘ (fun X : Plane => R⁻¹ • X)) X = _
  rw [fderiv_comp X (hb _) hs.differentiableAt, hs.fderiv]
  ext Y
  simp

/-- The squared derivative is integrable, before and after scaling. -/
theorem integrable_sq_fderiv_vacuumEnergyTest (R : ℝ) :
    Integrable (fun X : Plane => ‖fderiv ℝ (vacuumEnergyTest R) X‖^2) := by
  by_cases hR : R = 0
  · subst R
    have he : vacuumEnergyTest 0 = fun _ => vacuumEnergyBump 0 := by funext X; simp [vacuumEnergyTest]
    rw [he]
    simp
  · have hc := (vacuumEnergyTest_contDiff R).continuous_fderiv (by norm_num)
    have hcs := (((vacuumEnergyBump.hasCompactSupport.comp_smul (inv_ne_zero hR)).fderiv ℝ).norm.comp_left
      (g := fun x : ℝ => x^2) (by norm_num))
    have hc2 : Continuous (fun X : Plane => ‖fderiv ℝ (vacuumEnergyTest R) X‖^2) := hc.norm.pow 2
    apply hc2.integrable_of_hasCompactSupport
    change HasCompactSupport (fun X : Plane => ‖fderiv ℝ (fun X : Plane => vacuumEnergyBump (R⁻¹ • X)) X‖^2)
    exact hcs

/-- The two-dimensional Dirichlet norm of these scaled tests is invariant. -/
theorem integral_sq_fderiv_vacuumEnergyTest {R : ℝ} (hR : 0 < R) :
    (∫ X : Plane, ‖fderiv ℝ (vacuumEnergyTest R) X‖^2) =
      ∫ X : Plane, ‖fderiv ℝ vacuumEnergyBump X‖^2 := by
  simp_rw [fderiv_vacuumEnergyTest hR, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun X : Plane => ‖fderiv ℝ vacuumEnergyBump X‖^2) hR.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- Outside twice the test scale, its derivative vanishes. -/
theorem fderiv_vacuumEnergyTest_eq_zero {R : ℝ} (hR : 0 < R) {X : Plane}
    (hX : X ∉ strip (2*R)) : fderiv ℝ (vacuumEnergyTest R) X = 0 := by
  rw [fderiv_vacuumEnergyTest hR]
  have hx : R⁻¹ • X ∉ tsupport (vacuumEnergyBump : Plane → ℝ) := by
    rw [vacuumEnergyBump.tsupport_eq]
    intro h
    have hn : ‖R⁻¹ • X‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right, vacuumEnergyBump] using h
    change ‖R⁻¹ • X‖ ≤ 2 at hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hn
    have hcoord : |X 0| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X 0
    apply hX
    change X 0 ∈ Icc (-(2*R)) (2*R)
    apply abs_le.mp
    have : ‖X‖ ≤ 2*R := by nlinarith [inv_pos.mpr hR, inv_mul_cancel₀ hR.ne']
    exact hcoord.trans this
  rw [fderiv_of_notMem_tsupport ℝ hx, smul_zero]

/-- The axis trace of each scaled bump is integrable. -/
theorem integrable_vacuumEnergyTest_axis {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : ℝ => vacuumEnergyTest R (onAxis x)) := by
  have hc : Continuous (fun x : ℝ => vacuumEnergyTest R (onAxis x)) := by
    apply (vacuumEnergyTest_contDiff R).continuous.comp
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
  have hs : support (fun x : ℝ => vacuumEnergyTest R (onAxis x)) ⊆ Icc (-(2*R)) (2*R) := by
    intro x hx
    apply abs_le.mp
    by_contra hh
    have hh' : 2*R ≤ |x| := le_of_not_ge hh
    have hzero : vacuumEnergyTest R (onAxis x) = 0 := by
      apply vacuumEnergyBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), norm_onAxis]
      change 2 ≤ R⁻¹ * |x|
      nlinarith [inv_pos.mpr hR, inv_mul_cancel₀ hR.ne']
    exact hx hzero
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)

/-- Each axis trace carries at least the charge of its central interval. -/
theorem integral_vacuumEnergyTest_axis_lower {R : ℝ} (hR : 0 < R) :
    2*R ≤ ∫ x : ℝ, vacuumEnergyTest R (onAxis x) := by
  have hi := integrable_vacuumEnergyTest_axis hR
  calc
    2*R = ∫ x in Icc (-R) R, (1 : ℝ) := by simp [hR.le]; ring
    _ = ∫ x in Icc (-R) R, vacuumEnergyTest R (onAxis x) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact (vacuumEnergyTest_axis_one hR (abs_le.mpr hx)).symm
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun x => vacuumEnergyTest_nonneg R (onAxis x)))


/-- Cauchy–Schwarz for a continuous-linear-map field paired with a measurable
field, stated with extended nonnegative energies so infinite strips need
no auxiliary integrability assumption. -/
theorem sq_pairing_le_dirichlet_mul_field {S : Set Plane} (_hS : MeasurableSet S)
    {T : Plane → Plane →L[ℝ] ℝ} (hT : AEStronglyMeasurable T (volume : Measure Plane))
    {E : Plane → Plane} (hE : AEStronglyMeasurable E (volume : Measure Plane)) :
    ENNReal.ofReal ((∫ X in S, T X (E X))^2) ≤
      (∫⁻ X in S, ENNReal.ofReal (‖T X‖^2)) *
        (∫⁻ X in S, ENNReal.ofReal (‖E X‖^2)) := by
  let f := fun X : Plane => ENNReal.ofReal ‖T X‖
  let g := fun X : Plane => ENNReal.ofReal ‖E X‖
  have hf : AEMeasurable f (volume.restrict S) := hT.restrict.norm.aemeasurable.ennreal_ofReal
  have hg : AEMeasurable g (volume.restrict S) := hE.restrict.norm.aemeasurable.ennreal_ofReal
  have hp : ENNReal.ofReal |∫ X in S, T X (E X)| ≤ ∫⁻ X in S, f X*g X := by
    calc
      _ ≤ ∫⁻ X in S, ENNReal.ofReal ‖T X (E X)‖ := by
        simpa only [← ofReal_norm, Real.norm_eq_abs] using
          (enorm_integral_le_lintegral_enorm (μ := volume.restrict S) (fun X => T X (E X)))
      _ ≤ _ := lintegral_mono (fun X => by
        dsimp [f, g]
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((T X).le_opNorm (E X)))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff]) hf hg
  have hp2 := pow_le_pow_left' (hp.trans hcs) 2
  have hr (z : ℝ≥0∞) : (z ^ ((1 : ℝ)/2))^2 = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [mul_pow, hr] at hp2
  simp only [ENNReal.rpow_two, f, g] at hp2
  have he (x : ℝ) : (ENNReal.ofReal |x|)^2 = ENNReal.ofReal (x^2) := by
    rw [← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  rw [he] at hp2
  simpa only [← ENNReal.ofReal_pow (norm_nonneg _)] using hp2

/-- The unnormalized strip field energy. -/
def vacuumStripNorm (E : Plane → Plane) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ X in strip R, ENNReal.ofReal (‖E X‖^2)

/-- The fixed finite Dirichlet norm used in the lower bound. -/
def vacuumTestDirichlet : ℝ := ∫ X : Plane, ‖fderiv ℝ vacuumEnergyBump X‖^2

theorem vacuumTestDirichlet_nonneg : 0 ≤ vacuumTestDirichlet := integral_nonneg (fun _ => sq_nonneg _)

/-- A vacuum-compatible field must carry a quadratic amount of energy
inside growing strips. -/
theorem vacuumStripNorm_quadratic_bound {q : ℝ} {E : Plane → Plane}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E)
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((2*Real.pi*R)^2) ≤
      ENNReal.ofReal vacuumTestDirichlet * vacuumStripNorm E R := by
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hS : MeasurableSet (strip R) := measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable
  have htest := vacuumEnergyTest_contDiff r
  have hzero : ∀ X ∉ strip R, fderiv ℝ (vacuumEnergyTest r) X = 0 := by
    intro X hX
    apply fderiv_vacuumEnergyTest_eq_zero hr
    simpa only [r, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hX
  have hpair : (∫ X in strip R, fderiv ℝ (vacuumEnergyTest r) X (E X)) =
      ∫ X, fderiv ℝ (vacuumEnergyTest r) X (E X) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hX => by rw [hzero X hX]; rfl)
  have hcs := sq_pairing_le_dirichlet_mul_field hS
    (htest.continuous_fderiv (by norm_num)).aestronglyMeasurable hL.aestronglyMeasurable
  rw [hpair, hD.vacuum_pairing htest (vacuumEnergyTest_compact hr)] at hcs
  have hcharge := integral_vacuumEnergyTest_axis_lower hr
  have hlow : (2*Real.pi*R)^2 ≤
      (-2*Real.pi*(∫ x : ℝ, vacuumEnergyTest r (onAxis x)))^2 := by
    have hnn : 0 ≤ ∫ x : ℝ, vacuumEnergyTest r (onAxis x) :=
      integral_nonneg (fun x => vacuumEnergyTest_nonneg r (onAxis x))
    have hh : R ≤ ∫ x : ℝ, vacuumEnergyTest r (onAxis x) := by
      dsimp [r] at *
      linarith
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.pi*R) hm 2
    nlinarith only [hs]
  apply (ENNReal.ofReal_le_ofReal hlow).trans (hcs.trans ?_)
  apply mul_le_mul_left
  calc
    (∫⁻ X in strip R, ENNReal.ofReal (‖fderiv ℝ (vacuumEnergyTest r) X‖^2)) ≤
        ∫⁻ X, ENNReal.ofReal (‖fderiv ℝ (vacuumEnergyTest r) X‖^2) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal vacuumTestDirichlet := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_fderiv_vacuumEnergyTest r)
        (ae_of_all _ (fun _ => sq_nonneg _)), integral_sq_fderiv_vacuumEnergyTest hr]
      rfl


/-- A strictly positive coefficient independent of the field and strip. -/
def vacuumCoercivityConstant : ℝ := (2*Real.pi)^2 / (vacuumTestDirichlet+1)

theorem vacuumCoercivityConstant_pos : 0 < vacuumCoercivityConstant :=
  div_pos (sq_pos_of_pos (by positivity)) (by linarith [vacuumTestDirichlet_nonneg])

theorem vacuumStripNorm_lower {q : ℝ} {E : Plane → Plane}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E)
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (vacuumCoercivityConstant*R^2) ≤ vacuumStripNorm E R := by
  by_cases ht : vacuumStripNorm E R = ⊤
  · rw [ht]; exact le_top
  have hb := vacuumStripNorm_quadratic_bound hL hD hR
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hb
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal vacuumTestDirichlet_nonneg] at hreal
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  rw [vacuumCoercivityConstant, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith [vacuumTestDirichlet_nonneg] : 0 < vacuumTestDirichlet+1)]
  nlinarith only [hreal, ENNReal.toReal_nonneg (a := vacuumStripNorm E R)]

/-- The actual renormalized strip energy dominates a positive linear
function of the strip width, for every fixed cutoff. -/
theorem stripEnergy_empty_lower {q : ℝ} {E : Plane → Plane}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E)
    (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    ((vacuumCoercivityConstant/(4*Real.pi)*R + Real.log ε : ℝ) : EReal) ≤
      stripEnergy Configuration.empty E ε R := by
  have hv : 0 < vacuumCoercivityConstant := vacuumCoercivityConstant_pos
  have hc : 0 ≤ (2*R)⁻¹*(2*Real.pi)⁻¹ := by positivity
  have h := mul_le_mul_right (vacuumStripNorm_lower hL hD hR)
    (ENNReal.ofReal ((2*R)⁻¹*(2*Real.pi)⁻¹))
  rw [← ENNReal.ofReal_mul hc] at h
  have he : (2*R)⁻¹*(2*Real.pi)⁻¹*(vacuumCoercivityConstant*R^2) =
      vacuumCoercivityConstant/(4*Real.pi)*R := by field_simp; ring
  rw [he] at h
  have her := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity :
    0 ≤ vacuumCoercivityConstant/(4*Real.pi)*R)] at her
  rw [EReal.coe_add]
  simpa only [stripEnergy, truncatedField_empty, vacuumStripNorm] using
    add_le_add_left her (Real.log ε : EReal)

/-- A compatible vacuum field has infinite strip limsup for every cutoff. -/
theorem tendsto_stripEnergy_empty_top {q : ℝ} {E : Plane → Plane}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E) (ε : ℝ) :
    Tendsto (stripEnergy Configuration.empty E ε) atTop (𝓝 ⊤) := by
  have hv : 0 < vacuumCoercivityConstant := vacuumCoercivityConstant_pos
  have hc : 0 < vacuumCoercivityConstant/(4*Real.pi) := by positivity
  have ht : Tendsto (fun R : ℝ => ((vacuumCoercivityConstant/(4*Real.pi)*R + Real.log ε : ℝ) : EReal))
      atTop (𝓝 ⊤) := EReal.tendsto_coe_nhds_top_iff.mpr
    (tendsto_atTop_add_const_right _ (Real.log ε) (tendsto_id.const_mul_atTop hc))
  apply tendsto_nhds_top_mono ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact stripEnergy_empty_lower hL hD ε hR

theorem cutoffEnergy_empty_eq_top {q : ℝ} {E : Plane → Plane}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E) (ε : ℝ) :
    cutoffEnergy Configuration.empty E ε = ⊤ :=
  (tendsto_stripEnergy_empty_top hL hD ε).limsup_eq

/-- Every admissible limiting vacuum field energy is `+∞`. -/
theorem IsFieldEnergy.empty_eq_top {q : ℝ} {E : Plane → Plane} {e : EReal}
    (hL : LocallyLq q E) (hD : DivergenceCompatible Configuration.empty E)
    (he : IsFieldEnergy Configuration.empty E e) : e = ⊤ := by
  have hconst : cutoffEnergy Configuration.empty E = fun _ => (⊤ : EReal) :=
    funext (cutoffEnergy_empty_eq_top hL hD)
  rw [IsFieldEnergy, hconst] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

                                                                                
theorem pointEnergy_empty_eq_top (q : ℝ) : pointEnergy q Configuration.empty = ⊤ := by
  apply sInf_eq_top.mpr
  intro e he
  obtain ⟨E, hL, hD, hEnergy⟩ := he
  exact hEnergy.empty_eq_top hL hD

/-- The vacuum process has infinite energy, without assuming an
energy-to-discrepancy or energy-to-intensity implication. -/
theorem processEnergy_vacuum_eq_top (q : ℝ) : processEnergy q vacuumProcess = ⊤ := by
  have hae : ∀ᵐ γ ∂(vacuumProcess : Measure Configuration), γ = Configuration.empty := by
    apply ae_iff.mpr
    change Measure.dirac Configuration.empty {γ | γ = Configuration.empty}ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_eq_empty.compl]
    simp
  have hpoint : pointEnergy q =ᵐ[(vacuumProcess : Measure Configuration)] (fun _ => (⊤ : EReal)) :=
    hae.mono (fun γ hγ => by rw [hγ, pointEnergy_empty_eq_top])
  unfold processEnergy
  rw [lintegral_congr_ae (hpoint.mono (fun _ h => congrArg EReal.toENNReal h)),
    lintegral_congr_ae (hpoint.mono (fun _ h => congrArg (fun x : EReal => (-x).toENNReal) h))]
  simp

end
end SineBetaDLR
end
