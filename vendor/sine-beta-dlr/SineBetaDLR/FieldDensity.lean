module

public import SineBetaDLR.VacuumEnergyCoercivity
public import SineBetaDLR.SmearedDivergence
public import SineBetaDLR.EnergyStrip
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter MeasureTheory Set Function
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The deterministic symmetric counting density, with the usual real
zero-denominator convention at radius zero. -/
def symmetricCountDensity (γ : Configuration) (R : ℝ) : ℝ :=
  (γ.count (Icc (-R) R) : ℝ)/(2*R)

/-- A square-root discrepancy is negligible after division by length. -/
theorem tendsto_normalized_of_eventually_sq_le_linear {p : ℝ → ℝ} {K : ℝ}
    (_hK : 0 ≤ K) (hp : ∀ᶠ R : ℝ in atTop, (p R)^2 ≤ K*R) :
    Tendsto (fun R : ℝ => p R/R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (K/ε^2)] with R hpR hR hRε
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR]
  apply (div_lt_iff₀ hR).mpr
  have hsmall : K < R*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hRε
  have hsq : |p R|^2 < (ε*R)^2 := by
    rw [sq_abs]
    nlinarith [mul_pos (show 0 < R by exact hR) (show 0 < R*ε^2-K by linarith)]
  exact (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hε.le hR.le)).mp hsq

/-- Asymptotic normalized linear growth is stable under a positive affine
change of the radius. -/
theorem tendsto_affine_normalized {A : ℝ → ℝ} {b c d : ℝ}
    (hA : Tendsto (fun R : ℝ => A R/R) atTop (𝓝 b)) (hc : 0 < c) :
    Tendsto (fun R : ℝ => A (c*R+d)/R) atTop (𝓝 (b*c)) := by
  have harg : Tendsto (fun R : ℝ => c*R+d) atTop atTop :=
    tendsto_atTop_add_const_right _ d (tendsto_id.const_mul_atTop hc)
  have hratio : Tendsto (fun R : ℝ => (c*R+d)/R) atTop (𝓝 c) := by
    have hd : Tendsto (fun R : ℝ => d/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    have h : Tendsto (fun R : ℝ => c+d/R) atTop (𝓝 c) := by simpa using tendsto_const_nhds.add hd
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
    field_simp
  apply ((hA.comp harg).mul hratio).congr'
  filter_upwards [harg.eventually (eventually_gt_atTop (0 : ℝ))] with R hR
  dsimp
  field_simp [ne_of_gt hR]

/-- Pure counting squeeze. A family of smeared counts supported between an
inner and a slightly enlarged outer radius, with the correct linear mass,
forces density one. -/
theorem tendsto_density_of_smeared_counts {N : ℝ → ℝ} {ε : ℝ}
    (hfamily : ∀ k : ℝ, 1 < k → ∃ A : ℝ → ℝ, ∃ b : ℝ,
      2 ≤ b ∧ b ≤ 2*k ∧ Tendsto (fun R : ℝ => A R/R) atTop (𝓝 b) ∧
        (∀ᶠ R : ℝ in atTop, N (R-ε) ≤ A R ∧ A R ≤ N (k*R+ε))) :
    Tendsto (fun R : ℝ => N R/(2*R)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k, hk, hak⟩ : ∃ k : ℝ, 1 < k ∧ a < 1/k := by
      by_cases ha0 : a ≤ 0
      · exact ⟨2, by norm_num, by linarith⟩
      · have ha0' : 0 < a := lt_of_not_ge ha0
        obtain ⟨k, hk1, hka⟩ := exists_between ((one_lt_inv₀ ha0').mpr ha)
        refine ⟨k, hk1, ?_⟩
        apply (lt_div_iff₀ (by linarith : 0 < k)).mpr
        have hh : k < 1/a := by simpa only [one_div] using hka
        have hmul := (lt_div_iff₀ ha0').mp hh
        nlinarith
    obtain ⟨A,b,hb,hbk,hA,hN⟩ := hfamily k hk
    have ht := (tendsto_affine_normalized hA (inv_pos.mpr (by linarith : 0 < k))
      (d := -ε/k)).div_const 2
    have hlimit : a < b*k⁻¹/2 := by
      apply hak.trans_le
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [one_div, mul_comm b]
      exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by linarith))
    have he := ht.eventually (eventually_gt_nhds hlimit)
    filter_upwards [he, (tendsto_atTop_add_const_right _ (-ε/k)
      (tendsto_id.const_mul_atTop (inv_pos.mpr (by linarith : 0 < k)))).eventually hN,
      eventually_gt_atTop (0 : ℝ)] with R hR hNR hRpos
    apply hR.trans_le
    have heq : k*(k⁻¹*R+ -ε/k)+ε = R := by field_simp; ring
    simp only [id_eq] at hNR
    rw [heq] at hNR
    have hn := div_le_div_of_nonneg_right hNR.2 (by positivity : 0 ≤ 2*R)
    simpa only [div_div, mul_comm] using hn
  · intro a ha
    let k := (1+a)/2
    have hk : 1 < k := by dsimp [k]; linarith
    obtain ⟨A,b,hb,hbk,hA,hN⟩ := hfamily k hk
    have ht := (tendsto_affine_normalized hA (by norm_num : (0 : ℝ) < 1) (d := ε)).div_const 2
    have hlimit : b*1/2 < a := by dsimp [k] at hbk; linarith
    have he := ht.eventually (eventually_lt_nhds hlimit)
    filter_upwards [he, (tendsto_atTop_add_const_right _ ε tendsto_id).eventually hN,
      eventually_gt_atTop (0 : ℝ)] with R hR hNR hRpos
    apply lt_of_le_of_lt _ hR
    have hn := div_le_div_of_nonneg_right hNR.1 (by positivity : 0 ≤ 2*R)
    simpa only [one_mul, mul_one, add_sub_cancel_right, div_div, id_eq, mul_comm] using hn


/-- A radial cutoff with inner radius one and arbitrary outer radius `k>1`. -/
def densityBump (k : ℝ) (hk : 1 < k) : ContDiffBump (0 : Plane) := ⟨1,k,zero_lt_one,hk⟩

def densityTest (k : ℝ) (hk : 1 < k) (R : ℝ) (X : Plane) : ℝ := densityBump k hk (R⁻¹ • X)

theorem densityTest_contDiff (k : ℝ) (hk : 1 < k) (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (densityTest k hk R) :=
  (densityBump k hk).contDiff.comp (contDiff_const_smul R⁻¹)

theorem densityTest_compact (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (densityTest k hk R) :=
  (densityBump k hk).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

theorem fderiv_densityTest (k : ℝ) (hk : 1 < k) (R : ℝ) (X : Plane) :
    fderiv ℝ (densityTest k hk R) X = R⁻¹ • fderiv ℝ (densityBump k hk) (R⁻¹ • X) := by
  have hb : Differentiable ℝ (densityBump k hk : Plane → ℝ) :=
    ((densityBump k hk).contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) _).differentiable (by simp)
  have hs : HasFDerivAt (fun X : Plane => R⁻¹ • X) (R⁻¹ • ContinuousLinearMap.id ℝ Plane) X :=
    (hasFDerivAt_id X).const_smul R⁻¹
  change fderiv ℝ ((densityBump k hk : Plane → ℝ) ∘ (fun X : Plane => R⁻¹ • X)) X = _
  rw [fderiv_comp X (hb _) hs.differentiableAt, hs.fderiv]
  ext Y
  simp

theorem integrable_sq_fderiv_densityTest (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R) :
    Integrable (fun X : Plane => ‖fderiv ℝ (densityTest k hk R) X‖^2) := by
  have hc := (densityTest_contDiff k hk R).continuous_fderiv (by simp)
  have hcs := ((densityTest_compact k hk hR).fderiv ℝ).norm.comp_left
    (g := fun x : ℝ => x^2) (by norm_num)
  have hc2 : Continuous (fun X : Plane => ‖fderiv ℝ (densityTest k hk R) X‖^2) := hc.norm.pow 2
  exact hc2.integrable_of_hasCompactSupport hcs

theorem integral_sq_fderiv_densityTest (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R) :
    (∫ X : Plane, ‖fderiv ℝ (densityTest k hk R) X‖^2) =
      ∫ X : Plane, ‖fderiv ℝ (densityBump k hk) X‖^2 := by
  simp_rw [fderiv_densityTest, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun X : Plane => ‖fderiv ℝ (densityBump k hk) X‖^2) hR.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

theorem fderiv_densityTest_eq_zero (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R)
    {X : Plane} (hX : X ∉ strip (k*R)) : fderiv ℝ (densityTest k hk R) X = 0 := by
  rw [fderiv_densityTest]
  have hx : R⁻¹ • X ∉ tsupport (densityBump k hk : Plane → ℝ) := by
    rw [(densityBump k hk).tsupport_eq]
    intro h
    have hn : ‖R⁻¹ • X‖ ≤ k := by simpa only [Metric.mem_closedBall, dist_zero_right, densityBump] using h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hn
    apply hX
    apply abs_le.mp
    have hcoord : |X 0| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X 0
    have : ‖X‖ ≤ k*R := by nlinarith [inv_pos.mpr hR, inv_mul_cancel₀ hR.ne']
    exact hcoord.trans this
  rw [fderiv_of_notMem_tsupport ℝ hx, smul_zero]

private theorem smul_onAxis (a x : ℝ) : a • onAxis x = onAxis (a*x) := by
  ext i
  fin_cases i <;> simp [onAxis]

/-- The exact linear background charge of a scaled bump. -/
theorem integral_densityTest_axis (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ, densityTest k hk R (onAxis x)) =
      R * ∫ x : ℝ, densityBump k hk (onAxis x) := by
  simp only [densityTest, smul_onAxis]
  have he := Measure.integral_comp_inv_mul_left (fun x : ℝ => densityBump k hk (onAxis x)) R
  simpa only [abs_of_pos hR, smul_eq_mul] using he

/-- Background charge bounds at unit scale. -/
theorem integral_densityBump_axis_bounds (k : ℝ) (hk : 1 < k) :
    2 ≤ (∫ x : ℝ, densityBump k hk (onAxis x)) ∧
      (∫ x : ℝ, densityBump k hk (onAxis x)) ≤ 2*k := by
  let b := densityBump k hk
  have hi : Integrable (fun x : ℝ => b (onAxis x)) :=
    integrable_backgroundTest b.continuous b.hasCompactSupport
  have hcore (x : ℝ) (hx : x ∈ Icc (-1) 1) : b (onAxis x) = 1 := by
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_onAxis, b, densityBump] using abs_le.mpr hx
  have hout (x : ℝ) (hx : x ∉ Icc (-k) k) : b (onAxis x) = 0 := by
    apply b.zero_of_le_dist
    simpa only [dist_zero_right, norm_onAxis, b, densityBump] using (le_of_lt (lt_of_not_ge (fun h => hx (abs_le.mp h))))
  constructor
  · calc
      2 = ∫ x in Icc (-1 : ℝ) 1, (1 : ℝ) := by norm_num
      _ = ∫ x in Icc (-1 : ℝ) 1, b (onAxis x) := setIntegral_congr_fun measurableSet_Icc (fun x hx => (hcore x hx).symm)
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun x => b.nonneg))
  · calc
      _ = ∫ x in Icc (-k) k, b (onAxis x) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
      _ ≤ ∫ x in Icc (-k) k, (1 : ℝ) :=
        setIntegral_mono hi.integrableOn (integrableOn_const (by simp [Real.volume_Icc])) (fun _ => b.le_one)
      _ = 2*k := by simp [show 0 ≤ k by linarith]; ring


/-- A fixed-cutoff strip energy bound makes the scaled divergence pairing
negligible compared with the radius. -/
theorem densityTest_pairing_sublinear {F : Plane → Plane}
    (hF : AEStronglyMeasurable F (volume : Measure Plane)) {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ᶠ R : ℝ in atTop, vacuumStripNorm F R ≤ ENNReal.ofReal (C*R))
    (k : ℝ) (hk : 1 < k) :
    Tendsto (fun R : ℝ => (∫ X, fderiv ℝ (densityTest k hk R) X (F X))/R)
      atTop (𝓝 0) := by
  let G := ∫ X : Plane, ‖fderiv ℝ (densityBump k hk) X‖^2
  have hG : 0 ≤ G := integral_nonneg (fun _ => sq_nonneg _)
  have hk0 : 0 < k := by linarith
  apply tendsto_normalized_of_eventually_sq_le_linear (show 0 ≤ G*C*k by positivity)
  have he := (tendsto_id.const_mul_atTop hk0).eventually henergy
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with R hER hR
  have hS : MeasurableSet (strip (k*R)) := measurableSet_Icc.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable
  have htest := densityTest_contDiff k hk R
  have hcs := sq_pairing_le_dirichlet_mul_field hS
    (htest.continuous_fderiv (by simp)).aestronglyMeasurable hF
  have hp : (∫ X in strip (k*R), fderiv ℝ (densityTest k hk R) X (F X)) =
      ∫ X, fderiv ℝ (densityTest k hk R) X (F X) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hX => by
      rw [fderiv_densityTest_eq_zero k hk hR hX]; rfl)
  rw [hp] at hcs
  have hgrad : (∫⁻ X in strip (k*R), ENNReal.ofReal (‖fderiv ℝ (densityTest k hk R) X‖^2)) ≤
      ENNReal.ofReal G := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (‖fderiv ℝ (densityTest k hk R) X‖^2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_fderiv_densityTest k hk hR)
          (ae_of_all _ (fun _ => sq_nonneg _)), integral_sq_fderiv_densityTest k hk hR]
  simp only [id_eq] at hER
  have hh := hcs.trans (mul_le_mul hgrad hER zero_le zero_le)
  rw [← ENNReal.ofReal_mul hG] at hh
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (by positivity : 0 ≤ G*(C*(k*R)))] at hreal
  simpa only [id_eq, mul_assoc] using hreal

/-- The analytic pairing estimate gives the required linear smeared mass
as soon as the fixed-cutoff weak divergence identity is supplied. -/
theorem densityTest_charge_linear {F : Plane → Plane}
    (hF : AEStronglyMeasurable F (volume : Measure Plane)) {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ᶠ R : ℝ in atTop, vacuumStripNorm F R ≤ ENNReal.ofReal (C*R))
    (k : ℝ) (hk : 1 < k) (A : ℝ → ℝ)
    (hpair : ∀ R : ℝ, 0 < R →
      (∫ X, fderiv ℝ (densityTest k hk R) X (F X)) =
        2*Real.pi*(A R - ∫ x : ℝ, densityTest k hk R (onAxis x))) :
    Tendsto (fun R : ℝ => A R/R) atTop
      (𝓝 (∫ x : ℝ, densityBump k hk (onAxis x))) := by
  have ht := ((densityTest_pairing_sublinear hF hC henergy k hk).div_const (2*Real.pi)).add_const
    (∫ x : ℝ, densityBump k hk (onAxis x))
  simp only [zero_div, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [hpair R hR, integral_densityTest_axis k hk hR]
  field_simp
  ring


private theorem integrable_circle_densityTest (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R)
    (ε x : ℝ) : Integrable (fun X : Plane => densityTest k hk R (X+onAxis x)) (truncationCircleMeasure ε) :=
  ((densityTest_contDiff k hk R).continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
    ((densityTest_compact k hk hR).comp_homeomorph (Homeomorph.addRight (onAxis x)))

/-- The circle-smeared radial test remains between zero and one. -/
theorem smeared_densityTest_bounds (k : ℝ) (hk : 1 < k) {R : ℝ} (hR : 0 < R)
    (ε x : ℝ) : 0 ≤ smearedChargeTest ε (densityTest k hk R) x ∧
      smearedChargeTest ε (densityTest k hk R) x ≤ 1 := by
  have hm : Measurable (fun X : Plane => densityTest k hk R (X+onAxis x)) :=
    ((densityTest_contDiff k hk R).continuous.comp (continuous_id.add continuous_const)).measurable
  rw [smearedChargeTest, ← integral_truncationCircleMeasure ε _ hm]
  constructor
  · exact integral_nonneg (fun X => (densityBump k hk).nonneg)
  · have h := integral_mono (integrable_circle_densityTest k hk hR ε x)
      (integrable_const (μ := truncationCircleMeasure ε) (1 : ℝ)) (fun X => (densityBump k hk).le_one)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

/-- Every particle whose complete cutoff circle lies in the inner disk
contributes exactly one. -/
theorem smeared_densityTest_eq_one (k : ℝ) (hk : 1 < k) {R ε x : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hx : |x| ≤ R-ε) :
    smearedChargeTest ε (densityTest k hk R) x = 1 := by
  have hm : Measurable (fun X : Plane => densityTest k hk R (X+onAxis x)) :=
    ((densityTest_contDiff k hk R).continuous.comp (continuous_id.add continuous_const)).measurable
  rw [smearedChargeTest, ← integral_truncationCircleMeasure ε _ hm]
  calc
    _ = ∫ _ : Plane, (1 : ℝ) ∂truncationCircleMeasure ε := by
      apply integral_congr_ae
      filter_upwards [ae_truncationCircleMeasure_norm ε] with X hX
      apply (densityBump k hk).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]
      change R⁻¹*‖X+onAxis x‖ ≤ 1
      have hn : ‖X+onAxis x‖ ≤ R := by
        have ht := norm_add_le X (onAxis x)
        rw [hX, abs_of_pos hε, norm_onAxis] at ht
        linarith
      exact (inv_mul_le_one₀ hR).mpr hn
    _ = 1 := by simp

/-- Particles outside the expanded outer disk contribute zero. Endpoints
are included, so atoms at the cutoff thresholds cause no exception. -/
theorem smeared_densityTest_eq_zero (k : ℝ) (hk : 1 < k) {R ε x : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hx : k*R+ε ≤ |x|) :
    smearedChargeTest ε (densityTest k hk R) x = 0 := by
  have hm : Measurable (fun X : Plane => densityTest k hk R (X+onAxis x)) :=
    ((densityTest_contDiff k hk R).continuous.comp (continuous_id.add continuous_const)).measurable
  rw [smearedChargeTest, ← integral_truncationCircleMeasure ε _ hm]
  calc
    _ = ∫ _ : Plane, (0 : ℝ) ∂truncationCircleMeasure ε := by
      apply integral_congr_ae
      filter_upwards [ae_truncationCircleMeasure_norm ε] with X hX
      apply (densityBump k hk).zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      change k ≤ R⁻¹*‖X+onAxis x‖
      have hn : k*R ≤ ‖X+onAxis x‖ := by
        have ht := norm_le_norm_add_norm_sub (X+onAxis x) (onAxis x)
        rw [norm_onAxis, add_sub_cancel_right, hX, abs_of_pos hε] at ht
        linarith
      nlinarith [inv_pos.mpr hR, inv_mul_cancel₀ hR.ne']
    _ = 0 := by simp

private theorem integrable_smeared_densityTest (γ : Configuration)
    (k : ℝ) (hk : 1 < k) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Integrable (smearedChargeTest ε (densityTest k hk R)) γ.measure := by
  have hs : support (smearedChargeTest ε (densityTest k hk R)) ⊆ Icc (-(k*R+ε)) (k*R+ε) := by
    intro x hx
    by_contra hn
    apply hx
    exact smeared_densityTest_eq_zero k hk hR hε
      (le_of_lt (lt_of_not_ge (fun h => hn (abs_le.mp h))))
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (γ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _)
      (smearedChargeTest ε (densityTest k hk R)))

/-- The smoothed mass is bracketed by the exact interval counts. -/
theorem integral_smeared_densityTest_count_bounds (γ : Configuration)
    (k : ℝ) (hk : 1 < k) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    (γ.count (Icc (-(R-ε)) (R-ε)) : ℝ) ≤
        (∫ x, smearedChargeTest ε (densityTest k hk R) x ∂γ.measure) ∧
      (∫ x, smearedChargeTest ε (densityTest k hk R) x ∂γ.measure) ≤
        (γ.count (Icc (-(k*R+ε)) (k*R+ε)) : ℝ) := by
  let f := smearedChargeTest ε (densityTest k hk R)
  have hi : Integrable f γ.measure := integrable_smeared_densityTest γ k hk hR hε
  have hcount (a : ℝ) : (∫ x in Icc (-a) a, (1 : ℝ) ∂γ.measure) = (γ.count (Icc (-a) a) : ℝ) := by
    rw [setIntegral_const, measureReal_def, γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp
  have hout (x : ℝ) (hx : x ∉ Icc (-(k*R+ε)) (k*R+ε)) : f x = 0 := by
    apply smeared_densityTest_eq_zero k hk hR hε
    exact le_of_lt (lt_of_not_ge (fun h => hx (abs_le.mp h)))
  constructor
  · calc
      _ = ∫ x in Icc (-(R-ε)) (R-ε), (1 : ℝ) ∂γ.measure := (hcount _).symm
      _ = ∫ x in Icc (-(R-ε)) (R-ε), f x ∂γ.measure := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact (smeared_densityTest_eq_one k hk hR hε (abs_le.mpr hx)).symm
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun x => (smeared_densityTest_bounds k hk hR ε x).1))
  · calc
      _ = ∫ x in Icc (-(k*R+ε)) (k*R+ε), f x ∂γ.measure :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
      _ ≤ ∫ x in Icc (-(k*R+ε)) (k*R+ε), (1 : ℝ) ∂γ.measure := by
        apply setIntegral_mono hi.integrableOn
          (integrableOn_const (γ.measure_ne_top_of_bounded measurableSet_Icc (Metric.isBounded_Icc _ _)))
        exact fun x => (smeared_densityTest_bounds k hk hR ε x).2
      _ = _ := hcount _

/-- Deterministic density one from a fixed circle cutoff and a linear strip
L² bound. This is the finite-cutoff analytic step of Lemma 9.1. -/
theorem SmearedDivergenceCompatible.tendsto_symmetricCountDensity
    {ε : ℝ} (hε : 0 < ε) {γ : Configuration} {F : Plane → Plane}
    (hD : SmearedDivergenceCompatible ε γ F)
    (hF : AEStronglyMeasurable F (volume : Measure Plane))
    {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ᶠ R : ℝ in atTop, vacuumStripNorm F R ≤ ENNReal.ofReal (C*R)) :
    Tendsto (symmetricCountDensity γ) atTop (𝓝 1) := by
  apply tendsto_density_of_smeared_counts (ε := ε)
  intro k hk
  let A := fun R : ℝ => ∫ x, smearedChargeTest ε (densityTest k hk R) x ∂γ.measure
  let b := ∫ x : ℝ, densityBump k hk (onAxis x)
  have hb := integral_densityBump_axis_bounds k hk
  refine ⟨A,b,hb.1,hb.2,?_,?_⟩
  · apply densityTest_charge_linear hF hC henergy k hk A
    intro R hR
    exact hD _ (densityTest_contDiff k hk R) (densityTest_compact k hk hR)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact integral_smeared_densityTest_count_bounds γ k hk hR hε


/-- A finite fixed cutoff energy implies density one for an admissible
original field. -/
theorem tendsto_symmetricCountDensity_of_cutoffEnergy_lt_top
    {q ε : ℝ} {γ : Configuration} {E : Plane → Plane}
    (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε)
    (hL : LocallyLq q E) (hD : DivergenceCompatible γ E)
    (hfinite : cutoffEnergy γ E ε < ⊤) :
    Tendsto (symmetricCountDensity γ) atTop (𝓝 1) := by
  obtain ⟨C,hC,hbound⟩ := eventually_truncatedField_stripNorm_le hfinite
  exact (hD.truncated hL hq hq₂ hε).tendsto_symmetricCountDensity hε
    (hL.truncatedField (zero_lt_one.trans_le hq) hq₂).aestronglyMeasurable hC hbound

/-- Lemma 9.1: finite point energy forces deterministic density one. The
witness comes directly from the energy infimum, including a possible
negative infinite infimum. -/
theorem tendsto_symmetricCountDensity_of_pointEnergy_lt_top
    {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) {γ : Configuration}
    (hfinite : pointEnergy q γ < ⊤) :
    Tendsto (symmetricCountDensity γ) atTop (𝓝 1) := by
  obtain ⟨E,e,hL,hD,hField,he⟩ := (pointEnergy_lt_iff q γ ⊤).mp hfinite
  obtain ⟨ε,hε,-,hcutoff⟩ := hField.exists_cutoff_lt_top he
  exact tendsto_symmetricCountDensity_of_cutoffEnergy_lt_top hq hq₂ hε hL hD hcutoff

/-- Equivalent measure-valued form of deterministic density one. -/
theorem tendsto_symmetricMeasureDensity_of_pointEnergy_lt_top
    {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) {γ : Configuration}
    (hfinite : pointEnergy q γ < ⊤) :
    Tendsto (fun R : ℝ => (γ.measure (Icc (-R) R)).toReal/(2*R)) atTop (𝓝 1) := by
  have he : (fun R : ℝ => (γ.measure (Icc (-R) R)).toReal/(2*R)) = symmetricCountDensity γ := by
    funext R
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp [symmetricCountDensity]
  rw [he]
  exact tendsto_symmetricCountDensity_of_pointEnergy_lt_top hq hq₂ hfinite

end
end SineBetaDLR
end
