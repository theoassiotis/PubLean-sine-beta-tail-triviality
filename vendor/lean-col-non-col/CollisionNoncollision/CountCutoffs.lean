module

public import CollisionNoncollision.CriticalDerivativeBound
public import CollisionNoncollision.SectorLimits
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Smooth cutoffs of large local particle counts. The pointwise square-field
bound makes no moment or intensity assumption on the reference law. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Function
open scoped Classical ContDiff ENNReal NNReal Topology

noncomputable section

def countCylinder (φ Φ : ℝ → ℝ) (θ : Configuration) : ℝ :=
  Φ (∫ x, φ x ∂θ.measure)

theorem continuous_countCylinder {φ Φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hΦ : Continuous Φ) : Continuous (countCylinder φ Φ) :=
  hΦ.comp (SineBetaDLR.Configuration.continuous_integral_test φ hφ hc)

private theorem countStatistic_add_tuple {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (η : Configuration) {n : ℕ} (x : Tuple n) :
    (∫ t, φ t ∂(η.add (SineBetaDLR.Configuration.ofTuple x)).measure) =
      (∫ t, φ t ∂η.measure) + ∑ i, φ (x i) := by
  change (∫ t, φ t ∂(η.measure + (SineBetaDLR.Configuration.ofTuple x).measure)) = _
  rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
    (hφ.integrable_of_hasCompactSupport hc), SineBetaDLR.Configuration.integral_ofTuple]

theorem countCylinder_localSmooth {φ Φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ t, Φ t ∈ Icc (0 : ℝ) 1) : IsLocalSmooth (countCylinder φ Φ) := by
  refine ⟨?_, ⟨1, fun θ => (abs_of_nonneg (hΦb _).1).trans_le (hΦb _).2⟩, ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
    let r := max 1 (C + 1)
    have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    have hs : support φ ⊆ window r := by
      intro x hx
      have hh : |x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x (subset_tsupport _ hx)
      apply abs_lt.mp
      exact hh.trans_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hres : @Measurable Configuration Configuration
        (MeasurableSpace.comap (interior r) inferInstance) inferInstance (interior r) :=
      measurable_iff_comap_le.mpr le_rfl
    have he : countCylinder φ Φ = countCylinder φ Φ ∘ interior r := by
      funext θ
      unfold countCylinder
      congr 1
      change (∫ x, φ x ∂θ.measure) = ∫ x in window r, φ x ∂θ.measure
      rw [← integral_indicator (measurableSet_window r), Set.indicator_eq_self.mpr hs]
    exact ⟨r, hr, he ▸ (continuous_countCylinder hφ.continuous hc hΦ.continuous).measurable.comp hres⟩
  · intro r _ η n
    have he : sectorRep r η (countCylinder φ Φ) (n := n) =
        fun x => Φ ((∫ t, φ t ∂(exterior r η).measure) + ∑ i, φ (x i)) := by
      funext x
      exact congrArg Φ (countStatistic_add_tuple hφ.continuous hc (exterior r η) x)
    rw [he]
    apply ContDiff.contDiffOn
    apply hΦ.comp
    apply ContDiff.add contDiff_const
    exact ContDiff.sum fun i _ => hφ.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

private theorem fderiv_countSum_single {n : ℕ} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (C : ℝ) (x : Tuple n) (i : Fin n) :
    fderiv ℝ (fun y : Tuple n => C + ∑ j, φ (y j)) x (Pi.single i 1) = deriv φ (x i) := by
  rw [fderiv_const_add, fderiv_fun_sum (A := fun j (y : Tuple n) => φ (y j))
    (fun j _ => (hφ (x j)).comp x (differentiable_apply j x))]
  simp only [sum_apply]
  have he (j : Fin n) : fderiv ℝ (fun y : Tuple n => φ (y j)) x (Pi.single i 1) =
      deriv φ (x j) * ((Pi.single i (1 : ℝ) : Tuple n) j) := by
    change fderiv ℝ (φ ∘ (fun y : Tuple n => y j)) x (Pi.single i 1) = _
    rw [fderiv_comp x (hφ _) (differentiable_apply j x)]
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, (hasFDerivAt_apply j x).fderiv]
    rfl
  simp_rw [he]
  simp [Pi.single_apply]

private theorem fderiv_countCylinder_single {φ Φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hΦ : ContDiff ℝ ∞ Φ)
    (r : ℝ) (η : Configuration) {n : ℕ} (x : Tuple n) (i : Fin n) :
    fderiv ℝ (sectorRep r η (countCylinder φ Φ)) x (Pi.single i 1) =
      deriv Φ ((∫ t, φ t ∂(exterior r η).measure) + ∑ j, φ (x j)) * deriv φ (x i) := by
  have he : sectorRep r η (countCylinder φ Φ) (n := n) =
      fun y => Φ ((∫ t, φ t ∂(exterior r η).measure) + ∑ j, φ (y j)) := by
    funext y
    exact congrArg Φ (countStatistic_add_tuple hφ.continuous hc (exterior r η) y)
  rw [he]
  have hd : DifferentiableAt ℝ (fun y : Tuple n =>
      (∫ t, φ t ∂(exterior r η).measure) + ∑ j, φ (y j)) x :=
    (contDiff_const.add (ContDiff.sum fun j _ => hφ.comp
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) j))).differentiable (by simp) x
  change (fderiv ℝ (Φ ∘ (fun y : Tuple n =>
    (∫ t, φ t ∂(exterior r η).measure) + ∑ j, φ (y j))) x) (Pi.single i 1) = _
  rw [fderiv_comp x (hΦ.differentiable (by simp) _) hd, ContinuousLinearMap.comp_apply,
    fderiv_eq_deriv_mul, fderiv_countSum_single (hφ.differentiable (by simp))]

private theorem windowSquare_countCylinder_le {φ Φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hΦ : ContDiff ℝ ∞ Φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ x, deriv φ x ^ 2 ≤ C * φ x) (r : ℝ) (θ : Configuration) :
    windowSquare r (countCylinder φ Φ) θ ≤ ENNReal.ofReal
      (1 / 2 * deriv Φ (∫ t, φ t ∂θ.measure) ^ 2 * C * (∫ t, φ t ∂θ.measure)) := by
  let x := windowCoordinates r θ
  have hx := (windowCoordinates_spec r θ).1
  have hval : (∫ t, φ t ∂(exterior r θ).measure) + ∑ j, φ (x j) =
      ∫ t, φ t ∂θ.measure := by
    rw [← countStatistic_add_tuple hφ.continuous hc, hx, exterior_add_interior]
  have hsum : ∑ j, deriv φ (x j) ^ 2 ≤ C * (∫ t, φ t ∂θ.measure) := by
    calc
      _ ≤ ∑ j, C * φ (x j) := Finset.sum_le_sum fun j _ => hD _
      _ = C * ∑ j, φ (x j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [← hval]
        exact le_add_of_nonneg_left (integral_nonneg hφ0)) hC
  unfold windowSquare
  change ENNReal.ofReal (1 / 2 * ∑ i, (fderiv ℝ (sectorRep r θ (countCylinder φ Φ)) x
    (Pi.single i 1)) ^ 2) ≤ _
  simp_rw [fderiv_countCylinder_single hφ hc hΦ]
  rw [hval]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (deriv Φ (∫ t, φ t ∂θ.measure)))]

def countPlateau (L t : ℝ) : ℝ := Real.smoothTransition (t / L - 1)

theorem contDiff_countPlateau (L : ℝ) : ContDiff ℝ ∞ (countPlateau L) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const L).sub contDiff_const)

theorem countPlateau_mem_Icc (L t : ℝ) : countPlateau L t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem countPlateau_zero {L t : ℝ} (hL : 0 < L) (ht : t ≤ L) : countPlateau L t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos]; exact (div_le_one hL).mpr ht)

theorem countPlateau_one {L t : ℝ} (hL : 0 < L) (ht : 2 * L ≤ t) : countPlateau L t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have hh : 2 ≤ t / L := (le_div_iff₀ hL).mpr (by linarith)
    linarith)

private theorem deriv_countPlateau (L t : ℝ) :
    deriv (countPlateau L) t = deriv Real.smoothTransition (t / L - 1) / L := by
  have hh := (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) (t / L - 1)).hasDerivAt.comp t
    (((hasDerivAt_id t).div_const L).sub_const 1)
  change deriv (Real.smoothTransition ∘ (fun s : ℝ => s / L - 1)) t = _
  simpa only [one_div, mul_one, one_mul, id_eq, div_eq_mul_inv] using hh.deriv

private theorem deriv_countPlateau_eq_zero {L t : ℝ} (hL : 0 < L) (ht : 2 * L < t) :
    deriv (countPlateau L) t = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact countPlateau_one hL hs.le

/-- The cutoff's square field is uniformly small, independently of all
particle counts and of the reference law. -/
theorem squareField_countPlateau_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) {C M L : ℝ}
    (hC : 0 ≤ C) (hD : ∀ x, deriv φ x ^ 2 ≤ C * φ x)
    (_hM : 0 ≤ M) (hMb : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hL : 0 < L) (θ : Configuration) :
    squareField (countCylinder φ (countPlateau L)) θ ≤ ENNReal.ofReal (C * M ^ 2 / L) := by
  unfold squareField
  apply iSup_le
  intro n
  have hb := windowSquare_countCylinder_le hφ hc (contDiff_countPlateau L) hφ0 hC hD
    ((n : ℝ) + 1) θ
  let T := ∫ t, φ t ∂θ.measure
  have hT0 : 0 ≤ T := integral_nonneg hφ0
  by_cases hT : T ≤ 2 * L
  · apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    have hdabs : |deriv (countPlateau L) T| ≤ M / L := by
      rw [deriv_countPlateau, abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (hMb _) hL.le
    have hdsq : deriv (countPlateau L) T ^ 2 ≤ (M / L) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdabs 2
    change 1 / 2 * deriv (countPlateau L) T ^ 2 * C * T ≤ _
    calc
      _ ≤ 1 / 2 * (M / L) ^ 2 * C * T := by gcongr
      _ ≤ 1 / 2 * (M / L) ^ 2 * C * (2 * L) := by gcongr
      _ = C * M ^ 2 / L := by field_simp
  · have hz := deriv_countPlateau_eq_zero hL (lt_of_not_ge hT)
    have hzero : windowSquare ((n : ℝ) + 1) (countCylinder φ (countPlateau L)) θ ≤ 0 := by
      change windowSquare ((n : ℝ) + 1) (countCylinder φ (countPlateau L)) θ ≤
        ENNReal.ofReal (1 / 2 * deriv (countPlateau L) T ^ 2 * C * T) at hb
      simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
        ENNReal.ofReal_zero] using hb
    exact hzero.trans bot_le

theorem isCore_countPlateau (μ : Law) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) {C M L : ℝ}
    (hC : 0 ≤ C) (hD : ∀ x, deriv φ x ^ 2 ≤ C * φ x)
    (hM : 0 ≤ M) (hMb : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hL : 0 < L) : IsCore μ (countCylinder φ (countPlateau L)) := by
  refine ⟨countCylinder_localSmooth hφ hc (contDiff_countPlateau L) (countPlateau_mem_Icc L), ?_, ?_⟩
  · apply MemLp.of_bound (continuous_countCylinder hφ.continuous hc
      (contDiff_countPlateau L).continuous).aestronglyMeasurable 1
    exact Eventually.of_forall fun θ => by
      change |countPlateau L (∫ t, φ t ∂θ.measure)| ≤ 1
      simpa only [Real.norm_eq_abs, abs_of_nonneg (countPlateau_mem_Icc L _).1] using
        (countPlateau_mem_Icc L (∫ t, φ t ∂θ.measure)).2
  · calc
      preEnergy μ (countCylinder φ (countPlateau L)) ≤
          ∫⁻ _ : Configuration, ENNReal.ofReal (C * M ^ 2 / L) ∂(μ : Measure Configuration) :=
        lintegral_mono (squareField_countPlateau_le hφ hc hφ0 hC hD hM hMb hL)
      _ < ⊤ := by simp

/-- Raising the threshold makes the L² mass vanish for every probability law;
the compact statistic is finite pointwise, so no first moment is needed. -/
theorem l2DistanceSq_countPlateau_tendsto_zero (μ : Law) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n : ℕ => l2DistanceSq μ (countCylinder φ (countPlateau ((n : ℝ) + 1))) 0)
      atTop (𝓝 0) := by
  let g (n : ℕ) := countCylinder φ (countPlateau ((n : ℝ) + 1))
  have hg (n : ℕ) : Continuous (g n) := continuous_countCylinder hφ.continuous hc
    (contDiff_countPlateau _).continuous
  have heq (n : ℕ) : l2DistanceSq μ (g n) 0 =
      ∫⁻ θ, ‖g n θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) := by
    simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
    exact eLpNorm_two_sq (hg n).aestronglyMeasurable
  have hp (θ : Configuration) : ∀ᶠ n : ℕ in atTop, g n θ = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∫ t, φ t ∂θ.measure)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply countPlateau_zero (by positivity : 0 < (n : ℝ) + 1)
    have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := (μ : Measure Configuration))
    (F := fun n θ => ‖g n θ‖ₑ ^ (2 : ℕ)) (f := fun _ => 0) (fun _ => 1)
    (fun n => (hg n).measurable.enorm.pow_const 2) (fun n => Eventually.of_forall fun θ => by
      have hb := countPlateau_mem_Icc ((n : ℝ) + 1) (∫ t, φ t ∂θ.measure)
      have he : ‖g n θ‖ₑ ≤ 1 := by
        change ‖countPlateau ((n : ℝ) + 1) (∫ t, φ t ∂θ.measure)‖ₑ ≤ 1
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hb.1]
        exact ENNReal.ofReal_le_one.mpr hb.2
      simpa using pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ ‖g n θ‖ₑ) he 2)
    (by simp) (Eventually.of_forall fun θ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hp θ] with n hn
      simp [hn])
  simp only [lintegral_zero] at hlim
  change Tendsto (fun n => l2DistanceSq μ (g n) 0) atTop (𝓝 0)
  simp_rw [heq]
  exact hlim

private theorem countStatistic_ge_count {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) {R : ℝ}
    (hOne : ∀ x ∈ Icc (-R) R, φ x = 1) (θ : Configuration) :
    (θ.count (Icc (-R) R) : ℝ) ≤ ∫ t, φ t ∂θ.measure := by
  have hi := hφ.integrable_of_hasCompactSupport hc (μ := θ.measure)
  have he : (∫ t in Icc (-R) R, φ t ∂θ.measure) = θ.count (Icc (-R) R) := by
    rw [setIntegral_congr_fun measurableSet_Icc hOne, setIntegral_const]
    rw [Measure.real, θ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp
  rw [← he]
  exact setIntegral_le_integral hi (Eventually.of_forall hφ0)

private theorem exists_squared_count_test (R : ℝ) :
    ∃ (φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ Icc (-R) R, φ x = 1) ∧
      0 ≤ C ∧ ∀ x, deriv φ x ^ 2 ≤ C * φ x := by
  let b := spatialWindowCutoff R (R + 1)
  have hb : ContDiff ℝ ∞ b := contDiff_spatialWindowCutoff _ _
  have hbc : HasCompactSupport b := hasCompactSupport_spatialWindowCutoff (by linarith)
  obtain ⟨D, hD, hDb⟩ := exists_spatialWindowCutoff_deriv_bound (m := R) (r := R + 1) (by linarith)
  refine ⟨fun x => b x * b x, 4 * D ^ 2, hb.mul hb, hbc.mul_right,
    fun x => mul_self_nonneg _, ?_, by positivity, ?_⟩
  · intro x hx
    have he : b x = 1 := spatialWindowCutoff_one (by linarith) hx
    simp [he]
  · intro x
    have he : deriv (fun x => b x * b x) x = 2 * b x * deriv b x := by
      change deriv (b * b) x = _
      rw [deriv_mul (hb.differentiable (by simp) x) (hb.differentiable (by simp) x)]
      ring
    have hdsq : deriv b x ^ 2 ≤ D ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDb x) 2
    rw [he]
    nlinarith [mul_nonneg (sq_nonneg (b x)) (sub_nonneg.mpr hdsq)]

/-- Large particle counts on a fixed closed interval admit continuous smooth
core cutoffs with arbitrarily small pointwise square field and L² mass.
This holds for every reference probability law, without intensity assumptions. -/
theorem exists_smooth_count_cutoff (μ : Law) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (g : Core μ), 0 < N ∧ Continuous g.val ∧
      (∀ θ, g.val θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ θ, N ≤ θ.count (Icc (-R) R) → g.val θ = 1) ∧
      (∀ θ, squareField g.val θ ≤ ENNReal.ofReal δ) ∧
      l2DistanceSq μ g.val 0 ≤ ENNReal.ofReal δ := by
  obtain ⟨φ, C, hφ, hc, hφ0, hOne, hC, hD⟩ := exists_squared_count_test R
  obtain ⟨M, hM, hMb⟩ := exists_smoothTransition_deriv_bound
  have hE : Tendsto (fun n : ℕ => ENNReal.ofReal (C * M ^ 2 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := C * M ^ 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    simp only [mul_zero] at hh
    simpa only [mul_one_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  have hL2 := l2DistanceSq_countPlateau_tendsto_zero μ hφ hc
  have hδe : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨n, hnE, hnL⟩ := ((ENNReal.tendsto_nhds_zero.1 hE _ hδe).and
    (ENNReal.tendsto_nhds_zero.1 hL2 _ hδe)).exists
  let L : ℝ := (n : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * L)
  have hNp : 0 < N := by
    by_contra hn
    have hz : N = 0 := by omega
    rw [hz, Nat.cast_zero] at hN
    linarith
  let g : Core μ := ⟨countCylinder φ (countPlateau L),
    isCore_countPlateau μ hφ hc hφ0 hC hD hM.le hMb hL⟩
  refine ⟨N, g, hNp, continuous_countCylinder hφ.continuous hc (contDiff_countPlateau L).continuous,
    fun θ => countPlateau_mem_Icc L _, ?_, ?_, hnL⟩
  · intro θ hθ
    apply countPlateau_one hL
    have hcount := countStatistic_ge_count hφ.continuous hc hφ0 hOne θ
    have hcast : (N : ℝ) ≤ θ.count (Icc (-R) R) := by exact_mod_cast hθ
    exact hN.trans (hcast.trans hcount)
  · intro θ
    exact (squareField_countPlateau_le hφ hc hφ0 hC hD hM.le hMb hL θ).trans hnE

end
end CollisionNoncollision

end
