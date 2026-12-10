module

public import SineBetaMom.ChordGeometry
public import SineBetaMom.Processes
public import SineBetaMom.FiniteLaws
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The pre-product compact-uniform secular coupling of Proposition 2.7. Its
phase model is on the common probability space of the Jacobi configurations.
The coupled limit is the centred secular function with its real zero set. -/
structure JacobiSecularCoupling (β δ : ℝ) (P : PhaseModel) (ξ : P.Sample → ℂ → ℂ) where
  angles : (N : ℕ) → P.Sample → Angles N
  finiteLaw : ∀ N, 0 < N → MeasurePreserving (angles N) P.law (jacobiLaw β δ N)
  jointlyMeasurable : Measurable (Function.uncurry ξ)
  entire : ∀ᵐ ω ∂P.law, Differentiable ℂ (ξ ω)
  locallyUniform : ∀ᵐ ω ∂P.law, TendstoLocallyUniformly
    (fun N : ℕ => centredQ (angles N ω)) (ξ ω) atTop
  zeros : ∀ᵐ ω ∂P.law, ξ ω ⁻¹' {0} = Complex.ofReal '' phasePoints P ω

private theorem measurable_secularAngles {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (N : ℕ) : Measurable (C.angles N) := by
  cases N with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ N => exact (C.finiteLaw (N + 1) (Nat.succ_pos _)).measurable

private theorem measurable_q_joint (N : ℕ) : Measurable (fun w : Angles N × ℂ => q w.1 w.2) := by
  unfold q unitPoint
  fun_prop

private theorem measurable_q_at {N : ℕ} (w : ℂ) : Measurable (fun θ : Angles N => q θ w) :=
  (measurable_q_joint N).comp measurable_prodMk_right

private theorem differentiable_q {N : ℕ} (θ : Angles N) : Differentiable ℂ (q θ) := by
  unfold q
  fun_prop

private theorem measurable_centredQ_at (N : ℕ) (z : ℂ) :
    Measurable (fun θ : Angles N => centredQ θ z) :=
  (measurable_q_at (Complex.exp (Complex.I * z / (N : ℂ)))).mul_const _

private theorem centredQ_norm_eq {N : ℕ} (θ : Angles N) (z : ℂ) :
    ‖centredQ θ z‖ = ‖scaledQ θ z‖ * Real.exp (z.im / 2) := by
  unfold centredQ
  rw [norm_mul, Complex.norm_exp]
  congr 2
  rw [Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

private theorem centredQ_norm_real {N : ℕ} (θ : Angles N) (x : ℝ) :
    ‖centredQ θ (x : ℂ)‖ = ‖scaledQ θ (x : ℂ)‖ := by
  rw [centredQ_norm_eq, Complex.ofReal_im, zero_div, Real.exp_zero, mul_one]

private theorem onePoint_multipoint_bound {d : ℝ → ℝ → ℝ} (β δ r x : ℝ) :
    multipointBound d β δ (fun _ : Fin 1 => r) (fun _ => x) =
      (1 + d x 0 ^ ((2 * δ - r) * r / β))⁻¹ := by
  simp only [multipointBound, Fin.sum_univ_one, Fin.prod_univ_one, pairProduct, lt_self_iff_false,
    ite_false, mul_one]

private theorem onePoint_scaledQ_lintegral_eq {β δ r : ℝ} {N : ℕ} (x : ℝ) :
    (∫⁻ θ, ENNReal.ofReal (‖scaledQ θ (x : ℂ)‖ ^ r) ∂jacobiLaw β δ N) =
      multipointMoment β δ N (fun _ : Fin 1 => r) (fun _ => x) := by
  simp only [multipointMoment, Fin.prod_univ_one]

private theorem lintegral_le_of_ae_tendsto_of_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞} {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (h : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)))
    (hB : ∀ᶠ n in atTop, (∫⁻ ω, F n ω ∂μ) ≤ B n) (hlim : Tendsto B atTop (𝓝 b)) :
    (∫⁻ ω, G ω ∂μ) ≤ b := calc
  _ = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂μ := lintegral_congr_ae (h.mono fun _ hω => hω.liminf_eq.symm)
  _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂μ) atTop := lintegral_liminf_le hF
  _ ≤ liminf B atTop := liminf_le_liminf hB
  _ = _ := hlim.liminf_eq

private theorem measurable_secularNormPow {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (r : ℝ) (z : ℂ) :
    Measurable (fun ω => ‖ξ ω z‖ ^ r) :=
  (C.jointlyMeasurable.comp measurable_prodMk_right).norm.pow_const _

/-- The one-point case of Corollary 2.12, before any product identification. -/
theorem secular_onePointMoment_le {β δ r : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 ≤ r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, (∫⁻ ω, ENNReal.ofReal (‖ξ ω (x : ℂ)‖ ^ r) ∂P.law) ≤
      ENNReal.ofReal (D * (1 + |x| ^ ((2 * δ - r) * r / β))⁻¹) := by
  have hsum : (∑ _ : Fin 1, r) ≤ 2 * δ := by simpa only [Fin.sum_univ_one] using hrδ
  obtain ⟨D, hD, hfinite⟩ := hsharp β δ hβ hδ 1 (fun _ => r) (fun _ => hr) hsum
  refine ⟨D, hD, fun x => ?_⟩
  let F (N : ℕ) (ω : P.Sample) := ENNReal.ofReal (‖centredQ (C.angles N ω) (x : ℂ)‖ ^ r)
  let B (N : ℕ) := ENNReal.ofReal (D * multipointBound (scaledChord N) β δ
    (fun _ : Fin 1 => r) (fun _ => x))
  have hF (N : ℕ) : Measurable (F N) :=
    (((measurable_centredQ_at N (x : ℂ)).comp (measurable_secularAngles C N)).norm.pow_const _).ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P.law, Tendsto (fun N => F N ω) atTop (𝓝 (ENNReal.ofReal (‖ξ ω (x : ℂ)‖ ^ r))) := by
    filter_upwards [C.locallyUniform] with ω hω
    have h := (hω.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))
    exact ENNReal.tendsto_ofReal (h.norm.rpow_const (Or.inr hr))
  have hb : ∀ᶠ N in atTop, (∫⁻ ω, F N ω ∂P.law) ≤ B N := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h := (C.finiteLaw N hN).lintegral_comp
      (((measurable_centredQ_at N (x : ℂ)).norm.pow_const r).ennreal_ofReal)
    change (∫⁻ ω, F N ω ∂P.law) =
      ∫⁻ θ, ENNReal.ofReal (‖centredQ θ (x : ℂ)‖ ^ r) ∂jacobiLaw β δ N at h
    rw [h]
    simp_rw [centredQ_norm_real, onePoint_scaledQ_lintegral_eq]
    exact hfinite N hN (fun _ => x)
  have hB := ENNReal.tendsto_ofReal
    ((tendsto_multipointBound_scaledChord β δ (fun _ : Fin 1 => r) (fun _ => x)
      hβ (fun _ => hr) hsum).const_mul D)
  have h := lintegral_le_of_ae_tendsto_of_eventually_le hF hlim hb hB
  simpa only [onePoint_multipoint_bound, sub_zero] using h

private theorem posLog_le_rpow_div {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    Real.posLog x ≤ x ^ r / r := by
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm, ← Real.posLog_rpow (by linarith : -1 ≤ x) hr.le]
  exact (Real.posLog_le_abs _).trans_eq (abs_of_nonneg (Real.rpow_nonneg hx _))

/-- Cartwright's weighted real-line logarithmic integral is finite almost surely. -/
theorem secular_weighted_log_lintegral_lt_top {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hP : IsPhaseModel P β δ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P.law, (∫⁻ x : ℝ, ENNReal.ofReal (Real.posLog ‖ξ ω (x : ℂ)‖ / (1 + x ^ 2))) < ⊤ := by
  have := hP.1
  obtain ⟨D, hD, hbound⟩ := secular_onePointMoment_le C hsharp hβ hδ hδ.le (by linarith : δ ≤ 2 * δ)
  let W (x : ℝ) := (1 + x ^ 2)⁻¹
  let F (ω : P.Sample) (x : ℝ) := ENNReal.ofReal (Real.posLog ‖ξ ω (x : ℂ)‖ / (1 + x ^ 2))
  have hξ : Measurable (fun w : P.Sample × ℝ => ξ w.1 (w.2 : ℂ)) :=
    C.jointlyMeasurable.comp (show Measurable (fun w : P.Sample × ℝ => (w.1, (w.2 : ℂ))) by fun_prop)
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun w : P.Sample × ℝ =>
      ENNReal.ofReal (max 0 (Real.log ‖ξ w.1 (w.2 : ℂ)‖) / (1 + w.2 ^ 2)))
    exact ((measurable_const.max hξ.norm.log).div (measurable_const.add (measurable_snd.pow_const _))).ennreal_ofReal
  have hW (x : ℝ) : 0 ≤ W x := by dsimp [W]; positivity
  have hE (x : ℝ) : (∫⁻ ω, F ω x ∂P.law) ≤ ENNReal.ofReal (D / δ * W x) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (W x / δ) * ENNReal.ofReal (‖ξ ω (x : ℂ)‖ ^ δ) ∂P.law := by
        apply lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hW x) hδ.le)]
        apply ENNReal.ofReal_le_ofReal
        change Real.posLog ‖ξ ω (x : ℂ)‖ / (1 + x ^ 2) ≤ W x / δ * ‖ξ ω (x : ℂ)‖ ^ δ
        rw [div_eq_mul_inv, ← show W x = (1 + x ^ 2)⁻¹ by rfl]
        convert mul_le_mul_of_nonneg_right (posLog_le_rpow_div (norm_nonneg (ξ ω (x : ℂ))) hδ) (hW x) using 1
        ring
      _ ≤ ENNReal.ofReal (W x / δ) * ENNReal.ofReal D := by
        rw [lintegral_const_mul _ (measurable_secularNormPow C δ (x : ℂ)).ennreal_ofReal]
        have hb := (hbound x).trans (ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hD.le (inv_le_one_of_one_le₀
            (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) _)))))
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (div_nonneg (hW x) hδ.le)]
        congr 1
        ring
  have hI : Integrable (fun x => D / δ * W x) := integrable_inv_one_add_sq.const_mul (D / δ)
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] fun x => D / δ * W x :=
    Eventually.of_forall fun x => mul_nonneg (div_nonneg hD.le hδ.le) (hW x)
  apply ae_lt_top hF.lintegral_prod_right'
  change (∫⁻ ω, ∫⁻ x : ℝ, F ω x ∂volume ∂P.law) ≠ ⊤
  rw [lintegral_lintegral_swap hF.aemeasurable]
  exact ((lintegral_mono hE).trans_lt
    ((lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable hnn).mpr hI).lt_top).ne

private noncomputable def normalizedPoissonWeight (R : ℝ) (w : ℂ) (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 R t)

private theorem poissonKernel_nonneg_of_norm_eq {R : ℝ} {w v : ℂ}
    (hw : ‖w‖ ≤ R) (hv : ‖v‖ = R) : 0 ≤ poissonKernel 0 w v := by
  rw [poissonKernel_def, sub_zero, sub_zero, hv]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hw 2)) (sq_nonneg _)

private theorem normalizedPoissonWeight_nonneg {R : ℝ} {w : ℂ}
    (hR : 0 < R) (hw : ‖w‖ < R) (t : ℝ) : 0 ≤ normalizedPoissonWeight R w t := by
  apply mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
  exact poissonKernel_nonneg_of_norm_eq hw.le (by rw [norm_circleMap_zero, abs_of_pos hR])

private theorem continuous_circleMap_origin (R : ℝ) : Continuous (circleMap 0 R) := by
  unfold circleMap
  fun_prop

private theorem continuous_poissonKernel_circleMap {R : ℝ} {w : ℂ}
    (hR : 0 < R) (hw : ‖w‖ < R) : Continuous (fun t => poissonKernel 0 w (circleMap 0 R t)) := by
  have hne (t : ℝ) : ‖circleMap 0 R t - w‖ ^ 2 ≠ 0 := by
    apply pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
    intro h
    have hn : ‖w‖ = R := by rw [← h, norm_circleMap_zero, abs_of_pos hR]
    exact (ne_of_lt hw) hn
  simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  exact continuous_const.div (((continuous_circleMap_origin R).sub continuous_const).norm.pow _) hne

private theorem continuous_normalizedPoissonWeight {R : ℝ} {w : ℂ}
    (hR : 0 < R) (hw : ‖w‖ < R) : Continuous (normalizedPoissonWeight R w) :=
  (continuous_poissonKernel_circleMap hR hw).const_mul _

private theorem ofReal_poisson_circleAverage_eq_lintegral {R : ℝ} {w : ℂ} {g : ℂ → ℝ}
    (hR : 0 < R) (hw : ‖w‖ < R) (hg : Continuous g) (hg₀ : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (Real.circleAverage (fun v => poissonKernel 0 w v * g v) 0 R) =
      ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (normalizedPoissonWeight R w t) *
        ENNReal.ofReal (g (circleMap 0 R t)) := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul,
    ← integral_const_mul]
  have hCont : Continuous (fun t => normalizedPoissonWeight R w t * g (circleMap 0 R t)) :=
    (continuous_normalizedPoissonWeight hR hw).mul (hg.comp (continuous_circleMap_origin R))
  have hInt : IntegrableOn (fun t => normalizedPoissonWeight R w t * g (circleMap 0 R t)) (Ioc 0 (2 * Real.pi)) :=
    (hCont.continuousOn.integrableOn_compact (K := Icc 0 (2 * Real.pi)) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hPos (t : ℝ) : 0 ≤ normalizedPoissonWeight R w t * g (circleMap 0 R t) :=
    mul_nonneg (normalizedPoissonWeight_nonneg hR hw t) (hg₀ _)
  have hEq : (fun t => (2 * Real.pi)⁻¹ * (poissonKernel 0 w (circleMap 0 R t) * g (circleMap 0 R t))) =
      fun t => normalizedPoissonWeight R w t * g (circleMap 0 R t) := by
    funext t
    rw [normalizedPoissonWeight, mul_assoc]
  rw [hEq, ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hPos)]
  exact lintegral_congr fun t => ENNReal.ofReal_mul (normalizedPoissonWeight_nonneg hR hw t)

private theorem normalizedPoissonWeight_lintegral_eq_one {R : ℝ} {w : ℂ}
    (hR : 0 < R) (hw : ‖w‖ < R) :
    (∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (normalizedPoissonWeight R w t)) = 1 := by
  have hwd : w ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using hw
  have hConst : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 R) :=
    (differentiable_const _).diffContOnCl
  have h := hConst.circleAverage_poissonKernel_smul hwd
  have hall : Real.circleAverage (poissonKernel 0 w) 0 R = 1 := by
    have hInt : CircleIntegrable (poissonKernel 0 w • fun _ => (1 : ℂ)) 0 R :=
      ((continuous_poissonKernel_circleMap hR hw).smul continuous_const).intervalIntegrable 0 _
    have h' := congrArg Complex.reCLM h
    rw [← Complex.reCLM.circleAverage_comp_comm hInt] at h'
    have hEq : Complex.reCLM ∘ (poissonKernel 0 w • fun _ => (1 : ℂ)) = poissonKernel 0 w := by
      funext z
      change ((poissonKernel 0 w z) • (1 : ℂ)).re = _
      simp
    rw [hEq] at h'
    simpa using h'
  have hk := ofReal_poisson_circleAverage_eq_lintegral hR hw (continuous_const (y := (1 : ℝ)))
    (fun _ => zero_le_one)
  simpa only [mul_one, ENNReal.ofReal_one, hall] using hk.symm

private noncomputable def jacobiHolomorphicPower {N : ℕ} (θ : Angles N) (r : ℝ) (z : ℂ) : ℂ :=
  ∏ j, (1 - z * unitPoint (-θ j)) ^ (r : ℂ) / ((‖1 - unitPoint (θ j)‖ ^ r : ℝ) : ℂ)

private theorem norm_one_sub_mul_unitPoint_neg (z : ℂ) (a : ℝ) :
    ‖1 - z * unitPoint (-a)‖ = ‖z - unitPoint a‖ := by
  have ha : unitPoint a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unitPoint]; exact one_ne_zero)
  rw [unitPoint_neg, show 1 - z * (unitPoint a)⁻¹ = -((z - unitPoint a) * (unitPoint a)⁻¹) by
    rw [sub_mul, mul_inv_cancel₀ ha, neg_sub]]
  rw [norm_neg, norm_mul, norm_inv, norm_unitPoint, inv_one, mul_one]

private theorem jacobiHolomorphicPower_norm {N : ℕ} (θ : Angles N) (r : ℝ) (z : ℂ) :
    ‖jacobiHolomorphicPower θ r z‖ = ‖q θ z‖ ^ r := by
  unfold jacobiHolomorphicPower q
  rw [norm_prod, norm_prod, ← Real.finsetProd_rpow _ _
    (fun _ _ => norm_nonneg _) r]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_one_sub_mul_unitPoint_neg, norm_div,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _)]

private theorem re_jacobiPowerArgument_nonneg {a : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (1 - z * unitPoint (-a)).re := by
  rw [Complex.sub_re, Complex.one_re, sub_nonneg]
  exact (Complex.re_le_norm _).trans (by rwa [norm_mul, norm_unitPoint, mul_one])

private theorem jacobiHolomorphicPower_diffContOnCl {N : ℕ} (θ : Angles N) {r : ℝ} (hr : 0 < r) :
    DiffContOnCl ℂ (jacobiHolomorphicPower θ r) (ball 0 1) := by
  let g (j : Fin N) (z : ℂ) := 1 - z * unitPoint (-θ j)
  have hg (j : Fin N) : Differentiable ℂ (g j) := by dsimp [g]; fun_prop
  constructor
  · apply DifferentiableOn.fun_finsetProd
    intro j _
    apply DifferentiableOn.div_const
    apply (hg j).differentiableOn.cpow_const
    intro z hz
    refine Or.inl ?_
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    exact (Complex.re_le_norm _).trans_lt (by simpa only [norm_mul, norm_unitPoint, mul_one,
      mem_ball, dist_zero_right] using hz)
  · apply continuousOn_finsetProd
    intro j _
    apply ContinuousOn.div_const
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hz
    have hPow : ContinuousAt (fun v : ℂ => v ^ (r : ℂ)) (g j z) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (re_jacobiPowerArgument_nonneg (a := θ j) hz'))
        (by simpa only [Complex.ofReal_re] using hr)
    exact (hPow.comp (hg j).continuous.continuousAt).continuousWithinAt

/-- Poisson domination for the finite Jacobi polynomial. The principal
holomorphic power uses that all its roots lie on the boundary of the unit disk. -/
theorem jacobiPolynomial_norm_rpow_le_poisson {N : ℕ} (θ : Angles N) {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖q θ w‖ ^ r ≤ Real.circleAverage (fun v => poissonKernel 0 w v * ‖q θ v‖ ^ r) 0 1 := by
  let f := jacobiHolomorphicPower θ r
  let F := poissonKernel 0 w • f
  have hwd : w ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball, dist_zero_right] using hw
  have h := (jacobiHolomorphicPower_diffContOnCl θ hr).circleAverage_poissonKernel_smul hwd
  calc
    ‖q θ w‖ ^ r = ‖Real.circleAverage F 0 1‖ :=
      (jacobiHolomorphicPower_norm θ r w).symm.trans (congrArg norm h).symm
    _ ≤ Real.circleAverage (fun v => ‖F v‖) 0 1 := Real.norm_circleAverage_le_circleAverage_norm
    _ = _ := by
      apply Real.circleAverage_congr_sphere
      intro v hv
      have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hv
      change ‖poissonKernel 0 w v • f v‖ = _
      rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg_of_norm_eq hw.le hv'),
        jacobiHolomorphicPower_norm]

private theorem scaledQ_rescale_unitPoint {N : ℕ} (hN : 0 < N) (θ : Angles N) (t : ℝ) :
    scaledQ θ (((N : ℝ) * t : ℝ) : ℂ) = q θ (unitPoint t) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold scaledQ unitPoint
  have heq : Complex.I * (((N : ℝ) * t : ℝ) : ℂ) / (N : ℂ) = Complex.I * (t : ℂ) := by
    push_cast
    field_simp [hN']
  rw [heq]

private theorem jacobiPolynomial_boundary_moment_bound {β δ r : ℝ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 ≤ r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, 0 < N → ∀ t : ℝ,
      (∫⁻ θ, ENNReal.ofReal (‖q θ (unitPoint t)‖ ^ r) ∂jacobiLaw β δ N) ≤ ENNReal.ofReal D := by
  have hsum : (∑ _ : Fin 1, r) ≤ 2 * δ := by simpa only [Fin.sum_univ_one] using hrδ
  obtain ⟨D, hD, hbound⟩ := hsharp β δ hβ hδ 1 (fun _ => r) (fun _ => hr) hsum
  refine ⟨D, hD, fun N hN t => ?_⟩
  simp_rw [← scaledQ_rescale_unitPoint hN, onePoint_scaledQ_lintegral_eq]
  refine (hbound N hN (fun _ => (N : ℝ) * t)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [onePoint_multipoint_bound]
  exact mul_le_of_le_one_right hD.le (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (Real.rpow_nonneg (scaledChord_nonneg ..) _)))

private theorem circleMap_origin_one_eq_unitPoint (t : ℝ) : circleMap 0 1 t = unitPoint t := by
  simp [circleMap_zero, unitPoint, mul_comm]

private theorem jacobiPolynomial_disk_moment_bound {β δ r : ℝ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, 0 < N → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∫⁻ θ, ENNReal.ofReal (‖q θ w‖ ^ r) ∂jacobiLaw β δ N) ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD, hboundary⟩ := jacobiPolynomial_boundary_moment_bound hsharp hβ hδ hr.le hrδ
  refine ⟨D, hD, fun N hN w hw => ?_⟩
  rcases lt_or_eq_of_le hw with hw | hw
  swap
  · have hw' : unitPoint (Complex.arg w) = w := by
      simpa only [unitPoint, mul_comm Complex.I, hw, Complex.ofReal_one, one_mul] using
        Complex.norm_mul_exp_arg_mul_I w
    rw [← hw']
    exact hboundary N hN _
  have := jacobiLaw_isProbabilityMeasure hβ.le hδ.le N
  let A := Ioc (0 : ℝ) (2 * Real.pi)
  let K (t : ℝ) := ENNReal.ofReal (normalizedPoissonWeight 1 w t)
  let G (θ : Angles N) (t : ℝ) := ENNReal.ofReal (‖q θ (circleMap 0 1 t)‖ ^ r)
  have hK : Measurable K := (continuous_normalizedPoissonWeight one_pos hw).measurable.ennreal_ofReal
  have hG : Measurable (Function.uncurry G) := by
    have hq : Measurable (fun p : Angles N × ℝ => q p.1 (circleMap 0 1 p.2)) :=
      (measurable_q_joint N).comp (measurable_fst.prodMk
        ((continuous_circleMap_origin 1).measurable.comp measurable_snd))
    exact (hq.norm.pow_const r).ennreal_ofReal
  have hKG : Measurable (fun p : Angles N × ℝ => K p.2 * G p.1 p.2) := (hK.comp measurable_snd).mul hG
  calc
    _ ≤ ∫⁻ θ, ∫⁻ t in A, K t * G θ t ∂volume ∂jacobiLaw β δ N := by
      apply lintegral_mono fun θ => ?_
      have hCont := (differentiable_q θ).continuous.norm.rpow_const (fun _ => Or.inr hr.le)
      have hb := ofReal_poisson_circleAverage_eq_lintegral one_pos hw hCont
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      exact (ENNReal.ofReal_le_ofReal (jacobiPolynomial_norm_rpow_le_poisson θ hr hw)).trans_eq hb
    _ = ∫⁻ t in A, ∫⁻ θ, K t * G θ t ∂jacobiLaw β δ N ∂volume :=
      lintegral_lintegral_swap (f := fun θ t => K t * G θ t) hKG.aemeasurable
    _ ≤ ∫⁻ t in A, K t * ENNReal.ofReal D := by
      apply lintegral_mono fun t => ?_
      have hGt : Measurable (fun θ : Angles N => G θ t) :=
        ((measurable_q_at (circleMap 0 1 t)).norm.pow_const r).ennreal_ofReal
      rw [lintegral_const_mul _ hGt]
      have h₁ : (∫⁻ θ, G θ t ∂jacobiLaw β δ N) ≤ ENNReal.ofReal D := by
        dsimp only [G]
        rw [circleMap_origin_one_eq_unitPoint]
        exact hboundary N hN t
      gcongr
    _ = _ := by
      simp_rw [mul_comm _ (ENNReal.ofReal D)]
      rw [lintegral_const_mul _ hK, normalizedPoissonWeight_lintegral_eq_one one_pos hw, mul_one]

private theorem norm_sub_unitPoint_reciprocal {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z - unitPoint a‖ = ‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - unitPoint a‖ := by
  have ha : unitPoint a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unitPoint]; exact one_ne_zero)
  have hc : ‖(starRingEnd ℂ z)⁻¹ - unitPoint a‖ = ‖z⁻¹ - (unitPoint a)⁻¹‖ := by
    conv_lhs => rw [← Complex.norm_conj]
    rw [map_sub, map_inv₀, Complex.conj_conj, ← Complex.inv_eq_conj (norm_unitPoint a)]
  have heq : z - unitPoint a =
      -(z * unitPoint a) * (z⁻¹ - (unitPoint a)⁻¹) := by
    field_simp [hz, ha]
    ring
  rw [hc]
  conv_lhs => rw [heq, norm_mul, norm_neg, norm_mul, norm_unitPoint, mul_one]

/-- Pointwise reciprocal symmetry of the Jacobi polynomial follows from its
unit-circle roots. The reciprocal argument keeps the same angle. -/
theorem jacobiPolynomial_norm_reciprocal {N : ℕ} (θ : Angles N) {z : ℂ} (hz : z ≠ 0) :
    ‖q θ z‖ = ‖z‖ ^ N * ‖q θ (starRingEnd ℂ z)⁻¹‖ := by
  simp only [q, norm_prod, norm_div]
  calc
    _ = ∏ j : Fin N, (‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - unitPoint (θ j)‖) / ‖1 - unitPoint (θ j)‖ := by
      exact Finset.prod_congr rfl fun j _ => congrArg (· / ‖1 - unitPoint (θ j)‖)
        (norm_sub_unitPoint_reciprocal hz (θ j))
    _ = _ := by simp only [mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

private theorem jacobiPolynomial_complex_moment_bound {β δ r : ℝ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, 0 < N → ∀ w : ℂ,
      (∫⁻ θ, ENNReal.ofReal (‖q θ w‖ ^ r) ∂jacobiLaw β δ N) ≤
        ENNReal.ofReal (D * (max 1 ‖w‖) ^ ((N : ℝ) * r)) := by
  obtain ⟨D, hD, hdisk⟩ := jacobiPolynomial_disk_moment_bound hsharp hβ hδ hr hrδ
  refine ⟨D, hD, fun N hN w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · simpa only [max_eq_left hw, Real.one_rpow, mul_one] using hdisk N hN w hw
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp ((zero_lt_one.trans (lt_of_not_ge hw)).ne')
  let v := (starRingEnd ℂ w)⁻¹
  have hv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_inv, Complex.norm_conj]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hw)
  have hnorm (θ : Angles N) : ‖q θ w‖ ^ r = ‖w‖ ^ ((N : ℝ) * r) * ‖q θ v‖ ^ r := by
    rw [jacobiPolynomial_norm_reciprocal θ hw₀, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.rpow_mul (norm_nonneg w), Real.rpow_natCast]
  simp_rw [max_eq_right (le_of_not_ge hw), hnorm,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg w) _)]
  rw [lintegral_const_mul _ ((measurable_q_at v).norm.pow_const r).ennreal_ofReal,
    mul_comm D, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg w) _)]
  gcongr
  exact hdisk N hN v hv

private theorem norm_exp_I_mul_div_nat (N : ℕ) (z : ℂ) :
    ‖Complex.exp (Complex.I * z / (N : ℂ))‖ = Real.exp (-z.im / (N : ℝ)) := by
  rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]

private theorem centredQ_exponential_factor {N : ℕ} (hN : 0 < N) (r : ℝ) (z : ℂ) :
    Real.exp (z.im / 2) ^ r * (max 1 ‖Complex.exp (Complex.I * z / (N : ℂ))‖) ^ ((N : ℝ) * r) =
      Real.exp (r * |z.im| / 2) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [norm_exp_I_mul_div_nat, show max 1 (Real.exp (-z.im / (N : ℝ))) =
    Real.exp (max 0 (-z.im / (N : ℝ))) by rw [Real.exp_monotone.map_max, Real.exp_zero],
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  rcases le_or_gt 0 z.im with hy | hy
  · rw [abs_of_nonneg hy, max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hN'.le)]
    ring
  · rw [abs_of_nonpos hy.le, max_eq_right (div_nonneg (neg_nonneg.mpr hy.le) hN'.le)]
    field_simp [hN'.ne']
    ring

private theorem jacobi_centredQ_complex_moment_bound {β δ r : ℝ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, 0 < N → ∀ z : ℂ,
      (∫⁻ θ, ENNReal.ofReal (‖centredQ θ z‖ ^ r) ∂jacobiLaw β δ N) ≤
        ENNReal.ofReal (D * Real.exp (r * |z.im| / 2)) := by
  obtain ⟨D, hD, hbound⟩ := jacobiPolynomial_complex_moment_bound hsharp hβ hδ hr hrδ
  refine ⟨D, hD, fun N hN z => ?_⟩
  let w := Complex.exp (Complex.I * z / (N : ℂ))
  let c := Real.exp (z.im / 2) ^ r
  have hcn : 0 ≤ c := Real.rpow_nonneg (Real.exp_pos _).le _
  have hNorm (θ : Angles N) : ‖centredQ θ z‖ ^ r = c * ‖q θ w‖ ^ r := by
    rw [centredQ_norm_eq, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, mul_comm]
    rfl
  simp_rw [hNorm, ENNReal.ofReal_mul hcn]
  rw [lintegral_const_mul _ ((measurable_q_at w).norm.pow_const r).ennreal_ofReal]
  calc
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (D * (max 1 ‖w‖) ^ ((N : ℝ) * r)) := by gcongr; exact hbound N hN w
    _ = _ := by
      rw [← ENNReal.ofReal_mul hcn, mul_left_comm, centredQ_exponential_factor hN]

/-- The complex-plane moment bound (37)–(38) for the pre-product secular limit. -/
theorem secular_complex_moment_bound {β δ r : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 < r) (hrδ : r ≤ 2 * δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, (∫⁻ ω, ENNReal.ofReal (‖ξ ω z‖ ^ r) ∂P.law) ≤
      ENNReal.ofReal (D * Real.exp (r * ‖z‖ / 2)) := by
  obtain ⟨D, hD, hbound⟩ := jacobi_centredQ_complex_moment_bound hsharp hβ hδ hr hrδ
  refine ⟨D, hD, fun z => ?_⟩
  let F (N : ℕ) (ω : P.Sample) := ENNReal.ofReal (‖centredQ (C.angles N ω) z‖ ^ r)
  have hF (N : ℕ) : Measurable (F N) :=
    (((measurable_centredQ_at N z).comp (measurable_secularAngles C N)).norm.pow_const _).ennreal_ofReal
  have hlim : ∀ᵐ ω ∂P.law, Tendsto (fun N => F N ω) atTop (𝓝 (ENNReal.ofReal (‖ξ ω z‖ ^ r))) := by
    filter_upwards [C.locallyUniform] with ω hω
    have h := (hω.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
    exact ENNReal.tendsto_ofReal (h.norm.rpow_const (Or.inr hr.le))
  have hb : ∀ᶠ N in atTop, (∫⁻ ω, F N ω ∂P.law) ≤ ENNReal.ofReal (D * Real.exp (r * |z.im| / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h : (∫⁻ ω, F N ω ∂P.law) = ∫⁻ θ, ENNReal.ofReal (‖centredQ θ z‖ ^ r) ∂jacobiLaw β δ N :=
      (C.finiteLaw N hN).lintegral_comp (((measurable_centredQ_at N z).norm.pow_const r).ennreal_ofReal)
    rw [h]
    exact hbound N hN z
  refine (lintegral_le_of_ae_tendsto_of_eventually_le hF hlim hb tendsto_const_nhds).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hr.le) (by norm_num))) hD.le)

private noncomputable def poissonReflection (R : ℝ) (u z : ℂ) : ℂ :=
  ((R : ℂ) ^ 2 - starRingEnd ℂ u * z) / (R : ℂ)

private theorem reflection_norm_sq_sub (R : ℝ) (u z : ℂ) :
    ‖(R : ℂ) ^ 2 - starRingEnd ℂ u * z‖ ^ 2 - R ^ 2 * ‖z - u‖ ^ 2 =
      (R ^ 2 - ‖u‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_poissonReflection_ge {R : ℝ} {u z : ℂ} (hR : 0 < R)
    (hu : ‖u‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖z - u‖ ≤ ‖poissonReflection R u z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), poissonReflection, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_pow, le_div_iff₀ (sq_pos_of_pos hR)]
  have hprod := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hu 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))
  linarith [reflection_norm_sq_sub R u z]

private theorem norm_poissonReflection_on_sphere {R : ℝ} {u z : ℂ} (hR : 0 < R)
    (hz : ‖z‖ = R) : ‖poissonReflection R u z‖ = ‖z - u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [poissonReflection, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_pow, div_eq_iff (pow_ne_zero _ hR.ne')]
  have h := reflection_norm_sq_sub R u z
  rw [hz, sub_self, mul_zero] at h
  nlinarith

private theorem poissonReflection_ne_zero {R : ℝ} {u z : ℂ} (hR : 0 < R)
    (hu : ‖u‖ < R) (hz : ‖z‖ ≤ R) : poissonReflection R u z ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')
  rw [sub_ne_zero]
  intro h
  have hNorm := congrArg norm h
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    norm_mul, Complex.norm_conj] at hNorm
  have hlt : ‖u‖ * ‖z‖ < R * R :=
    (mul_le_mul_of_nonneg_left hz (norm_nonneg u)).trans_lt (mul_lt_mul_of_pos_right hu hR)
  nlinarith

private theorem circleAverage_poisson_log_sub_le {R : ℝ} {u w : ℂ}
    (hR : 0 < R) (hw : w ∈ ball (0 : ℂ) R) (hu : u ∈ closedBall (0 : ℂ) R) (hne : w ≠ u) :
    Real.log ‖w - u‖ ≤
      Real.circleAverage (fun z => poissonKernel 0 w z * Real.log ‖z - u‖) 0 R := by
  have hu' : ‖u‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hu
  have hw' : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw
  rcases hu'.eq_or_lt with h | h
  · have hS : u ∈ sphere (0 : ℂ) R := by simpa only [mem_sphere, dist_zero_right] using h
    have hEq := circleAverage_re_herglotzRieszKernel_mul_log hS hw
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact hEq.symm.le
  · have hAnalytic : AnalyticOnNhd ℂ (poissonReflection R u) (closedBall (0 : ℂ) R) := by
      intro z _
      unfold poissonReflection
      fun_prop
    have hHarmonic : InnerProductSpace.HarmonicOnNhd
        (fun z => Real.log ‖poissonReflection R u z‖) (closedBall (0 : ℂ) R) :=
      fun z hz => (hAnalytic z hz).harmonicAt_log_norm
        (poissonReflection_ne_zero hR h (by simpa only [mem_closedBall, dist_zero_right] using hz))
    have hEq := hHarmonic.circleAverage_poissonKernel_smul hw
    refine (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      (norm_poissonReflection_ge hR h.le hw'.le)).trans ?_
    rw [← hEq]
    apply le_of_eq
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right, abs_of_pos hR] using hz
    change poissonKernel 0 w z * Real.log ‖poissonReflection R u z‖ =
      poissonKernel 0 w z * Real.log ‖z - u‖
    rw [norm_poissonReflection_on_sphere hR hz']

private theorem circleIntegrable_poisson_mul {R : ℝ} {w : ℂ} {g : ℂ → ℝ}
    (hR : 0 < R) (hw : ‖w‖ < R) (hg : CircleIntegrable g (0 : ℂ) R) :
    CircleIntegrable (fun z => poissonKernel 0 w z * g z) (0 : ℂ) R := by
  unfold CircleIntegrable at hg ⊢
  exact IntervalIntegrable.continuousOn_mul hg (continuous_poissonKernel_circleMap hR hw).continuousOn

private theorem log_norm_le_poisson_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} {w : ℂ} (hR : 0 < R) (hw : ‖w‖ < R) (hfw : f w ≠ 0) :
    Real.log ‖f w‖ ≤ Real.circleAverage (fun z => poissonKernel 0 w z * Real.log ‖f z‖) 0 R := by
  let U := closedBall (0 : ℂ) R
  let D := MeromorphicOn.divisor f U
  let K := poissonKernel 0 w
  have hb : w ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right] using hw
  have hwU : w ∈ U := ball_subset_closedBall hb
  have A : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have hM := A.meromorphicOn
  have hwOrder : meromorphicOrderAt f w = 0 :=
    (A w hwU).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfw
  have hOrd : ∀ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    have hConn : IsConnected U :=
      ⟨⟨0, mem_closedBall_self hR.le⟩, (convex_closedBall (0 : ℂ) R).isPreconnected⟩
    rw [← hM.exists_meromorphicOrderAt_ne_top_iff_forall hConn]
    exact ⟨⟨w, hwU⟩, by simp [hwOrder]⟩
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  let s := hD.toFinset
  obtain ⟨g, hG, hG₀, hEq⟩ := hM.extract_zeros_poles hOrd hD
  let b (u z : ℂ) := (D u : ℝ) * Real.log ‖z - u‖
  have hFinsum : (∑ᶠ u, b u) = fun z => ∑ u ∈ s, b u z := by
    rw [finsum_eq_sum_of_support_subset (s := s)]
    · funext z
      rw [Finset.sum_apply]
    · intro u hu
      apply hD.mem_toFinset.mpr
      by_contra h
      have h₀ : D u = 0 := not_not.mp h
      exact hu (by funext z; simp [b, h₀])
  have hS : sphere (0 : ℂ) |R| ⊆ U := by rw [abs_of_pos hR]; exact sphere_subset_closedBall
  have hLog := (MeromorphicOn.extract_zeros_poles_log hG₀ hEq).filter_mono (codiscreteWithin_mono hS)
  have hLogAev : (fun z => K z * Real.log ‖f z‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |R|)]
      (fun z => (∑ u ∈ s, K z * b u z) + K z * Real.log ‖g z‖) := by
    filter_upwards [hLog] with z hz
    change Real.log ‖f z‖ = ((∑ᶠ u, b u) + (fun z : ℂ => Real.log ‖g z‖)) z at hz
    rw [hFinsum] at hz
    rw [hz, Pi.add_apply, mul_add, Finset.mul_sum]
  have hTerm (u : ℂ) : CircleIntegrable (fun z => K z * b u z) (0 : ℂ) R := by
    apply circleIntegrable_poisson_mul hR hw
    have hLin : AnalyticOnNhd ℂ (fun z : ℂ => z - u) (sphere (0 : ℂ) |R|) :=
      fun z _ => analyticAt_id.sub analyticAt_const
    exact hLin.meromorphicOn.circleIntegrable_log_norm.const_mul _
  have hSumInt : CircleIntegrable (fun z => ∑ u ∈ s, K z * b u z) (0 : ℂ) R := by
    unfold CircleIntegrable
    rw [show (fun θ => ∑ u ∈ s, K (circleMap 0 R θ) * b u (circleMap 0 R θ)) =
        ∑ u ∈ s, fun θ => K (circleMap 0 R θ) * b u (circleMap 0 R θ) by
      funext θ
      rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum s (fun u _ => hTerm u)
  have hIntG : CircleIntegrable (fun z => K z * Real.log ‖g z‖) (0 : ℂ) R :=
    circleIntegrable_poisson_mul hR hw (hG.mono hS).meromorphicOn.circleIntegrable_log_norm
  have hGhar : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖) U :=
    fun z hz => (hG z hz).harmonicAt_log_norm (hG₀ ⟨z, hz⟩)
  have hGmean : Real.circleAverage (fun z => K z * Real.log ‖g z‖) 0 R = Real.log ‖g w‖ :=
    hGhar.circleAverage_poissonKernel_smul hb
  have hIntFormula :
      Real.circleAverage (fun z => K z * Real.log ‖f z‖) 0 R =
        (∑ u ∈ s, Real.circleAverage (fun z => K z * b u z) 0 R) + Real.log ‖g w‖ := by
    rw [Real.circleAverage_congr_codiscreteWithin hLogAev hR.ne',
      Real.circleAverage_fun_add hSumInt hIntG, Real.circleAverage_fun_sum (fun u _ => hTerm u), hGmean]
  have hAcc : AccPt w (𝓟 U) := by
    apply accPt_iff_frequently_nhdsNE.mpr
    apply compl_notMem
    exact mem_nhdsWithin.mpr ⟨ball (0 : ℂ) R, isOpen_ball, hb, by
      intro z hz
      exact ball_subset_closedBall hz.1⟩
  have hAt := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt_extract_zeros_poles
    hD hwU hAcc (hM w hwU) (hG w hwU) (hG₀ ⟨w, hwU⟩) hEq
  have hbAt : (∑ᶠ u, (D u : ℝ) * Real.log ‖w - u‖) = ∑ u ∈ s, b u w :=
    finsum_eq_sum_of_support_subset _ fun u hu =>
      hD.mem_toFinset.mpr (by
        by_contra hn
        have h₀ : D u = 0 := not_not.mp hn
        exact hu (by simp [h₀]))
  rw [(A w hwU).meromorphicTrailingCoeffAt_of_ne_zero hfw, hbAt] at hAt
  rw [hAt, hIntFormula]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro u hu
  have huD := hD.mem_toFinset.mp hu
  have hU := D.supportWithinDomain huD
  have hne : w ≠ u := by
    intro he
    subst u
    apply huD
    change MeromorphicOn.divisor f U w = 0
    rw [hM.divisor_apply hwU, hwOrder]
    simp
  have hKmul : (fun z => K z * b u z) =
      (fun z => (D u : ℝ) • (poissonKernel 0 w z * Real.log ‖z - u‖)) := by
    funext z
    simp only [K, b, smul_eq_mul]
    ac_rfl
  rw [hKmul, Real.circleAverage_fun_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (circleAverage_poisson_log_sub_le hR hb hU hne)
    (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg A u)

/-- The exterior growth argument uses this Poisson inequality on disks of
radius k+1. Zeros on the circumference are allowed. -/
theorem norm_rpow_le_poisson_circleAverage_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {w : ℂ} (hw : ‖w‖ < R) :
    ‖f w‖ ^ r ≤ Real.circleAverage (fun v => poissonKernel 0 w v * ‖f v‖ ^ r) 0 R := by
  by_cases hfw : f w = 0
  · rw [hfw, norm_zero, Real.zero_rpow hr.ne', Real.circleAverage_def,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun t => ?_)
    exact mul_nonneg (poissonKernel_nonneg_of_norm_eq hw.le
      (by rw [norm_circleMap_zero, abs_of_pos hR])) (Real.rpow_nonneg (norm_nonneg _) _)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let W := normalizedPoissonWeight R w
  let μ := ν.withDensity (fun t => ENNReal.ofReal (W t))
  have hWcts : Continuous W := continuous_normalizedPoissonWeight hR hw
  have hW₀ (t : ℝ) : 0 ≤ W t := normalizedPoissonWeight_nonneg hR hw t
  have hWm : Measurable (fun t => ENNReal.ofReal (W t)) := hWcts.measurable.ennreal_ofReal
  have hWt : ∀ᵐ t ∂ν, ENNReal.ofReal (W t) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ = ν.withDensity (fun t => ENNReal.ofReal (W t)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact normalizedPoissonWeight_lintegral_eq_one hR hw⟩
  have hInt (g : ℂ → ℝ) (hg : CircleIntegrable g (0 : ℂ) R) :
      Integrable (fun t => g (circleMap 0 R t)) μ := by
    apply (integrable_withDensity_iff_integrable_smul' hWm hWt).mpr
    unfold CircleIntegrable at hg
    have hI := IntervalIntegrable.continuousOn_mul hg hWcts.continuousOn
    simpa only [ENNReal.toReal_ofReal (hW₀ _), smul_eq_mul, ν, IntegrableOn] using hI.1
  have hIntEq (g : ℂ → ℝ) : (∫ t, g (circleMap 0 R t) ∂μ) =
      Real.circleAverage (fun z => poissonKernel 0 w z * g z) 0 R := by
    rw [show μ = ν.withDensity (fun t => ENNReal.ofReal (W t)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hWm hWt, Real.circleAverage_def,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change (ENNReal.ofReal (W t)).toReal • g (circleMap 0 R t) = _
    rw [ENNReal.toReal_ofReal (hW₀ t), smul_eq_mul]
    change ((2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 R t)) * g (circleMap 0 R t) = _
    ring
  let g (z : ℂ) := r * Real.log ‖f z‖
  have hAnalytic : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hNearly : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |R|), f z ≠ 0 := by
    rcases hAnalytic.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact (hfw (h (mem_univ w))).elim
    · exact h.filter_mono (Filter.codiscreteWithin_mono (subset_univ _))
  have hEq : Real.exp ∘ g =ᶠ[codiscreteWithin (sphere (0 : ℂ) |R|)] (fun z => ‖f z‖ ^ r) := by
    filter_upwards [hNearly] with z hz
    change Real.exp (r * Real.log ‖f z‖) = ‖f z‖ ^ r
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]
  have hG : CircleIntegrable g (0 : ℂ) R := by
    have hlog := ((hAnalytic.mono (subset_univ (sphere (0 : ℂ) |R|))).meromorphicOn).circleIntegrable_log_norm
    exact hlog.const_mul r
  have hExpG : CircleIntegrable (Real.exp ∘ g) (0 : ℂ) R := by
    apply CircleIntegrable.congr_codiscreteWithin hEq.symm
    exact ((hf.continuous.norm.rpow_const (fun _ => Or.inr hr.le)).comp
      (continuous_circleMap_origin R)).intervalIntegrable _ _
  have hJensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (hInt g hG) (hInt (Real.exp ∘ g) hExpG)
  change Real.exp (∫ t, g (circleMap 0 R t) ∂μ) ≤
    ∫ t, (Real.exp ∘ g) (circleMap 0 R t) ∂μ at hJensen
  rw [hIntEq g, hIntEq (Real.exp ∘ g)] at hJensen
  have hScale : Real.circleAverage (fun v => poissonKernel 0 w v * g v) 0 R =
      r * Real.circleAverage (fun v => poissonKernel 0 w v * Real.log ‖f v‖) 0 R := by
    rw [show (fun v => poissonKernel 0 w v * g v) =
        (fun v => r • (poissonKernel 0 w v * Real.log ‖f v‖)) by
      funext v
      simp only [g, smul_eq_mul]
      ring, Real.circleAverage_fun_smul, smul_eq_mul]
  have hExpEq :
      (fun z => poissonKernel 0 w z * (Real.exp ∘ g) z) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |R|)]
        (fun z => poissonKernel 0 w z * ‖f z‖ ^ r) := by
    filter_upwards [hEq] with z hz
    rw [hz]
  calc
    ‖f w‖ ^ r = Real.exp (r * Real.log ‖f w‖) := by
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hfw), mul_comm]
    _ ≤ Real.exp (r * Real.circleAverage (fun v => poissonKernel 0 w v * Real.log ‖f v‖) 0 R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_norm_le_poisson_circleAverage hf hR hw hfw) hr.le)
    _ = Real.exp (Real.circleAverage (fun v => poissonKernel 0 w v * g v) 0 R) := by rw [hScale]
    _ ≤ Real.circleAverage (fun v => poissonKernel 0 w v * (Real.exp ∘ g) v) 0 R := hJensen
    _ = _ := Real.circleAverage_congr_codiscreteWithin hExpEq hR.ne'

/-- The exponential type growth condition used in the paper. -/
def CartwrightExponentialBound (f : ℂ → ℂ) : Prop :=
  ∃ Δ : ℝ, 1 < Δ ∧ ∀ z, ‖f z‖ ≤ Δ ^ (1 + ‖z‖)

/-- The Cartwright class as used in Proposition 2.10. -/
def IsCartwright (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ CartwrightExponentialBound f ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.posLog ‖f (x : ℂ)‖ / (1 + x ^ 2))) < ⊤

private theorem normalizedPoissonWeight_le_succ {k : ℕ} {w : ℂ} (hw : ‖w‖ ≤ (k : ℝ)) (t : ℝ) :
    normalizedPoissonWeight ((k : ℝ) + 1) w t ≤ (2 * (k : ℝ) + 1) / (2 * Real.pi) := by
  let R := (k : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hgap : 1 ≤ R - ‖w‖ := by dsimp [R]; linarith
  have hgap₀ : 0 < R - ‖w‖ := zero_lt_one.trans_le hgap
  have hdst : R - ‖w‖ ≤ ‖circleMap 0 R t - w‖ := by
    simpa only [norm_circleMap_zero, abs_of_pos hR] using norm_sub_norm_le (circleMap 0 R t) w
  have hn : 0 ≤ R ^ 2 - ‖w‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (sub_pos.mp hgap₀).le 2)
  have hbound : poissonKernel 0 w (circleMap 0 R t) ≤ 2 * (k : ℝ) + 1 := by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hR]
    calc
      _ ≤ (R ^ 2 - ‖w‖ ^ 2) / (R - ‖w‖) ^ 2 :=
        div_le_div_of_nonneg_left hn (pow_pos hgap₀ 2) (pow_le_pow_left₀ hgap₀.le hdst 2)
      _ = (R + ‖w‖) / (R - ‖w‖) := by field_simp [hgap₀.ne']; ring
      _ ≤ _ := by
        refine (div_le_iff₀ hgap₀).mpr ?_
        have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)
        dsimp only [R] at *
        linarith
  unfold normalizedPoissonWeight
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.two_pi_pos.le)

private theorem normPower_le_boundary_of_poisson {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (k : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ (k : ℝ)) :
    ENNReal.ofReal (‖f w‖ ^ r) ≤ ENNReal.ofReal ((2 * (k : ℝ) + 1) / (2 * Real.pi)) *
      (∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖f (circleMap 0 ((k : ℝ) + 1) t)‖ ^ r)) := by
  let R := (k : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hwR : ‖w‖ < R := hw.trans_lt (lt_add_one _)
  have hCont : Continuous (fun z => ‖f z‖ ^ r) := hf.continuous.norm.rpow_const (fun _ => Or.inr hr.le)
  have hPoi := ENNReal.ofReal_le_ofReal (norm_rpow_le_poisson_circleAverage_of_entire hf hr hR hwR)
  rw [ofReal_poisson_circleAverage_eq_lintegral hR hwR hCont
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)] at hPoi
  refine hPoi.trans ?_
  have hm : Measurable (fun t => ENNReal.ofReal (‖f (circleMap 0 R t)‖ ^ r)) :=
    (hCont.comp (continuous_circleMap_origin R)).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  exact lintegral_mono fun t => by
    have h := ENNReal.ofReal_le_ofReal (normalizedPoissonWeight_le_succ hw t)
    gcongr

/-- Markov and Borel–Cantelli convert the disk suprema majorants with bounded
expected growth into the Cartwright exponential type bound. -/
theorem ae_cartwrightExponentialBound_of_moment_majorants {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → ℂ → ℂ} {B : ℕ → Ω → ℝ≥0∞} {r D : ℝ}
    (hr : 0 < r) (hD : 0 < D) (hB : ∀ k, Measurable (B k))
    (hEB : ∀ k : ℕ, (∫⁻ ω, B k ω ∂μ) ≤
      ENNReal.ofReal (D * ((k : ℝ) + 1) ^ 2 * Real.exp (r * ((k : ℝ) + 1) / 2)))
    (hDom : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ (k : ℝ) →
      ENNReal.ofReal (‖ξ ω z‖ ^ r) ≤ B k ω) :
    ∀ᵐ ω ∂μ, CartwrightExponentialBound (ξ ω) := by
  let Bad (k : ℕ) := {ω : Ω | ENNReal.ofReal (Real.exp (r * k)) ≤ B k ω}
  let a (k : ℕ) := D * Real.exp (r / 2) * ((k : ℝ) + 1) ^ 2 * Real.exp (-(r / 2) * k)
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hBad (k : ℕ) : μ (Bad k) ≤ ENNReal.ofReal (a k) := calc
    _ ≤ (∫⁻ ω, B k ω ∂μ) / ENNReal.ofReal (Real.exp (r * k)) :=
      meas_ge_le_lintegral_div (hB k).aemeasurable (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D * ((k : ℝ) + 1) ^ 2 * Real.exp (r * ((k : ℝ) + 1) / 2)) /
        ENNReal.ofReal (Real.exp (r * k)) := by
      have h := hEB k
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      congr 1
      rw [mul_div_assoc, ← Real.exp_sub, show r * ((k : ℝ) + 1) / 2 - r * k =
        r / 2 + -(r / 2) * k by ring, Real.exp_add]
      dsimp only [a]
      ring
  have hSum : Summable a := by
    have hr' : 0 < r / 2 := half_pos hr
    have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * Real.exp (-(r / 2) * k)) :=
      Real.summable_pow_mul_exp_neg_nat_mul 2 hr'
    have h1 : Summable (fun k : ℕ => (k : ℝ) * Real.exp (-(r / 2) * k)) := by
      simpa only [pow_one] using Real.summable_pow_mul_exp_neg_nat_mul 1 hr'
    have h0 : Summable (fun k : ℕ => Real.exp (-(r / 2) * k)) := by
      simpa only [pow_zero, one_mul] using Real.summable_pow_mul_exp_neg_nat_mul 0 hr'
    exact ((((h2.add (h1.mul_left 2)).add h0).mul_left (D * Real.exp (r / 2)))).congr fun k => by dsimp [a]; ring
  have hBC : (∑' k, μ (Bad k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hSum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hBC, hDom] with ω hω hξ
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine ⟨Real.exp ((M : ℝ) + 1), Real.one_lt_exp_iff.mpr (by positivity), fun z => ?_⟩
  let k := max M ⌈‖z‖⌉₊
  have hMk : M ≤ k := le_max_left ..
  have hz : ‖z‖ ≤ (k : ℝ) :=
    (Nat.le_ceil ‖z‖).trans (Nat.cast_le.mpr (le_max_right ..))
  have hGood : B k ω ≤ ENNReal.ofReal (Real.exp (r * k)) := (lt_of_not_ge (hM k hMk)).le
  have hpow : ‖ξ ω z‖ ^ r ≤ Real.exp (r * k) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
      ((hξ k z hz).trans hGood)
  have hnorm : ‖ξ ω z‖ ≤ Real.exp (k : ℝ) := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.exp_nonneg _) hr).mp
    rw [← Real.exp_mul, mul_comm]
    exact hpow
  have hk : (k : ℝ) ≤ (M : ℝ) + ‖z‖ + 1 := by
    dsimp only [k]
    rw [Nat.cast_max]
    have hM₀ : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
    exact max_le (by linarith [norm_nonneg z])
      ((Nat.ceil_lt_add_one (norm_nonneg z)).le.trans (by linarith))
  refine hnorm.trans ?_
  rw [← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (norm_nonneg z)]

/-- The boundary integral bound, Markov inequality and Borel–Cantelli part of
Proposition 2.10, for any measurable random entire function. -/
theorem ae_cartwrightExponentialBound_of_complex_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ξ : Ω → ℂ → ℂ}
    (hm : Measurable (Function.uncurry ξ)) (hentire : ∀ᵐ ω ∂μ, Differentiable ℂ (ξ ω))
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hMoment : ∀ z : ℂ, (∫⁻ ω, ENNReal.ofReal (‖ξ ω z‖ ^ r) ∂μ) ≤
      ENNReal.ofReal (D * Real.exp (r * ‖z‖ / 2))) :
    ∀ᵐ ω ∂μ, CartwrightExponentialBound (ξ ω) := by
  let Arc := Ioc (0 : ℝ) (2 * Real.pi)
  let R (k : ℕ) := (k : ℝ) + 1
  let G (k : ℕ) (ω : Ω) (t : ℝ) := ENNReal.ofReal (‖ξ ω (circleMap 0 (R k) t)‖ ^ r)
  let c (k : ℕ) := (2 * (k : ℝ) + 1) / (2 * Real.pi)
  let B (k : ℕ) (ω : Ω) := ENNReal.ofReal (c k) * ∫⁻ t in Arc, G k ω t
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hG (k : ℕ) : Measurable (Function.uncurry (G k)) := by
    have hξ : Measurable (fun p : Ω × ℝ => ξ p.1 (circleMap 0 (R k) p.2)) :=
      hm.comp (measurable_fst.prodMk ((continuous_circleMap_origin (R k)).measurable.comp measurable_snd))
    exact (hξ.norm.pow_const r).ennreal_ofReal
  have hInner (k : ℕ) : Measurable (fun ω => ∫⁻ t in Arc, G k ω t) := (hG k).lintegral_prod_right'
  have hB (k : ℕ) : Measurable (B k) := (hInner k).const_mul _
  have hBoundary k (t : ℝ) : (∫⁻ ω, G k ω t ∂μ) ≤ ENNReal.ofReal (D * Real.exp (r * R k / 2)) := by
    dsimp only [G]
    have h := hMoment (circleMap 0 (R k) t)
    rw [norm_circleMap_zero, abs_of_nonneg (by dsimp [R]; positivity)] at h
    exact h
  have hEB (k : ℕ) : (∫⁻ ω, B k ω ∂μ) ≤ ENNReal.ofReal (D * (2 * (k : ℝ) + 1) * Real.exp (r * R k / 2)) := by
    dsimp only [B]
    rw [lintegral_const_mul _ (hInner k), lintegral_lintegral_swap (hG k).aemeasurable]
    calc
      _ ≤ ENNReal.ofReal (c k) * ∫⁻ _ in Arc, ENNReal.ofReal (D * Real.exp (r * R k / 2)) := by
        have hBound := lintegral_mono (μ := volume.restrict Arc) (hBoundary k)
        gcongr
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        dsimp only [Arc]
        rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg hD.le (Real.exp_nonneg _)),
          ← ENNReal.ofReal_mul (hc k)]
        congr 1
        dsimp only [c]
        field_simp [Real.pi_ne_zero]
  refine ae_cartwrightExponentialBound_of_moment_majorants hr hD hB (fun k => ?_) ?_
  · refine (hEB k).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : 2 * (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD.le) (Real.exp_nonneg _)
  · exact hentire.mono fun ω hω k z hz => normPower_le_boundary_of_poisson hω hr k hz

/-- Proposition 2.10 by the finite and limiting Poisson bounds. -/
theorem proposition2_10_of_coupling {β δ : ℝ}
    {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ} (C : JacobiSecularCoupling β δ P ξ)
    (hP : IsPhaseModel P β δ) (hsharp : theorem2_11) (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P.law, IsCartwright (ξ ω) := by
  have := hP.1
  obtain ⟨D, hD, hMoment⟩ := secular_complex_moment_bound C hsharp hβ hδ hδ (by linarith : δ ≤ 2 * δ)
  refine C.entire.and ?_
  exact (ae_cartwrightExponentialBound_of_complex_moment C.jointlyMeasurable C.entire hδ hD hMoment).and
    (secular_weighted_log_lintegral_lt_top C hP hsharp hβ hδ)

end SineBetaMom

end
