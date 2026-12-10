module

public import SineBetaTailTriviality.PhaseRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

/-- The exponential of a real phase, with unit complex modulus. -/
noncomputable def oscillationUnit (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem norm_oscillationUnit (x : ℝ) : ‖oscillationUnit x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem continuous_oscillationUnit : Continuous oscillationUnit := by unfold oscillationUnit; fun_prop

/-- The oscillatory factor from the exact exponential spectral clock. -/
noncomputable def clockOscillation (k r u : ℝ) : ℂ := oscillationUnit (r * Real.exp (k * u))

@[simp] theorem norm_clockOscillation (k r u : ℝ) : ‖clockOscillation k r u‖ = 1 :=
  norm_oscillationUnit _

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_clockOscillation (k r u : ℝ) :
    HasDerivAt (clockOscillation k r)
      (clockOscillation k r u * ((r * (Real.exp (k*u) * k) : ℝ) : ℂ) * Complex.I) u := by
  have he := (((hasDerivAt_id u).const_mul k).exp.const_mul r).ofReal_comp.mul_const Complex.I
  convert! he.cexp using 1; simp only [clockOscillation, oscillationUnit, id_eq, mul_one, mul_assoc]

private theorem hasDerivAt_clockWeight (k u : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp (-k*u) : ℂ))
      ((Real.exp (-k*u) * (-k) : ℝ) : ℂ) u := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id u).const_mul (-k)).exp).ofReal_comp

set_option backward.isDefEq.respectTransparency false in
/-- Deterministic integration by parts removes the nonconstant exponential clock.
There is no stochastic hypothesis in this identity. -/
theorem clockOscillation_integral_identity (k r s t : ℝ) :
    (Complex.I * ((r*k : ℝ) : ℂ)) * (∫ u in s..t, clockOscillation k r u) =
      (Real.exp (-k*t) : ℂ) * clockOscillation k r t -
        (Real.exp (-k*s) : ℂ) * clockOscillation k r s +
        (k : ℂ) * ∫ u in s..t, (Real.exp (-k*u) : ℂ) * clockOscillation k r u := by
  have hw : Continuous (fun u : ℝ => (Real.exp (-k*u) : ℂ)) := by fun_prop
  have hz : Continuous (clockOscillation k r) := by unfold clockOscillation oscillationUnit; fun_prop
  have hw' : Continuous (fun u : ℝ => ((Real.exp (-k*u) * (-k) : ℝ) : ℂ)) := by fun_prop
  have hz' : Continuous (fun u : ℝ =>
      clockOscillation k r u * ((r * (Real.exp (k*u) * k) : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ => hasDerivAt_clockWeight k u)
    (fun u _ => hasDerivAt_clockOscillation k r u)
    (hw'.intervalIntegrable s t) (hz'.intervalIntegrable s t)
  have he (u : ℝ) : (Real.exp (-k*u) : ℂ) *
      (clockOscillation k r u * ((r * (Real.exp (k*u) * k) : ℝ) : ℂ) * Complex.I) =
      (Complex.I * ((r*k : ℝ) : ℂ)) * clockOscillation k r u := by
    have hcancel : (Real.exp (-k*u) : ℂ) * (Real.exp (k*u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    push_cast at hcancel ⊢
    linear_combination (r : ℂ) * (k : ℂ) * Complex.I * clockOscillation k r u * hcancel
  simp_rw [he] at hp
  rw [intervalIntegral.integral_const_mul] at hp
  have hr : (∫ u in s..t, ((Real.exp (-k*u) * (-k) : ℝ) : ℂ) * clockOscillation k r u) =
      -(k : ℂ) * ∫ u in s..t, (Real.exp (-k*u) : ℂ) * clockOscillation k r u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    push_cast
    ring
  rw [hr] at hp
  simpa only [neg_mul, sub_neg_eq_add] using hp

/-- A quantitative deterministic cell bound, uniform in any initial phase. -/
theorem norm_integral_clockOscillation_le {k r s t : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hst : s ≤ t) :
    ‖∫ u in s..t, clockOscillation k r u‖ ≤
      ((2 + k*(t-s)) * Real.exp (-k*s) / k) / r := by
  have hw (u : ℝ) (hu : s ≤ u) : Real.exp (-k*u) ≤ Real.exp (-k*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hInt : ‖∫ u in s..t, (Real.exp (-k*u) : ℂ) * clockOscillation k r u‖ ≤
      Real.exp (-k*s) * (t-s) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
        (fun u hu => by
          rw [norm_mul, norm_clockOscillation, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hw u ((uIoc_of_le hst ▸ hu).1.le))
  have hp := clockOscillation_integral_identity k r s t
  have hLeft : ‖(Complex.I * ((r*k : ℝ) : ℂ)) * (∫ u in s..t, clockOscillation k r u)‖ =
      (r*k) * ‖∫ u in s..t, clockOscillation k r u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos hr hk).le]
  have hBound : (r*k) * ‖∫ u in s..t, clockOscillation k r u‖ ≤
      (2 + k*(t-s)) * Real.exp (-k*s) := by
    rw [← hLeft, hp]
    calc
      _ ≤ ‖(Real.exp (-k*t) : ℂ) * clockOscillation k r t‖ +
          ‖(Real.exp (-k*s) : ℂ) * clockOscillation k r s‖ +
          ‖(k : ℂ) * ∫ u in s..t, (Real.exp (-k*u) : ℂ) * clockOscillation k r u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = Real.exp (-k*t) + Real.exp (-k*s) +
          k * ‖∫ u in s..t, (Real.exp (-k*u) : ℂ) * clockOscillation k r u‖ := by
        simp only [norm_mul, norm_clockOscillation, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hk.le]
      _ ≤ Real.exp (-k*s) + Real.exp (-k*s) + k * (Real.exp (-k*s) * (t-s)) :=
        add_le_add (add_le_add (hw t hst) le_rfl) (mul_le_mul_of_nonneg_left hInt hk.le)
      _ = _ := by ring
  apply (le_div_iff₀ hr).mpr
  apply (le_div_iff₀ hk).mpr
  nlinarith only [hBound]

/-- Every fixed deterministic cell oscillates away at high spectral parameter. -/
theorem tendsto_norm_integral_clockOscillation_zero {k s t : ℝ} (hk : 0 < k) (hst : s ≤ t) :
    Tendsto (fun r : ℝ => ‖∫ u in s..t, clockOscillation k r u‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ => ((2+k*(t-s))*Real.exp (-k*s)/k)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact norm_integral_clockOscillation_le hk hr hst

theorem oscillationUnit_add (x y : ℝ) :
    oscillationUnit (x+y) = oscillationUnit x * oscillationUnit y := by
  simp only [oscillationUnit, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_oscillationUnit_sub_le (x y : ℝ) :
    ‖oscillationUnit x - oscillationUnit y‖ ≤ |x-y| := by
  have hEq : oscillationUnit x - oscillationUnit y =
      oscillationUnit y * (oscillationUnit (x-y) - 1) := by
    rw [mul_sub, mul_one, ← oscillationUnit_add]
    congr 2
    ring
  rw [hEq, norm_mul, norm_oscillationUnit, one_mul]
  simpa only [oscillationUnit, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))

/-- A convenient square-integrable version of Young's inequality on a probability space. -/
theorem integral_abs_le_add_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω, |X ω| ∂μ) ≤ δ + (∫ ω, (X ω)^2 ∂μ)/(4*δ) := by
  have hi : Integrable X μ := hX.integrable (by norm_num)
  have hiSq := hX.integrable_sq
  calc
    _ ≤ ∫ ω, δ + (X ω)^2/(4*δ) ∂μ := by
      apply integral_mono hi.abs ((integrable_const δ).add (hiSq.div_const _))
      intro ω
      change |X ω| ≤ δ + (X ω)^2/(4*δ)
      have hd : (|X ω|-δ)*(4*δ) ≤ (X ω)^2 := by
        nlinarith only [sq_nonneg (|X ω|-2*δ), sq_abs (X ω)]
      have hh := (le_div_iff₀ (by positivity : 0 < 4*δ)).mpr hd
      linarith only [hh]
    _ = _ := by rw [integral_add (integrable_const δ) (hiSq.div_const _), integral_const,
                    integral_div]; simp

open SineBetaMom

/-- An everywhere continuous jointly measurable version of each native phase path.
The exceptional sample set is independent of time. -/
theorem exists_measurable_sinePhase_version {P : PhaseModel} (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) :
    ∃ p : ℝ → P.Sample → ℝ,
      Measurable (fun z : P.Sample × ℝ => p z.2 z.1) ∧
      (∀ ω, Continuous (fun t => p t ω)) ∧
      ∀ᵐ ω ∂P.law, ∀ t, p t ω = P.phase r t ω := by
  have hC := (hS r).2.1.mono fun _ hw => hw.1
  obtain ⟨s, hμ, hs, hsub⟩ := hC.exists_measurable_mem
  classical
  let p (t : ℝ) := s.piecewise (P.phase r t) (fun _ => 0)
  have hpC (ω : P.Sample) : Continuous (fun t => p t ω) := by
    by_cases hω : ω ∈ s
    · simpa only [p, piecewise_eq_of_mem _ _ _ hω] using hsub ω hω
    · simp only [p, piecewise_eq_of_notMem _ _ _ hω, continuous_const]
  have hp : Measurable (Function.uncurry p) := by
    apply measurable_uncurry_of_continuous_of_measurable hpC
    exact fun t => (((hS r).1 t).mono (noisePast_le_space hN t) le_rfl).piecewise hs
      measurable_const
  refine ⟨p, hp.comp measurable_swap, hpC, ?_⟩
  filter_upwards [hμ] with ω hω
  exact fun t => piecewise_eq_of_mem _ _ _ hω


/-- The time integral of a complex unit phase on a fixed interval. -/
noncomputable def phaseOscillatoryIntegral {Ω : Type*} (p : ℝ → Ω → ℝ)
    (a b : ℝ) (ω : Ω) : ℂ := ∫ u in a..b, oscillationUnit (p u ω)

/-- The exact drift-subtracted increment for a process with exponential clock. -/
noncomputable def phaseClockResidual {Ω : Type*} (p : ℝ → Ω → ℝ) (k r a u : ℝ) (ω : Ω) : ℝ :=
  p u ω - p a ω - r * (Real.exp (k*u)-Real.exp (k*a))

@[simp] theorem norm_phaseOscillatoryIntegral_le {Ω : Type*} (p : ℝ → Ω → ℝ)
    (a b : ℝ) (ω : Ω) : ‖phaseOscillatoryIntegral p a b ω‖ ≤ |b-a| := by
  simpa only [phaseOscillatoryIntegral, one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 1) (fun u _ => (norm_oscillationUnit (p u ω)).le)

/-- Joint measurability suffices for the time integral, including without continuous paths. -/
theorem measurable_phaseOscillatoryIntegral {Ω : Type*} [MeasurableSpace Ω]
    {p : ℝ → Ω → ℝ} (hp : Measurable (fun z : Ω × ℝ => p z.2 z.1)) (a b : ℝ) :
    Measurable (phaseOscillatoryIntegral p a b) := by
  have hz := continuous_oscillationUnit.measurable.comp hp
  change Measurable (fun ω => (∫ u in Ioc a b, oscillationUnit (p u ω)) -
    (∫ u in Ioc b a, oscillationUnit (p u ω)))
  exact hz.stronglyMeasurable.integral_prod_right'.measurable.sub
    hz.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_phaseOscillatoryIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ → Ω → ℝ}
    (hp : Measurable (fun z : Ω × ℝ => p z.2 z.1)) (a b : ℝ) :
    Integrable (phaseOscillatoryIntegral p a b) μ :=
  (integrable_const |b-a|).mono' (measurable_phaseOscillatoryIntegral hp a b).aestronglyMeasurable
    (Eventually.of_forall (norm_phaseOscillatoryIntegral_le p a b))

/-- Freezing the random phase at a cell endpoint has a uniformly small mean error.
Only a second-moment estimate for the actual centered increments is used. -/
theorem phase_cell_freezing_L1_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ → Ω → ℝ}
    (hp : Measurable (fun z : Ω × ℝ => p z.2 z.1)) {k r a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hres : ∀ u ∈ Icc a b,
      MemLp (phaseClockResidual p k r a u) 2 μ ∧
      (∫ ω, (phaseClockResidual p k r a u ω)^2 ∂μ) ≤ 4*(u-a)) :
    (∫ ω, ‖phaseOscillatoryIntegral p a b ω -
      oscillationUnit (p a ω-r*Real.exp (k*a)) *
        (∫ u in a..b, clockOscillation k r u)‖ ∂μ) ≤
      (δ+(b-a)/δ)*(b-a) := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let E : Ω × ℝ → ℂ := fun z => oscillationUnit (p z.2 z.1) -
    oscillationUnit (p a z.1-r*Real.exp (k*a)) * clockOscillation k r z.2
  have hpa : Measurable (fun ω => p a ω) := hp.comp (measurable_id.prodMk measurable_const)
  have hEM : Measurable E := by
    have hz : Measurable (fun u => clockOscillation k r u) := by
      unfold clockOscillation
      exact continuous_oscillationUnit.measurable.comp (by fun_prop)
    exact (continuous_oscillationUnit.measurable.comp hp).sub
      ((continuous_oscillationUnit.measurable.comp
        ((hpa.comp measurable_fst).sub_const _)).mul (hz.comp measurable_snd))
  have hEb (z : Ω × ℝ) : ‖E z‖ ≤ 2 := by
    dsimp [E]
    calc
      _ ≤ ‖oscillationUnit (p z.2 z.1)‖ +
        ‖oscillationUnit (p a z.1-r*Real.exp (k*a))*clockOscillation k r z.2‖ := norm_sub_le _ _
      _ = 2 := by simp only [norm_mul, norm_oscillationUnit, norm_clockOscillation]; norm_num
  have hEI : Integrable E (μ.prod ν) :=
    (integrable_const (2 : ℝ)).mono' hEM.aestronglyMeasurable (Eventually.of_forall hEb)
  have hEsec (u : ℝ) : Integrable (fun ω => E (ω,u)) μ :=
    (integrable_const (2 : ℝ)).mono'
      (hEM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => hEb (ω,u))
  have hpoint (u : ℝ) (hu : u ∈ Icc a b) :
      (∫ ω, ‖E (ω,u)‖ ∂μ) ≤ δ+(b-a)/δ := by
    have hs := (hres u hu).1
    calc
      _ ≤ ∫ ω, |phaseClockResidual p k r a u ω| ∂μ := by
        apply integral_mono (hEsec u).norm (hs.integrable (by norm_num)).abs
        intro ω
        dsimp only [E, clockOscillation]
        rw [← oscillationUnit_add]
        have hL := norm_oscillationUnit_sub_le (p u ω)
          (p a ω-r*Real.exp (k*a)+r*Real.exp (k*u))
        convert hL using 1; simp only [phaseClockResidual]; congr 1; ring
      _ ≤ δ+(∫ ω, (phaseClockResidual p k r a u ω)^2 ∂μ)/(4*δ) :=
        integral_abs_le_add_integral_sq_div hs hδ
      _ ≤ δ+(b-a)/δ := by
        apply add_le_add le_rfl
        apply (div_le_div_iff₀ (by positivity : 0 < 4*δ) hδ).mpr
        have hv := (hres u hu).2
        calc
          _ ≤ (4*(u-a))*δ := mul_le_mul_of_nonneg_right hv hδ.le
          _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) hδ.le]
  have hEq (ω : Ω) :
      phaseOscillatoryIntegral p a b ω - oscillationUnit (p a ω-r*Real.exp (k*a)) *
        (∫ u in a..b, clockOscillation k r u) = ∫ u, E (ω,u) ∂ν := by
    have hPI : Integrable (fun u => oscillationUnit (p u ω)) ν :=
      (integrable_const (1 : ℝ)).mono'
        ((continuous_oscillationUnit.measurable.comp hp).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun u => (norm_oscillationUnit (p u ω)).le)
    have hZI : Integrable (clockOscillation k r) ν :=
      (integrable_const (1 : ℝ)).mono' (by unfold clockOscillation oscillationUnit; fun_prop)
        (Eventually.of_forall fun u => (norm_clockOscillation k r u).le)
    rw [phaseOscillatoryIntegral, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    dsimp only [E]
    rw [integral_sub hPI (hZI.const_mul _), integral_const_mul]
  calc
    _ = ∫ ω, ‖∫ u, E (ω,u) ∂ν‖ ∂μ := integral_congr_ae (Eventually.of_forall fun ω => by rw [hEq])
    _ ≤ ∫ ω, ∫ u, ‖E (ω,u)‖ ∂ν ∂μ := by
      apply integral_mono hEI.integral_prod_left.norm hEI.norm.integral_prod_left
      exact fun ω => norm_integral_le_integral_norm _
    _ = ∫ u, ∫ ω, ‖E (ω,u)‖ ∂μ ∂ν := integral_integral_swap hEI.norm
    _ ≤ ∫ _, δ+(b-a)/δ ∂ν := by
      apply integral_mono_ae hEI.norm.integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hpoint u ⟨hu.1.le, hu.2⟩
    _ = (δ+(b-a)/δ)*(b-a) := by
      simp only [integral_const, smul_eq_mul, ν, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal
        (sub_nonneg.mpr hab), measureReal_def]
      ring


/-- A finite partition estimate separates deterministic oscillation from a uniform
error controlled by the maximal time step. -/
theorem phase_partition_L1_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ → Ω → ℝ}
    (hp : Measurable (fun z : Ω × ℝ => p z.2 z.1)) {k r δ h : ℝ}
    (hδ : 0 < δ) (τ : ℕ → ℝ) (hτ : Monotone τ) (n : ℕ)
    (hstep : ∀ i < n, τ (i+1)-τ i ≤ h)
    (hres : ∀ i < n, ∀ u ∈ Icc (τ i) (τ (i+1)),
      MemLp (phaseClockResidual p k r (τ i) u) 2 μ ∧
      (∫ ω, (phaseClockResidual p k r (τ i) u ω)^2 ∂μ) ≤ 4*(u-τ i)) :
    (∫ ω, ‖phaseOscillatoryIntegral p (τ 0) (τ n) ω‖ ∂μ) ≤
      (∑ i ∈ Finset.range n, ‖∫ u in τ i..τ (i+1), clockOscillation k r u‖) +
        (δ+h/δ)*(τ n-τ 0) := by
  have hPI (i : ℕ) := integrable_phaseOscillatoryIntegral (μ := μ) hp (τ i) (τ (i+1))
  have hEq (ω : Ω) : phaseOscillatoryIntegral p (τ 0) (τ n) ω =
      ∑ i ∈ Finset.range n, phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω := by
    symm
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro i hi
    have hm : Measurable (fun u => oscillationUnit (p u ω)) :=
      (continuous_oscillationUnit.measurable.comp hp).comp (measurable_const.prodMk measurable_id)
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ (Nat.le_succ i))).mpr
    exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun u => (norm_oscillationUnit (p u ω)).le)
  have hcell (i : ℕ) (hi : i < n) :
      (∫ ω, ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω‖ ∂μ) ≤
      ‖∫ u in τ i..τ (i+1), clockOscillation k r u‖ +
        (δ+h/δ)*(τ (i+1)-τ i) := by
    let J := ∫ u in τ i..τ (i+1), clockOscillation k r u
    let A : Ω → ℂ := fun ω => oscillationUnit (p (τ i) ω-r*Real.exp (k*τ i))*J
    have hAM : Measurable A := by
      apply Measurable.mul_const
      exact continuous_oscillationUnit.measurable.comp
        ((hp.comp (measurable_id.prodMk measurable_const)).sub_const _)
    have hAI : Integrable A μ :=
      (integrable_const ‖J‖).mono' hAM.aestronglyMeasurable
        (Eventually.of_forall fun ω => by simp only [A, norm_mul, norm_oscillationUnit, one_mul, le_refl])
    have hA (ω : Ω) : ‖A ω‖ = ‖J‖ := by simp only [A, norm_mul, norm_oscillationUnit, one_mul]
    have hDI : Integrable (fun ω => phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω) μ := by
      convert! (hPI i).sub hAI
    calc
      _ ≤ ∫ ω, ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω‖+‖J‖ ∂μ := by
        apply integral_mono (hPI i).norm (((hPI i).sub hAI).norm.add (integrable_const _))
        intro ω
        change ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω‖ ≤
          ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω‖+‖J‖
        calc
          _ = ‖(phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω)+A ω‖ := by congr 1; abel
          _ ≤ _ := by
            simpa only [hA] using (norm_add_le
              (phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω) (A ω))
      _ = (∫ ω, ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω-A ω‖ ∂μ)+‖J‖ := by
        rw [integral_add hDI.norm (integrable_const _)]; simp
      _ ≤ (δ+(τ (i+1)-τ i)/δ)*(τ (i+1)-τ i)+‖J‖ :=
        add_le_add (phase_cell_freezing_L1_le hp (hτ (Nat.le_succ i)) hδ (hres i hi)) le_rfl
      _ ≤ _ := by
        have hb : (τ (i+1)-τ i)/δ ≤ h/δ := div_le_div_of_nonneg_right (hstep i hi) hδ.le
        have hd : 0 ≤ τ (i+1)-τ i := sub_nonneg.mpr (hτ (Nat.le_succ i))
        have hc : (δ+(τ (i+1)-τ i)/δ)*(τ (i+1)-τ i) ≤
            (δ+h/δ)*(τ (i+1)-τ i) :=
          mul_le_mul_of_nonneg_right (add_le_add (le_refl δ) hb) hd
        dsimp only [J]
        linarith only [hc]
  calc
    _ ≤ ∫ ω, ∑ i ∈ Finset.range n, ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω‖ ∂μ := by
      apply integral_mono (integrable_phaseOscillatoryIntegral hp (τ 0) (τ n)).norm
        (integrable_finsetSum _ fun i _ => (hPI i).norm)
      intro ω
      change ‖phaseOscillatoryIntegral p (τ 0) (τ n) ω‖ ≤ _
      rw [hEq]
      exact norm_sum_le _ _
    _ = ∑ i ∈ Finset.range n, ∫ ω, ‖phaseOscillatoryIntegral p (τ i) (τ (i+1)) ω‖ ∂μ :=
      integral_finsetSum _ (fun i _ => (hPI i).norm)
    _ ≤ ∑ i ∈ Finset.range n, (‖∫ u in τ i..τ (i+1), clockOscillation k r u‖+
        (δ+h/δ)*(τ (i+1)-τ i)) :=
      Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]


/-- High-frequency oscillation from a native-size centered-increment bound.
This proof uses only finite time partitions, deterministic integration by parts,
and Fubini's theorem. -/
theorem tendsto_integral_norm_phaseOscillatoryIntegral_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ → Ω → ℝ} (hp : ∀ r, Measurable (fun z : Ω × ℝ => p r z.2 z.1))
    {k a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    (hres : ∀ r s t, s ≤ t →
      MemLp (phaseClockResidual (p r) k r s t) 2 μ ∧
      (∫ ω, (phaseClockResidual (p r) k r s t ω)^2 ∂μ) ≤ 4*(t-s)) :
    Tendsto (fun r : ℝ => ∫ ω, ‖phaseOscillatoryIntegral (p r) a b ω‖ ∂μ)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    exact Eventually.of_forall fun r => hc.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro ε hε
    let L := b-a
    have hL : 0 ≤ L := sub_nonneg.mpr hab
    let δ := ε/(4*(L+1))
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hδeq : δ*(4*(L+1)) = ε := by
      dsimp only [δ]
      field_simp
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (L/δ^2))
    have hn1 : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have hnpos : 0 < (n : ℝ) := lt_trans (by norm_num) hn1
    have hn0 : n ≠ 0 := by exact_mod_cast ne_of_gt hnpos
    have hnδ : L/δ^2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hmesh : L/(n : ℝ) < δ^2 := by
      apply (div_lt_iff₀ hnpos).mpr
      have hh := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hnδ
      nlinarith only [hh]
    let τ : ℕ → ℝ := fun i => a+(i : ℝ)*(L/(n : ℝ))
    have hτ : Monotone τ := by
      intro i j hij
      dsimp only [τ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity))
    have hτ0 : τ 0 = a := by simp [τ]
    have hτn : τ n = b := by dsimp only [τ, L]; field_simp; ring
    have hstep (i : ℕ) : τ (i+1)-τ i = L/(n : ℝ) := by
      dsimp only [τ]
      push_cast
      ring
    have herror : (δ+(L/(n : ℝ))/δ)*L < ε/2 := by
      have hh : (L/(n : ℝ))/δ ≤ δ := (div_le_iff₀ hδ).mpr (by nlinarith only [hmesh])
      have hh' := mul_le_mul_of_nonneg_right (add_le_add (le_refl δ) hh) hL
      nlinarith only [hh', hδeq, hδ]
    have hlim : Tendsto (fun r : ℝ => ∑ i ∈ Finset.range n,
        ‖∫ u in τ i..τ (i+1), clockOscillation k r u‖) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range n)
        (fun i _ => tendsto_norm_integral_clockOscillation_zero hk (hτ (Nat.le_succ i)))
    filter_upwards [hlim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε/2))] with r hr
    have hBound := phase_partition_L1_le (hp r) hδ τ hτ n
      (fun i _ => (hstep i).le) (fun i _ u hu => hres r (τ i) u hu.1)
    rw [hτ0, hτn] at hBound
    change (∫ ω, ‖phaseOscillatoryIntegral (p r) a b ω‖ ∂μ) < ε
    dsimp only [L] at herror
    linarith only [hBound, herror, hr]


/-- The actual, unmodified native phase time integral is measurable up to a null set. -/
theorem aestronglyMeasurable_sinePhaseOscillatoryIntegral {P : PhaseModel}
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r a b : ℝ) :
    AEStronglyMeasurable (phaseOscillatoryIntegral (P.phase r) a b) P.law := by
  obtain ⟨p, hp, _, heq⟩ := exists_measurable_sinePhase_version hN hS r
  apply (measurable_phaseOscillatoryIntegral hp a b).aestronglyMeasurable.congr
  filter_upwards [heq] with ω hω
  simp only [phaseOscillatoryIntegral, hω]

/-- The high-frequency drift estimate for the native sine phase, in mean norm. -/
theorem sinePhase_oscillatoryIntegral_tendsto_L1_zero {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β a b : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    Tendsto (fun r : ℝ => ∫ ω, ‖phaseOscillatoryIntegral (P.phase r) a b ω‖ ∂P.law)
      atTop (𝓝 0) := by
  choose p hp _ heq using fun r => exists_measurable_sinePhase_version hN hS r
  have hres (r s t : ℝ) (hst : s ≤ t) :
      MemLp (phaseClockResidual (p r) (β/4) r s t) 2 P.law ∧
      (∫ ω, (phaseClockResidual (p r) (β/4) r s t ω)^2 ∂P.law) ≤ 4*(t-s) := by
    have h := sinePhaseCenteredIncrement_memLp_and_integral_sq_le hN (r := r) hS hst
    have he : phaseClockResidual (p r) (β/4) r s t =ᵐ[P.law]
        sinePhaseCenteredIncrement P β r s t := by
      filter_upwards [heq r] with ω hω
      simp only [phaseClockResidual, sinePhaseCenteredIncrement, hω]
      rw [show β/4*t = β*t/4 by ring, show β/4*s = β*s/4 by ring]
    refine ⟨(memLp_congr_ae he).mpr h.1, ?_⟩
    have hSq : (∫ ω, (phaseClockResidual (p r) (β/4) r s t ω)^2 ∂P.law) =
        ∫ ω, (sinePhaseCenteredIncrement P β r s t ω)^2 ∂P.law :=
      integral_congr_ae (he.mono fun ω hω => congrArg (fun z : ℝ => z^2) hω)
    rw [hSq]
    exact h.2
  have hlim := tendsto_integral_norm_phaseOscillatoryIntegral_zero hp
    (show 0 < β/4 by positivity) hab hres
  apply hlim.congr
  intro r
  apply integral_congr_ae
  filter_upwards [heq r] with ω hω
  simp only [phaseOscillatoryIntegral, hω]

/-- Boundedness of the time integral upgrades the native estimate to mean square. -/
theorem sinePhase_oscillatoryIntegral_tendsto_L2_sq_zero {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β a b : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    Tendsto (fun r : ℝ => ∫ ω, ‖phaseOscillatoryIntegral (P.phase r) a b ω‖^2 ∂P.law)
      atTop (𝓝 0) := by
  have hL1 := sinePhase_oscillatoryIntegral_tendsto_L1_zero hN hβ hS hab
  have hlim : Tendsto (fun r : ℝ => |b-a| *
      (∫ ω, ‖phaseOscillatoryIntegral (P.phase r) a b ω‖ ∂P.law)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL1.const_mul |b-a|
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) _ hlim
  apply Eventually.of_forall
  intro r
  have hm := aestronglyMeasurable_sinePhaseOscillatoryIntegral hN hS r a b
  have hLp : MemLp (fun ω => ‖phaseOscillatoryIntegral (P.phase r) a b ω‖) 2 P.law :=
    MemLp.of_bound hm.norm |b-a| (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_phaseOscillatoryIntegral_le _ _ _ _)
  calc
    _ ≤ ∫ ω, |b-a| * ‖phaseOscillatoryIntegral (P.phase r) a b ω‖ ∂P.law := by
      apply integral_mono hLp.integrable_sq ((hLp.integrable (by norm_num)).const_mul _)
      intro ω
      change ‖phaseOscillatoryIntegral (P.phase r) a b ω‖^2 ≤ _
      have hh := norm_phaseOscillatoryIntegral_le (P.phase r) a b ω
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
        (norm_nonneg (phaseOscillatoryIntegral (P.phase r) a b ω))]
    _ = _ := integral_const_mul _ _

/-- An ENNReal version matching the native SDE's L² convergence convention. -/
theorem sinePhase_oscillatoryIntegral_tendsto_lintegral_sq_zero {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β a b : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0) (hab : a ≤ b) :
    Tendsto (fun r : ℝ => ∫⁻ ω,
      ENNReal.ofReal (‖phaseOscillatoryIntegral (P.phase r) a b ω‖^2) ∂P.law)
      atTop (𝓝 0) := by
  have hlim := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
    (sinePhase_oscillatoryIntegral_tendsto_L2_sq_zero hN hβ hS hab)
  simp only [ENNReal.ofReal_zero] at hlim
  apply hlim.congr
  intro r
  have hm := aestronglyMeasurable_sinePhaseOscillatoryIntegral hN hS r a b
  have hLp : MemLp (fun ω => ‖phaseOscillatoryIntegral (P.phase r) a b ω‖) 2 P.law :=
    MemLp.of_bound hm.norm |b-a| (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_phaseOscillatoryIntegral_le _ _ _ _)
  exact ofReal_integral_eq_lintegral_ofReal hLp.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)

end SineBetaTailTriviality
end
