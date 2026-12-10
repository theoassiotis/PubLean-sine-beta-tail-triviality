module

public import SineBetaMom.HyperbolicClockLaplaceTransform
import SineBetaMom.SpectralWeightGammaLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

private noncomputable def unitGammaDensity (c g : ℝ) : ℝ :=
  g ^ (c - 1) * Real.exp (-g) / Real.Gamma c

private theorem gammaPDFReal_eq_unitGammaDensity {c g : ℝ} (hg : 0 < g) :
    gammaPDFReal c 1 g = unitGammaDensity c g := by
  rw [gammaPDFReal, ite_eq_left hg.le, Real.one_rpow, one_mul]
  unfold unitGammaDensity
  ring

private theorem integral_gammaMeasure_eq_unitGammaDensity {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ g, f g ∂gammaMeasure c 1 = ∫ g in Ioi 0, unitGammaDensity c g * f g := by
  rw [gammaMeasure_rate_one_eq_restrict_density, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hc zero_lt_one g),
      smul_eq_mul, gammaPDFReal_eq_unitGammaDensity hg]
  · exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private noncomputable def clockLaplaceODEIntegrand (c s g : ℝ) : ℝ :=
  (1/2) * hyperbolicClockLaplaceKernelD2 s g - c * hyperbolicClockLaplaceKernelD1 s g -
    2 * s * hyperbolicClockLaplaceKernel s g

private noncomputable def clockLaplaceFlux (c s g : ℝ) : ℝ :=
  (2 * s / Real.Gamma c) * (g ^ (c - 1) * Real.exp (-g)) * hyperbolicClockLaplaceKernel s g

private theorem hasDerivAt_clockLaplaceFlux (c s : ℝ) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (clockLaplaceFlux c s) (unitGammaDensity c g * clockLaplaceODEIntegrand c s g) g := by
  have hP : HasDerivAt (fun t : ℝ => t ^ (c - 1))
      ((c - 1) * (g ^ (c - 1) / g)) g := by
    have hPower : g ^ ((c - 1) - 1) = g ^ (c - 1) / g := by
      calc
        _ = g ^ (c - 1) / g ^ (1 : ℝ) := Real.rpow_sub hg _ _
        _ = _ := by rw [Real.rpow_one]
    simpa only [hPower] using Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hg.ne')
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-g)) g := by
    simpa using (hasDerivAt_id g).neg.exp
  have hK : HasDerivAt (hyperbolicClockLaplaceKernel s)
      ((s / g^2) * hyperbolicClockLaplaceKernel s g) g := by
    convert (((hasDerivAt_id g).inv hg.ne').const_mul s).neg.exp using 1
    · ext t
      simp [hyperbolicClockLaplaceKernel, div_eq_mul_inv]
    · simp only [hyperbolicClockLaplaceKernel, div_eq_mul_inv, Pi.neg_apply, Pi.inv_apply, id_eq]
      ring
  convert ((hP.mul hE).const_mul (2 * s / Real.Gamma c)).mul hK using 1
  · rfl
  · simp only [unitGammaDensity, clockLaplaceODEIntegrand, Pi.mul_apply,
      hyperbolicClockLaplaceKernelD1, hyperbolicClockLaplaceKernelD2]
    field_simp [hg.ne']
    ring

private theorem tendsto_clockLaplaceFlux_atTop (c s : ℝ) :
    Tendsto (clockLaplaceFlux c s) atTop (𝓝 0) := by
  have hW : Tendsto (fun g : ℝ => g ^ (c - 1) * Real.exp (-g)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c - 1) 1 zero_lt_one
  have hK : Tendsto (hyperbolicClockLaplaceKernel s) atTop (𝓝 1) := by
    have hInv : Tendsto (fun g : ℝ => g⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hInv.const_mul s).neg
    change Tendsto (fun g : ℝ => Real.exp (-(s / g))) atTop (𝓝 1)
    simpa [div_eq_mul_inv, Function.comp_def] using h
  change Tendsto (fun g : ℝ => (2 * s / Real.Gamma c) *
    (g ^ (c - 1) * Real.exp (-g)) * hyperbolicClockLaplaceKernel s g) atTop (𝓝 0)
  simpa using (hW.const_mul (2 * s / Real.Gamma c)).mul hK

private theorem tendsto_clockLaplaceFlux_nhdsGT_zero (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (clockLaplaceFlux c s) (𝓝[>] 0) (𝓝 0) := by
  have hPow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - c) s hs).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hExp : Tendsto (fun g : ℝ => Real.exp (-g)) (𝓝[>] 0) (𝓝 1) := by
    have hNeg : Tendsto (fun g : ℝ => -g) (𝓝[>] 0) (𝓝 (- (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_neg.continuousAt.tendsto
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hNeg
  have h := ((hPow.mul hExp).const_mul (2 * s / Real.Gamma c))
  rw [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hp : g⁻¹ ^ (1-c) = g ^ (c-1) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  simp only [Function.comp_def, hp, clockLaplaceFlux, hyperbolicClockLaplaceKernel, div_eq_mul_inv, neg_mul]
  ring

private theorem abs_clockLaplaceODEIntegrand_le {c s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) :
    |clockLaplaceODEIntegrand c s g| ≤ 6 + 2 * |c| + 2 * s := by
  have h0 : |hyperbolicClockLaplaceKernel s g| ≤ 1 := by
    rw [abs_of_nonneg (hyperbolicClockLaplaceKernel_pos s g).le]
    exact hyperbolicClockLaplaceKernel_le_one hs hg
  have h1 := abs_hyperbolicClockLaplaceKernelD1_le hs hg
  have h2 := abs_hyperbolicClockLaplaceKernelD2_le hs hg
  unfold clockLaplaceODEIntegrand
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_nonneg hs]
  calc
    _ ≤ (1/2 : ℝ) * 12 + |c| * 2 + 2 * s * 1 := by gcongr
    _ = _ := by ring

private theorem integrableOn_unitGammaDensity_mul_clockLaplaceODEIntegrand {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) :
    IntegrableOn (fun g => unitGammaDensity c g * clockLaplaceODEIntegrand c s g) (Ioi 0) := by
  have hW : IntegrableOn (unitGammaDensity c) (Ioi 0) := by
    change Integrable (fun g => g ^ (c - 1) * Real.exp (-g) / Real.Gamma c)
      ((volume : Measure ℝ).restrict (Ioi 0))
    simpa [mul_comm] using (Real.GammaIntegral_convergent hc).div_const (Real.Gamma c)
  have hWm : Measurable (unitGammaDensity c) :=
    ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).div_const _
  have hHm : Measurable (clockLaplaceODEIntegrand c s) :=
    (((measurable_hyperbolicClockLaplaceKernelD2 s).const_mul (1/2)).sub
      ((measurable_hyperbolicClockLaplaceKernelD1 s).const_mul c)).sub
        ((measurable_hyperbolicClockLaplaceKernel s).const_mul (2*s))
  refine (hW.const_mul (6 + 2 * |c| + 2 * s)).mono' (hWm.mul hHm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
  have hWnon : 0 ≤ unitGammaDensity c g := by
    unfold unitGammaDensity
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hg.le _) (Real.exp_pos _).le) (Real.Gamma_pos_of_pos hc).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hWnon, mul_comm (6 + 2 * |c| + 2 * s)]
  exact mul_le_mul_of_nonneg_left (abs_clockLaplaceODEIntegrand_le hs hg.le) hWnon

private theorem integral_clockLaplaceODEIntegrand_eq_zero {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∫ g, clockLaplaceODEIntegrand c s g ∂gammaMeasure c 1 = 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [clockLaplaceODEIntegrand, hyperbolicClockLaplaceKernelD1, hyperbolicClockLaplaceKernelD2]
  rw [integral_gammaMeasure_eq_unitGammaDensity hc]
  let F (g : ℝ) := unitGammaDensity c g * clockLaplaceODEIntegrand c s g
  have hInt : IntegrableOn F (Ioi 0) :=
    integrableOn_unitGammaDensity_mul_clockLaplaceODEIntegrand hc hs.le
  have hInt' : IntegrableOn (fun g => F g * (1 : ℝ) + clockLaplaceFlux c s g * 0) (Ioi 0) := by
    simpa using hInt
  have hZero : Tendsto (fun g => clockLaplaceFlux c s g * (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_clockLaplaceFlux_nhdsGT_zero c hs
  have hInfty : Tendsto (fun g => clockLaplaceFlux c s g * (1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_clockLaplaceFlux_atTop c s
  have h := integral_Ioi_deriv_mul_eq_sub (u := clockLaplaceFlux c s) (u' := F) (v := fun _ => (1 : ℝ))
    (v' := fun _ => 0) (fun _ hg => hasDerivAt_clockLaplaceFlux c s hg)
    (fun g _ => hasDerivAt_const g (1 : ℝ)) hInt' hZero hInfty
  simpa [F] using h

/-- The unit-rate inverse-gamma Laplace transform solves the killed diffusion
equation for the Brownian log-height with drift (-c). -/
theorem hyperbolicClockLaplace_generator_eq {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    (1/2) * hyperbolicClockLaplaceD2 c rate x - c * hyperbolicClockLaplaceD1 c rate x =
      rate * Real.exp (2 * x) * hyperbolicClockLaplace c rate x := by
  let s := hyperbolicClockLaplaceScale rate x
  have hs : 0 ≤ s :=
    div_nonneg (mul_nonneg hr (Real.exp_pos _).le) (by norm_num)
  have hK0 := integrable_hyperbolicClockLaplaceKernel hc hs
  have hK1 := integrable_hyperbolicClockLaplaceKernelD1 hc hs
  have hK2 := integrable_hyperbolicClockLaplaceKernelD2 hc hs
  have h := integral_clockLaplaceODEIntegrand_eq_zero hc hs
  have hInt : Integrable (fun g =>
      (1/2) * hyperbolicClockLaplaceKernelD2 s g - c * hyperbolicClockLaplaceKernelD1 s g)
        (gammaMeasure c 1) := (hK2.const_mul (1/2)).sub (hK1.const_mul c)
  simp only [clockLaplaceODEIntegrand] at h
  rw [integral_sub hInt (hK0.const_mul (2*s)),
    integral_sub (hK2.const_mul (1/2)) (hK1.const_mul c), integral_const_mul, integral_const_mul,
    integral_const_mul, sub_eq_zero] at h
  have hRate : 2 * s = rate * Real.exp (2*x) := by
    unfold s hyperbolicClockLaplaceScale
    ring
  rw [hRate] at h
  exact h

/-- The same clock equation expressed directly through iterated derivatives. -/
theorem hyperbolicClockLaplace_deriv_generator_eq {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    (1/2) * deriv (deriv (hyperbolicClockLaplace c rate)) x -
      c * deriv (hyperbolicClockLaplace c rate) x =
        rate * Real.exp (2 * x) * hyperbolicClockLaplace c rate x := by
  have hD : deriv (hyperbolicClockLaplace c rate) = hyperbolicClockLaplaceD1 c rate :=
    funext fun x => (hasDerivAt_hyperbolicClockLaplace hc hr x).deriv
  rw [hD, (hasDerivAt_hyperbolicClockLaplaceD1 hc hr x).deriv]
  exact hyperbolicClockLaplace_generator_eq hc hr x


/-- The square of the killing rate times the Laplace solution is uniformly
bounded in the initial log-height. -/
theorem hyperbolicClockLaplace_potential_sq_le {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    (rate * Real.exp (2*x))^2 * hyperbolicClockLaplace c rate x ≤ 8 * ((c+1) * c) := by
  let s := hyperbolicClockLaplaceScale rate x
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hr (Real.exp_pos _).le) (by norm_num)
  have hRate : rate * Real.exp (2*x) = 2*s := by
    unfold s hyperbolicClockLaplaceScale
    ring
  let w := unitGammaDensity c
  let W (g : ℝ) := Real.exp (-g) * g ^ ((c+2)-1) / Real.Gamma c
  have hWI : Integrable W ((volume : Measure ℝ).restrict (Ioi 0)) :=
    (Real.GammaIntegral_convergent (show 0 < c+2 by linarith)).div_const _
  have hWeq {g : ℝ} (hg : 0 < g) : W g = w g * g^2 := by
    unfold W w unitGammaDensity
    rw [show c+2-1 = (c-1) + (2 : ℝ) by ring, Real.rpow_add hg]
    rw [show g ^ (2 : ℝ) = g ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast g 2]
    ring
  have hBound {g : ℝ} (hg : 0 < g) : (2*s)^2 * hyperbolicClockLaplaceKernel s g ≤ 8*g^2 := by
    have h := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial (div_nonneg hs hg.le) 2
    norm_num at h
    have hEq : (2*s)^2 * hyperbolicClockLaplaceKernel s g =
        4*g^2 * ((s/g)^2 * Real.exp (-(s/g))) := by
      unfold hyperbolicClockLaplaceKernel
      field_simp [hg.ne']
      ring
    rw [hEq]
    calc
      _ ≤ 4*g^2 * 2 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hCmp : ∀ᵐ g ∂(volume : Measure ℝ).restrict (Ioi 0),
      (2*s)^2 * (w g * hyperbolicClockLaplaceKernel s g) ≤ 8 * W g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hw : 0 ≤ w g := by
      unfold w unitGammaDensity
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg hg.le _) (Real.exp_pos _).le)
        (Real.Gamma_pos_of_pos hc).le
    rw [hWeq hg]
    calc
      _ = w g * ((2*s)^2 * hyperbolicClockLaplaceKernel s g) := by ring
      _ ≤ w g * (8*g^2) := mul_le_mul_of_nonneg_left (hBound hg) hw
      _ = _ := by ring
  have hI := integral_mono_of_nonneg
    ((ae_restrict_mem measurableSet_Ioi).mono fun g hg => by
      have hw : 0 ≤ w g := by
        unfold w unitGammaDensity
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg hg.le _) (Real.exp_pos _).le)
          (Real.Gamma_pos_of_pos hc).le
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hw (hyperbolicClockLaplaceKernel_pos s g).le))
    (hWI.const_mul 8) hCmp
  rw [hyperbolicClockLaplace, hRate, integral_gammaMeasure_eq_unitGammaDensity hc, ← integral_const_mul]
  refine hI.trans_eq ?_
  rw [integral_const_mul]
  unfold W
  rw [integral_div, ← Real.Gamma_eq_integral (show 0 < c+2 by linarith)]
  rw [show c+2 = (c+1)+1 by ring, Real.Gamma_add_one (show c+1 ≠ 0 by linarith),
    Real.Gamma_add_one hc.ne']
  field_simp [(Real.Gamma_pos_of_pos hc).ne']

end SineBetaMom

end
