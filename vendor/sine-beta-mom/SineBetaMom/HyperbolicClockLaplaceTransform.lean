module

public import SineBetaMom.HyperbolicClockLaplaceKernel
public import Mathlib.Probability.Distributions.Gamma
import SineBetaMom.SpectralWeightGammaLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

/-- The proposed Laplace transform of the total variance clock started
at log-height (x), with inverse clock (2G), (G) gamma of shape (c)
and unit rate. -/
noncomputable def hyperbolicClockLaplace (c rate x : ℝ) : ℝ :=
  ∫ g, hyperbolicClockLaplaceKernel (hyperbolicClockLaplaceScale rate x) g ∂gammaMeasure c 1

noncomputable def hyperbolicClockLaplaceD1 (c rate x : ℝ) : ℝ :=
  ∫ g, hyperbolicClockLaplaceKernelD1 (hyperbolicClockLaplaceScale rate x) g ∂gammaMeasure c 1

noncomputable def hyperbolicClockLaplaceD2 (c rate x : ℝ) : ℝ :=
  ∫ g, hyperbolicClockLaplaceKernelD2 (hyperbolicClockLaplaceScale rate x) g ∂gammaMeasure c 1

noncomputable def hyperbolicClockLaplaceD3 (c rate x : ℝ) : ℝ :=
  ∫ g, hyperbolicClockLaplaceKernelD3 (hyperbolicClockLaplaceScale rate x) g ∂gammaMeasure c 1

theorem ae_pos_gammaMeasure_rate_one (c : ℝ) : ∀ᵐ g ∂gammaMeasure c 1, 0 < g := by
  rw [gammaMeasure_rate_one_eq_restrict_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem hyperbolicClockLaplaceScale_nonneg {rate : ℝ} (hr : 0 ≤ rate) (x : ℝ) :
    0 ≤ hyperbolicClockLaplaceScale rate x := by
  unfold hyperbolicClockLaplaceScale
  positivity

theorem measurable_hyperbolicClockLaplaceKernel (s : ℝ) :
    Measurable (hyperbolicClockLaplaceKernel s) :=
  Real.continuous_exp.measurable.comp (measurable_const.div measurable_id).neg

theorem measurable_hyperbolicClockLaplaceKernelD1 (s : ℝ) :
    Measurable (hyperbolicClockLaplaceKernelD1 s) :=
  ((measurable_const.div measurable_id).const_mul _).mul (measurable_hyperbolicClockLaplaceKernel s)

theorem measurable_hyperbolicClockLaplaceKernelD2 (s : ℝ) :
    Measurable (hyperbolicClockLaplaceKernelD2 s) :=
  let h : Measurable fun g : ℝ => s / g := measurable_const.div measurable_id
  (((h.pow_const (2 : ℕ)).sub h).const_mul 4).mul (measurable_hyperbolicClockLaplaceKernel s)

theorem measurable_hyperbolicClockLaplaceKernelD3 (s : ℝ) :
    Measurable (hyperbolicClockLaplaceKernelD3 s) :=
  let h : Measurable fun g : ℝ => s / g := measurable_const.div measurable_id
  ((((h.pow_const (3 : ℕ)).const_mul (-8)).add
    ((h.pow_const (2 : ℕ)).const_mul 24)).sub (h.const_mul 8)).mul
      (measurable_hyperbolicClockLaplaceKernel s)

private theorem integrable_gammaMeasure_rate_one_of_bound {c C : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : Measurable f) (hC : ∀ g > 0, |f g| ≤ C) : Integrable f (gammaMeasure c 1) := by
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    ((ae_pos_gammaMeasure_rate_one c).mono fun g hg => hC g hg)

theorem integrable_hyperbolicClockLaplaceKernel {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    Integrable (hyperbolicClockLaplaceKernel s) (gammaMeasure c 1) :=
  integrable_gammaMeasure_rate_one_of_bound hc (measurable_hyperbolicClockLaplaceKernel s)
    (fun g hg => (abs_of_nonneg (hyperbolicClockLaplaceKernel_pos s g).le).trans_le
      (hyperbolicClockLaplaceKernel_le_one hs hg.le))

theorem integrable_hyperbolicClockLaplaceKernelD1 {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    Integrable (hyperbolicClockLaplaceKernelD1 s) (gammaMeasure c 1) :=
  integrable_gammaMeasure_rate_one_of_bound hc (measurable_hyperbolicClockLaplaceKernelD1 s)
    (fun _ hg => abs_hyperbolicClockLaplaceKernelD1_le hs hg.le)

theorem integrable_hyperbolicClockLaplaceKernelD2 {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    Integrable (hyperbolicClockLaplaceKernelD2 s) (gammaMeasure c 1) :=
  integrable_gammaMeasure_rate_one_of_bound hc (measurable_hyperbolicClockLaplaceKernelD2 s)
    (fun _ hg => abs_hyperbolicClockLaplaceKernelD2_le hs hg.le)

private theorem hasDerivAt_integral_gammaMeasure_rate_one {c C : ℝ} (hc : 0 < c)
    {F G : ℝ → ℝ → ℝ} (hF : ∀ x, Measurable (F x)) (hG : ∀ x, Measurable (G x))
    (hInt : ∀ x, Integrable (F x) (gammaMeasure c 1))
    (hBound : ∀ x g, 0 < g → |G x g| ≤ C) (hDeriv : ∀ x g, HasDerivAt (F · g) (G x g) x)
    (x : ℝ) :
    HasDerivAt (fun y => ∫ g, F y g ∂gammaMeasure c 1) (∫ g, G x g ∂gammaMeasure c 1) x := by
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) (hInt x)
    (hG x).aestronglyMeasurable
    ((ae_pos_gammaMeasure_rate_one c).mono fun g hg y _ => hBound y g hg) (integrable_const C)
    (Eventually.of_forall fun g y _ => hDeriv y g)).2

theorem hasDerivAt_hyperbolicClockLaplace {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    HasDerivAt (hyperbolicClockLaplace c rate) (hyperbolicClockLaplaceD1 c rate x) x :=
  hasDerivAt_integral_gammaMeasure_rate_one hc
    (fun x => measurable_hyperbolicClockLaplaceKernel (hyperbolicClockLaplaceScale rate x))
    (fun x => measurable_hyperbolicClockLaplaceKernelD1 (hyperbolicClockLaplaceScale rate x))
    (fun x => integrable_hyperbolicClockLaplaceKernel hc (hyperbolicClockLaplaceScale_nonneg hr x))
    (fun x _ hg => abs_hyperbolicClockLaplaceKernelD1_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)
    (hasDerivAt_hyperbolicClockLaplaceKernel rate) x

theorem hasDerivAt_hyperbolicClockLaplaceD1 {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    HasDerivAt (hyperbolicClockLaplaceD1 c rate) (hyperbolicClockLaplaceD2 c rate x) x :=
  hasDerivAt_integral_gammaMeasure_rate_one hc
    (fun x => measurable_hyperbolicClockLaplaceKernelD1 (hyperbolicClockLaplaceScale rate x))
    (fun x => measurable_hyperbolicClockLaplaceKernelD2 (hyperbolicClockLaplaceScale rate x))
    (fun x => integrable_hyperbolicClockLaplaceKernelD1 hc (hyperbolicClockLaplaceScale_nonneg hr x))
    (fun x _ hg => abs_hyperbolicClockLaplaceKernelD2_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)
    (hasDerivAt_hyperbolicClockLaplaceKernelD1 rate) x

theorem hasDerivAt_hyperbolicClockLaplaceD2 {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    HasDerivAt (hyperbolicClockLaplaceD2 c rate) (hyperbolicClockLaplaceD3 c rate x) x :=
  hasDerivAt_integral_gammaMeasure_rate_one hc
    (fun x => measurable_hyperbolicClockLaplaceKernelD2 (hyperbolicClockLaplaceScale rate x))
    (fun x => measurable_hyperbolicClockLaplaceKernelD3 (hyperbolicClockLaplaceScale rate x))
    (fun x => integrable_hyperbolicClockLaplaceKernelD2 hc (hyperbolicClockLaplaceScale_nonneg hr x))
    (fun x _ hg => abs_hyperbolicClockLaplaceKernelD3_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)
    (hasDerivAt_hyperbolicClockLaplaceKernelD2 rate) x

private theorem abs_integral_gammaMeasure_rate_one_le {c C : ℝ} (hc : 0 < c)
    {f : ℝ → ℝ} (hf : Measurable f) (hC : ∀ g > 0, |f g| ≤ C) :
    |∫ g, f g ∂gammaMeasure c 1| ≤ C := by
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  have hInt := integrable_gammaMeasure_rate_one_of_bound hc hf hC
  calc
    _ ≤ ∫ g, |f g| ∂gammaMeasure c 1 := abs_integral_le_integral_abs
    _ ≤ ∫ _g, C ∂gammaMeasure c 1 := integral_mono_ae hInt.abs (integrable_const C)
      ((ae_pos_gammaMeasure_rate_one c).mono fun _ hg => hC _ hg)
    _ = C := by simp

theorem hyperbolicClockLaplace_mem_Icc {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    hyperbolicClockLaplace c rate x ∈ Icc (0 : ℝ) 1 := by
  have hNon : 0 ≤ hyperbolicClockLaplace c rate x :=
    integral_nonneg fun g => (hyperbolicClockLaplaceKernel_pos _ g).le
  refine ⟨hNon, le_trans (le_abs_self _) ?_⟩
  exact abs_integral_gammaMeasure_rate_one_le hc (measurable_hyperbolicClockLaplaceKernel _)
    (fun g hg => (abs_of_nonneg (hyperbolicClockLaplaceKernel_pos _ g).le).trans_le
      (hyperbolicClockLaplaceKernel_le_one (hyperbolicClockLaplaceScale_nonneg hr x) hg.le))

theorem abs_hyperbolicClockLaplaceD1_le {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    |hyperbolicClockLaplaceD1 c rate x| ≤ 2 :=
  abs_integral_gammaMeasure_rate_one_le hc (measurable_hyperbolicClockLaplaceKernelD1 _)
    (fun _ hg => abs_hyperbolicClockLaplaceKernelD1_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)

theorem abs_hyperbolicClockLaplaceD2_le {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    |hyperbolicClockLaplaceD2 c rate x| ≤ 12 :=
  abs_integral_gammaMeasure_rate_one_le hc (measurable_hyperbolicClockLaplaceKernelD2 _)
    (fun _ hg => abs_hyperbolicClockLaplaceKernelD2_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)

theorem abs_hyperbolicClockLaplaceD3_le {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) (x : ℝ) :
    |hyperbolicClockLaplaceD3 c rate x| ≤ 104 :=
  abs_integral_gammaMeasure_rate_one_le hc (measurable_hyperbolicClockLaplaceKernelD3 _)
    (fun _ hg => abs_hyperbolicClockLaplaceKernelD3_le (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)

theorem tendsto_hyperbolicClockLaplace_atBot {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    Tendsto (hyperbolicClockLaplace c rate) atBot (𝓝 1) := by
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  have hs : Tendsto (hyperbolicClockLaplaceScale rate) atBot (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (show (0 : ℝ) < 2 by norm_num)).mpr tendsto_id)).const_mul
        rate).div_const 2
    change Tendsto (fun y : ℝ => rate * Real.exp (2 * y) / 2) atBot (𝓝 0)
    simpa using h
  rw [show (1 : ℝ) = ∫ _g, (1 : ℝ) ∂gammaMeasure c 1 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun _ => (measurable_hyperbolicClockLaplaceKernel _).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (ae_pos_gammaMeasure_rate_one c).mono fun g hg =>
      (Real.norm_of_nonneg (hyperbolicClockLaplaceKernel_pos _ g).le).trans_le
        (hyperbolicClockLaplaceKernel_le_one (hyperbolicClockLaplaceScale_nonneg hr x) hg.le)
  · exact integrable_const _
  · exact Eventually.of_forall fun g => by
      have h := Real.continuous_exp.continuousAt.tendsto.comp (hs.div_const g).neg
      simpa [hyperbolicClockLaplaceKernel,Function.comp_def] using h

end SineBetaMom

end
