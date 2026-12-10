module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- The positive height of Li–Valkó's limiting hyperbolic diffusion before
the time change, with drift rate `c = δ + 1/2`. -/
noncomputable def hyperbolicHeight (c : ℝ) (B : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (B u - c*u)

/-- The conditional variance clock for the horizontal coordinate. -/
noncomputable def hyperbolicClock (c : ℝ) (B : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in 0..u, (hyperbolicHeight c B v)^2

noncomputable def hyperbolicTotalClock (c : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), (hyperbolicHeight c B v)^2

theorem continuous_hyperbolicHeight {B : ℝ → ℝ} (hB : Continuous B) (c : ℝ) :
    Continuous (hyperbolicHeight c B) :=
  Real.continuous_exp.comp (hB.sub (continuous_id.const_mul c))

theorem continuous_hyperbolicClock {B : ℝ → ℝ} (hB : Continuous B) (c : ℝ) :
    Continuous (hyperbolicClock c B) :=
  intervalIntegral.continuous_primitive
    (fun a b => ((continuous_hyperbolicHeight hB c).pow 2).intervalIntegrable a b) 0

theorem hyperbolicHeight_bounds {c ε M u : ℝ} {B : ℝ → ℝ} (h : |B u| ≤ M + ε*u) :
    Real.exp (-M) * Real.exp (-(c+ε)*u) ≤ hyperbolicHeight c B u ∧
      hyperbolicHeight c B u ≤ Real.exp M * Real.exp (-(c-ε)*u) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  unfold hyperbolicHeight
  rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem hyperbolicHeight_sq_le_exp {c ε M u : ℝ} {B : ℝ → ℝ} (h : |B u| ≤ M + ε*u) :
    (hyperbolicHeight c B u)^2 ≤
      Real.exp (2*M) * Real.exp (-(2*(c-ε))*u) := by
  have hP := pow_le_pow_left₀ (Real.exp_pos _).le (hyperbolicHeight_bounds (c := c) h).2 2
  calc
    _ ≤ (Real.exp M * Real.exp (-(c-ε)*u))^2 := hP
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast
      congr 2
      ring

theorem integrableOn_hyperbolicHeight_sq {c ε M : ℝ} {B : ℝ → ℝ}
    (hB : Continuous B) (hGap : ε < c) (h : ∀ u ≥ 0, |B u| ≤ M + ε*u) (u : ℝ) (hu : 0 ≤ u) :
    IntegrableOn (fun v => (hyperbolicHeight c B v)^2) (Ioi u) := by
  have hExp : IntegrableOn (fun v : ℝ => Real.exp (-(2*(c-ε))*v)) (Ioi u) :=
    integrableOn_exp_mul_Ioi (a := -(2*(c-ε))) (by linarith) u
  refine (hExp.const_mul (Real.exp (2*M))).mono'
    (((continuous_hyperbolicHeight hB c).pow 2).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hyperbolicHeight_sq_le_exp (h v (hu.trans hv.le))

theorem hyperbolicClock_nonneg {B : ℝ → ℝ} (c u : ℝ) (hu : 0 ≤ u) :
    0 ≤ hyperbolicClock c B u := by
  rw [hyperbolicClock, intervalIntegral.integral_of_le hu]
  exact integral_nonneg fun _ => sq_nonneg _

theorem hyperbolicTotalClock_sub_clock_eq_tail {c ε M : ℝ} {B : ℝ → ℝ}
    (hB : Continuous B) (hGap : ε < c) (h : ∀ u ≥ 0, |B u| ≤ M + ε*u) {u : ℝ} (hu : 0 ≤ u) :
    hyperbolicTotalClock c B - hyperbolicClock c B u =
      ∫ v in Ioi u, (hyperbolicHeight c B v)^2 := by
  have hI := integrableOn_hyperbolicHeight_sq hB hGap h 0 le_rfl
  have hA : IntegrableOn (fun v => (hyperbolicHeight c B v)^2) (Ioc 0 u) :=
    hI.mono_set (fun _ hv => hv.1)
  have hR : IntegrableOn (fun v => (hyperbolicHeight c B v)^2) (Ioi u) :=
    hI.mono_set (fun _ hv => hu.trans_lt hv)
  rw [hyperbolicTotalClock, hyperbolicClock, intervalIntegral.integral_of_le hu,
    ← Ioc_union_Ioi_eq_Ioi hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hA hR]
  ring

/-- The exact deterministic tail bound for the clock after the physical
time `u`. -/
theorem hyperbolicTotalClock_sub_clock_le {c ε M : ℝ} {B : ℝ → ℝ}
    (hB : Continuous B) (hGap : ε < c) (h : ∀ u ≥ 0, |B u| ≤ M + ε*u) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ hyperbolicTotalClock c B - hyperbolicClock c B u ∧
      hyperbolicTotalClock c B - hyperbolicClock c B u ≤
        (Real.exp (2*M)/(2*(c-ε))) * Real.exp (-(2*(c-ε))*u) := by
  rw [hyperbolicTotalClock_sub_clock_eq_tail hB hGap h hu]
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  have hE : IntegrableOn (fun v : ℝ => Real.exp (-(2*(c-ε))*v)) (Ioi u) :=
    integrableOn_exp_mul_Ioi (a := -(2*(c-ε))) (by linarith) u
  calc
    _ ≤ ∫ v in Ioi u, Real.exp (2*M) * Real.exp (-(2*(c-ε))*v) := by
      exact setIntegral_mono_on (integrableOn_hyperbolicHeight_sq hB hGap h u hu)
        (hE.const_mul _) measurableSet_Ioi (fun v hv => hyperbolicHeight_sq_le_exp (h v (hu.trans hv.le)))
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -(2*(c-ε))) (by linarith)]
      rw [div_neg, mul_neg]
      ring

theorem eventually_bounded_by_linear_of_sublinear {B : ℝ → ℝ}
    (hB : Continuous B) (hGrowth : Tendsto (fun u => B u / u) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ M ≥ 0, ∀ u ≥ 0, |B u| ≤ M + ε*u := by
  have hA : ∀ᶠ u : ℝ in atTop, |B u / u| < ε := by
    have hC := hGrowth.abs
    rw [abs_zero] at hC
    exact hC (gt_mem_nhds hε)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hA
  let U := max 1 u₀
  have hU₀ : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image hB).isBounded
  refine ⟨max 0 M₀, le_max_left _ _, fun u hu => ?_⟩
  by_cases hU : u ≤ U
  · have hx : B u ∈ B '' Icc (0 : ℝ) U := ⟨u, ⟨hu,hU⟩, rfl⟩
    rw [← Real.norm_eq_abs]
    exact (hM₀ _ hx).trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  · have huU := le_of_not_ge hU
    have hPos : 0 < u := hU₀.trans_le huU
    have hh := hu₀ u ((le_max_right 1 u₀).trans huU)
    rw [abs_div, abs_of_pos hPos, div_lt_iff₀ hPos] at hh
    exact hh.le.trans (le_add_of_nonneg_left (le_max_left _ _))

end SineBetaMom

end
