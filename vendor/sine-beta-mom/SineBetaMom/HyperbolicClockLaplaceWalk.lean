module

public import SineBetaMom.HyperbolicClockLaplaceGaussianStep
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

/-- One step's killing factor for the drifted Brownian log-height. -/
noncomputable def hyperbolicClockGaussianKill (rate h x : ℝ) : ℝ :=
  Real.exp (-(h * (rate * Real.exp (2*x))))

/-- The finite Gaussian walk test with left-point killing and the
inverse-gamma Laplace transform evaluated at its terminal log-height. -/
noncomputable def hyperbolicClockGaussianWalkTest (c rate h : ℝ) :
    (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0, x, _ => hyperbolicClockLaplace c rate x
  | n+1, x, z => hyperbolicClockGaussianKill rate h x *
      hyperbolicClockGaussianWalkTest c rate h n (x + Real.sqrt h*z 0 - c*h) (fun i => z i.succ)

theorem continuous_hyperbolicClockGaussianWalkTest {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (h : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => hyperbolicClockGaussianWalkTest c rate h n p.1 p.2) := by
  induction n with
  | zero =>
    exact (contDiff_hyperbolicClockLaplace hc hr).continuous.comp continuous_fst
  | succ n ih =>
    let f (p : ℝ × (Fin (n+1) → ℝ)) := (p.1 + Real.sqrt h*p.2 0 - c*h, fun i : Fin n => p.2 i.succ)
    have hF : Continuous f := by unfold f; fun_prop
    have hA : Continuous (fun p : ℝ × (Fin (n+1) → ℝ) => hyperbolicClockGaussianKill rate h p.1) := by
      unfold hyperbolicClockGaussianKill
      fun_prop
    exact hA.mul (ih.comp hF)

theorem hyperbolicClockGaussianKill_mem_Icc {rate h : ℝ} (hr : 0 ≤ rate) (hh : 0 ≤ h) (x : ℝ) :
    hyperbolicClockGaussianKill rate h x ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hh (mul_nonneg hr (Real.exp_pos _).le)))⟩

theorem hyperbolicClockGaussianWalkTest_mem_Icc {c rate h : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (hh : 0 ≤ h) (n : ℕ) (x : ℝ) (z : Fin n → ℝ) :
    hyperbolicClockGaussianWalkTest c rate h n x z ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hyperbolicClockLaplace_mem_Icc hc hr x
  | succ n ih =>
    have hA := hyperbolicClockGaussianKill_mem_Icc hr hh x
    have hB := ih (x + Real.sqrt h*z 0 - c*h) (fun i => z i.succ)
    exact ⟨mul_nonneg hA.1 hB.1, (mul_le_mul_of_nonneg_right hA.2 hB.1).trans
      (by simpa only [one_mul] using hB.2)⟩

/-- Expectation of the finite walk test under the independent standard
Gaussian increment row. -/
noncomputable def hyperbolicClockGaussianWalkExpectation (c rate h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ z, hyperbolicClockGaussianWalkTest c rate h n x z
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)

theorem measurable_hyperbolicClockGaussianWalkExpectation {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (h : ℝ) (n : ℕ) : Measurable (hyperbolicClockGaussianWalkExpectation c rate h n) :=
  ((continuous_hyperbolicClockGaussianWalkTest hc hr h n).measurable.stronglyMeasurable
    |>.integral_prod_right' (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 1))).measurable

private theorem hyperbolicClockGaussianWalkExpectation_succ {c rate h : ℝ} (hc : 0 < c)
    (hr : 0 ≤ rate) (hh : 0 ≤ h) (n : ℕ) (x : ℝ) :
    hyperbolicClockGaussianWalkExpectation c rate h (n+1) x =
      hyperbolicClockGaussianKill rate h x *
        (∫ z, hyperbolicClockGaussianWalkExpectation c rate h n (x + Real.sqrt h*z - c*h)
          ∂gaussianReal 0 1) := by
  let G := gaussianReal 0 1
  let GRow := Measure.pi (fun _ : Fin n => G)
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hSplit : MeasurePreserving split (Measure.pi (fun _ : Fin (n+1) => G)) (G.prod GRow) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => G) 0
  let F (p : ℝ × (Fin n → ℝ)) :=
    hyperbolicClockGaussianWalkTest c rate h n (x + Real.sqrt h*p.1 - c*h) p.2
  have hArg : Measurable (fun p : ℝ × (Fin n → ℝ) => (x + Real.sqrt h*p.1 - c*h, p.2)) := by
    fun_prop
  have hF : Measurable F :=
    (continuous_hyperbolicClockGaussianWalkTest hc hr h n).measurable.comp hArg
  have hFInt : Integrable F (G.prod GRow) := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      have hB := hyperbolicClockGaussianWalkTest_mem_Icc hc hr hh n (x + Real.sqrt h*p.1 - c*h) p.2
      exact (Real.norm_of_nonneg hB.1).trans_le hB.2
  have hForm (z : Fin (n+1) → ℝ) : hyperbolicClockGaussianWalkTest c rate h (n+1) x z =
      hyperbolicClockGaussianKill rate h x * F (split z) := by
    simp only [hyperbolicClockGaussianWalkTest, F, split, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_symm_mk, Fin.removeNth_zero, Fin.tail_def]
  unfold hyperbolicClockGaussianWalkExpectation
  simp_rw [hForm, integral_const_mul]
  rw [show (∫ z, F (split z) ∂Measure.pi (fun _ : Fin (n+1) => G)) = ∫ p, F p ∂G.prod GRow from
    hSplit.hasLaw.integral_comp hF.aestronglyMeasurable, integral_prod F hFInt]

/-- The expected terminal walk test differs from its initial value by at most
the sum of the uniform local Gaussian errors. -/
theorem abs_hyperbolicClockGaussianWalkExpectation_sub_le {c rate h : ℝ}
    (hc : 0 < c) (hr : 0 ≤ rate) (hh : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) (x : ℝ) :
    |hyperbolicClockGaussianWalkExpectation c rate h n x - hyperbolicClockLaplace c rate x| ≤
      (n : ℝ) * (hyperbolicClockGaussianStepBound c * (h*Real.sqrt h)) := by
  let C := hyperbolicClockGaussianStepBound c * (h*Real.sqrt h)
  have hC : 0 ≤ C := mul_nonneg (hyperbolicClockGaussianStepBound_nonneg hc.le)
    (mul_nonneg hh (Real.sqrt_nonneg _))
  induction n generalizing x with
  | zero => simp [hyperbolicClockGaussianWalkExpectation, hyperbolicClockGaussianWalkTest]
  | succ n ih =>
    let f := hyperbolicClockLaplace c rate
    let A := hyperbolicClockGaussianKill rate h x
    let G := gaussianReal 0 1
    let X (z : ℝ) := x + Real.sqrt h*z - c*h
    let U (z : ℝ) := hyperbolicClockGaussianWalkExpectation c rate h n (X z)
    let W (z : ℝ) := f (X z)
    have hX : Measurable X := by unfold X; fun_prop
    have hUm : Measurable U := (measurable_hyperbolicClockGaussianWalkExpectation hc hr h n).comp hX
    have hWm : Measurable W := (contDiff_hyperbolicClockLaplace hc hr).continuous.measurable.comp hX
    have hWI : Integrable W G := by
      apply Integrable.of_bound hWm.aestronglyMeasurable 1
      exact Eventually.of_forall fun z => by
        have hW := hyperbolicClockLaplace_mem_Icc hc hr (X z)
        exact (Real.norm_of_nonneg hW.1).trans_le hW.2
    have hDiffI : Integrable (fun z => U z-W z) G :=
      Integrable.of_bound (hUm.sub hWm).aestronglyMeasurable ((n : ℝ)*C)
        (Eventually.of_forall fun z => ih (X z))
    have hUI : Integrable U G := by
      have hSum : Integrable (fun z => U z-W z + W z) G := hDiffI.add hWI
      simpa only [sub_add_cancel] using hSum
    have hDiff : |(∫ z, U z ∂G) - (∫ z, W z ∂G)| ≤ (n : ℝ)*C := by
      rw [← integral_sub hUI hWI]
      refine abs_integral_le_integral_abs.trans ?_
      have h := integral_mono_ae hDiffI.abs (integrable_const ((n : ℝ)*C))
        (Eventually.of_forall fun z => ih (X z))
      simpa [G] using h
    have hA := hyperbolicClockGaussianKill_mem_Icc hr hh x
    have hStep : |A*(∫ z, W z ∂G)-f x| ≤ C :=
      abs_hyperbolicClockKilledGaussianStepError_le hc hr hh hh1 x
    rw [hyperbolicClockGaussianWalkExpectation_succ hc hr hh]
    change |A*(∫ z, U z ∂G)-f x| ≤ ((n+1 : ℕ) : ℝ)*C
    calc
      _ = |A*((∫ z, U z ∂G)-(∫ z, W z ∂G)) + (A*(∫ z, W z ∂G)-f x)| := by congr 1; ring
      _ ≤ |A*((∫ z, U z ∂G)-(∫ z, W z ∂G))| + |A*(∫ z, W z ∂G)-f x| := abs_add_le _ _
      _ ≤ (n : ℝ)*C+C := by
        rw [abs_mul, abs_of_nonneg hA.1]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hA.2).trans hDiff) hStep
      _ = _ := by push_cast; ring

end SineBetaMom

end
