module

public import SineBetaMom.FiniteOPUCOrthogonality
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Polynomial

namespace SineBetaMom

private theorem measurable_star_complex : Measurable (star : ℂ → ℂ) := by
  rw [Complex.star_def]
  exact Complex.continuous_conj.measurable

section Measurable

variable {A : Type*} [MeasurableSpace A] {N : ℕ}
    {z : A → Fin N → ℂ} {w : A → Fin N → ℝ}
    (hz : ∀ i, Measurable (fun x => z x i)) (hw : ∀ i, Measurable (fun x => w x i))

include hz hw

private theorem measurable_finiteVerblunsky_of_monic_evals (j : ℕ)
    (hp : ∀ i, Measurable (fun x => (finiteOPUCPolynomial (z x) (w x) j).eval (z x i))) :
    Measurable (fun x => finiteVerblunsky (z x) (w x) j) := by
  unfold finiteVerblunsky atomicSzegoProjection atomicPolynomialInner
  simp only [eval_one, eval_mul, eval_X, star_one, one_mul]
  apply measurable_star_complex.comp
  refine Measurable.div ?_ ?_
  · exact Finset.measurable_fun_sum _ fun i _ =>
      (Complex.measurable_ofReal.comp (hw i)).mul ((hz i).mul (hp i))
  · exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_star_complex.comp (hp i)).mul (Complex.measurable_ofReal.comp (hw i))).mul (hp i)

private theorem measurable_finiteOPUC_node_evals (j : ℕ) : ∀ i,
    Measurable (fun x => (finiteOPUCPolynomial (z x) (w x) j).eval (z x i)) ∧
      Measurable (fun x => (finiteOPUCReversed (z x) (w x) j).eval (z x i)) := by
  induction j with
  | zero =>
    intro i
    simp
  | succ j ih =>
    intro i
    have ha := measurable_finiteVerblunsky_of_monic_evals hz hw j (fun k => (ih k).1)
    have hZP := (hz i).mul (ih i).1
    have hStar := measurable_star_complex.comp ha
    constructor
    · simp only [finiteOPUCPolynomial_succ, eval_sub, eval_mul, eval_C, eval_X]
      exact hZP.sub (hStar.mul (ih i).2)
    · simp only [finiteOPUCReversed_succ, eval_sub, eval_mul, eval_C, eval_X]
      exact (ih i).2.sub (ha.mul hZP)

/-- All Verblunsky coordinates are measurable functions of the finite atoms
and weights. The total division convention supplies values outside the chart. -/
theorem measurable_finiteVerblunsky_of_measurable (j : ℕ) :
    Measurable (fun x => finiteVerblunsky (z x) (w x) j) :=
  measurable_finiteVerblunsky_of_monic_evals hz hw j
    (fun i => (measurable_finiteOPUC_node_evals hz hw j i).1)

end Measurable

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {z : E → Fin N → ℂ} {w : E → Fin N → ℝ} {x : E} {s : WithTop ℕ∞}
    (hz : ∀ i, ContDiffAt ℝ s (fun y => z y i) x) (hw : ∀ i, ContDiffAt ℝ s (fun y => w y i) x)

private theorem contDiffAt_star_complex {a : ℂ} : ContDiffAt ℝ s (star : ℂ → ℂ) a := by
  rw [Complex.star_def]
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt

include hz hw

private theorem contDiffAt_finiteVerblunsky_of_monic_evals {j : ℕ}
    (hj : j < N) (hDistinct : Function.Injective (z x)) (hwPos : ∀ i, 0 < w x i)
    (hp : ∀ i, ContDiffAt ℝ s (fun y => (finiteOPUCPolynomial (z y) (w y) j).eval (z y i)) x) :
    ContDiffAt ℝ s (fun y => finiteVerblunsky (z y) (w y) j) x := by
  let P (y : E) := finiteOPUCPolynomial (z y) (w y) j
  let U (y : E) := atomicPolynomialInner (z y) (w y) 1 (X * P y)
  let V (y : E) := atomicPolynomialInner (z y) (w y) (P y) (P y)
  have hOfReal (i : Fin N) : ContDiffAt ℝ s (fun y => (w y i : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hw i)
  have hStarP (i : Fin N) : ContDiffAt ℝ s (fun y => star ((P y).eval (z y i))) x :=
    contDiffAt_star_complex.comp x (hp i)
  have hU : ContDiffAt ℝ s U x := by
    unfold U atomicPolynomialInner
    simp only [eval_one, eval_mul, eval_X, star_one, one_mul]
    exact ContDiffAt.sum fun i _ => (hOfReal i).mul ((hz i).mul (hp i))
  have hV : ContDiffAt ℝ s V x := by
    unfold V atomicPolynomialInner
    exact ContDiffAt.sum fun i _ => ((hStarP i).mul (hOfReal i)).mul (hp i)
  have hV₀ : V x ≠ 0 := by
    unfold V
    rw [atomicPolynomialInner_self]
    exact Complex.ofReal_ne_zero.mpr (finiteOPUC_normSq_pos hDistinct hwPos hj).ne'
  change ContDiffAt ℝ s (fun y => star (U y / V y)) x
  exact contDiffAt_star_complex.comp x (by
    simpa only [div_eq_mul_inv] using hU.mul (hV.fun_inv hV₀))

private theorem contDiffAt_finiteOPUC_node_evals (j : ℕ) (hj : j ≤ N)
    (hDistinct : Function.Injective (z x)) (hwPos : ∀ i, 0 < w x i) : ∀ i,
    ContDiffAt ℝ s (fun y => (finiteOPUCPolynomial (z y) (w y) j).eval (z y i)) x ∧
      ContDiffAt ℝ s (fun y => (finiteOPUCReversed (z y) (w y) j).eval (z y i)) x := by
  induction j with
  | zero =>
    intro i
    simpa only [finiteOPUCPolynomial_zero, finiteOPUCReversed_zero, eval_one] using
      (show ContDiffAt ℝ s (fun _ : E => (1 : ℂ)) x ∧ ContDiffAt ℝ s (fun _ : E => (1 : ℂ)) x from
        ⟨contDiffAt_const, contDiffAt_const⟩)
  | succ j ih =>
    intro i
    have hj₀ : j < N := hj
    have hOld := ih hj₀.le
    have ha := contDiffAt_finiteVerblunsky_of_monic_evals hz hw hj₀ hDistinct hwPos (fun k => (hOld k).1)
    have hZP := (hz i).mul (hOld i).1
    have hStar := contDiffAt_star_complex.comp x ha
    constructor
    · simp only [finiteOPUCPolynomial_succ, eval_sub, eval_mul, eval_C, eval_X]
      exact hZP.sub (hStar.mul (hOld i).2)
    · simp only [finiteOPUCReversed_succ, eval_sub, eval_mul, eval_C, eval_X]
      exact (hOld i).2.sub (ha.mul hZP)

/-- The Verblunsky coordinates through the terminal coefficient depend smoothly
on the nodes and positive weights at every configuration with distinct nodes. -/
theorem contDiffAt_finiteVerblunsky_of_contDiffAt {j : ℕ}
    (hj : j < N) (hDistinct : Function.Injective (z x)) (hwPos : ∀ i, 0 < w x i) :
    ContDiffAt ℝ s (fun y => finiteVerblunsky (z y) (w y) j) x :=
  contDiffAt_finiteVerblunsky_of_monic_evals hz hw hj hDistinct hwPos
    (fun i => (contDiffAt_finiteOPUC_node_evals hz hw j hj.le hDistinct hwPos i).1)

end Smooth

end SineBetaMom

end
