module

public import SineBetaMom.DiracStepBounds
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius Matrix Topology

namespace SineBetaMom

/-- The real horizontal coordinate, positive height and right endpoint in
the Li–Valkó description of a canonical-system path. -/
structure DiracPath where
  x : ℝ → ℝ
  y : ℝ → ℝ
  endpoint : ℝ

/-- The staircase bounds of Li–Valkó v1 (48). Rank zero represents the
limiting estimate with remaining time `1-t`. -/
structure DiracPathBounds (P : DiracPath) (rank : ℕ) (c₁ c₂ c₃ κ : ℝ) : Prop where
  lower : ∀ t ∈ Ico (0 : ℝ) 1, κ⁻¹ * diracStepRadius rank t ^ c₂ ≤ P.y t
  upper : ∀ t ∈ Ico (0 : ℝ) 1, P.y t ≤ κ * diracStepRadius rank t ^ c₁
  right : ∀ t ∈ Ico (0 : ℝ) 1, |P.endpoint - P.x t| ≤ κ * diracStepRadius rank t ^ c₃

theorem DiracPathBounds.height_pos {P : DiracPath} {rank : ℕ} {c₁ c₂ c₃ κ t : ℝ}
    (h : DiracPathBounds P rank c₁ c₂ c₃ κ) (hκ : 0 < κ) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < P.y t := by
  have hR := (diracStepRadius_bounds rank ht).1.trans_le (diracStepRadius_bounds rank ht).2.1
  exact (mul_pos (inv_pos.mpr hκ) (Real.rpow_pos_of_pos hR _)).trans_le (h.lower t ht)

/-- Kernel of the inverse Dirac operator after the isometric weight change.
The branch for the opposite triangle is its transpose. -/
noncomputable def diracKernelBefore (P : DiracPath) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := 2 * √(P.y s * P.y t)
  !![(P.x t - P.endpoint) / d, -P.y t / d;
      0, 0]

noncomputable def diracResolventKernel (P : DiracPath) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p.1 < p.2 then diracKernelBefore P p.1 p.2 else (diracKernelBefore P p.2 p.1)ᵀ

/-- The integral trace from Li–Valkó v1 (14). -/
noncomputable def diracTraceIntegrand (P : DiracPath) (t : ℝ) : ℝ :=
  (P.x t - P.endpoint) / (2 * P.y t)

theorem trace_diracResolventKernel_diag (P : DiracPath) (t : ℝ) (hy : 0 ≤ P.y t) :
    (diracResolventKernel P (t,t)).trace = diracTraceIntegrand P t := by
  rw [diracResolventKernel, ite_eq_right (lt_irrefl _), Matrix.trace, Fin.sum_univ_two]
  change (P.x t - P.endpoint) / (2 * √(P.y t * P.y t)) + 0 = diracTraceIntegrand P t
  rw [add_zero, ← pow_two, Real.sqrt_sq hy, diracTraceIntegrand]

theorem diracMatrix_frobenius_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem norm_diracKernelBefore_sq (P : DiracPath) (s t : ℝ)
    (hs : 0 < P.y s) (ht : 0 < P.y t) :
    ‖diracKernelBefore P s t‖ ^ 2 =
      (|P.endpoint - P.x t|^2 / (P.y s * P.y t) + P.y t / P.y s) / 4 := by
  rw [diracMatrix_frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diracKernelBefore, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_pow (by norm_num : 2 ≠ (0 : ℕ)),
    add_zero, sq_abs, div_pow, mul_pow, Real.sq_sqrt (show 0 ≤ P.y s * P.y t by positivity)]
  field_simp
  ring

theorem norm_diracResolventKernel_sq (P : DiracPath) (p : ℝ × ℝ)
    (hs : 0 < P.y p.1) (ht : 0 < P.y p.2) :
    ‖diracResolventKernel P p‖ ^ 2 =
      (|P.endpoint - P.x (max p.1 p.2)|^2 /
        (P.y (min p.1 p.2) * P.y (max p.1 p.2)) +
        P.y (max p.1 p.2) / P.y (min p.1 p.2)) / 4 := by
  by_cases h : p.1 < p.2
  · rw [diracResolventKernel, ite_eq_left h, min_eq_left h.le, max_eq_right h.le]
    exact norm_diracKernelBefore_sq P _ _ hs ht
  · have h' := le_of_not_gt h
    rw [diracResolventKernel, ite_eq_right h, Matrix.frobenius_norm_transpose,
      min_eq_right h', max_eq_left h']
    exact norm_diracKernelBefore_sq P _ _ ht hs

private theorem measurable_diracKernelBefore (P : DiracPath) (hx : Measurable P.x)
    (hy : Measurable P.y) :
    Measurable (Function.uncurry (diracKernelBefore P)) := by
  apply Measurable.of_eval_matrix
  intro i j
  have d : Measurable (fun p : ℝ × ℝ => 2 * √(P.y p.1 * P.y p.2)) :=
    (Real.continuous_sqrt.measurable.comp ((hy.comp measurable_fst).mul (hy.comp measurable_snd))).const_mul 2
  fin_cases i <;> fin_cases j
  · exact ((hx.comp measurable_snd).sub_const _).div d
  · exact (hy.comp measurable_snd).neg.div d
  · exact measurable_const
  · exact measurable_const

theorem measurable_diracResolventKernel (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y) :
    Measurable (diracResolventKernel P) := by
  unfold diracResolventKernel
  have hK := measurable_diracKernelBefore P hx hy
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hK
  apply Measurable.of_eval_matrix
  intro i j
  exact (hK.eval_matrix (i := j) (j := i)).comp measurable_swap

theorem measurable_diracTraceIntegrand (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y) :
    Measurable (diracTraceIntegrand P) :=
  (hx.sub_const _).div (hy.const_mul 2)

end SineBetaMom

end
