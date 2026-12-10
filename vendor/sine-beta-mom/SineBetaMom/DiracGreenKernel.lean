module

public import SineBetaMom.DiracResolventOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix Set

namespace SineBetaMom

/-- The real symplectic matrix in the canonical system. -/
def diracJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

def diracLeftBoundary : Fin 2 → ℝ := ![1, 0]

def diracRightBoundary (q : ℝ) : Fin 2 → ℝ := ![-q, -1]

/-- Pointwise isometry from the canonical coefficient weight to ordinary
Lebesgue L², in Li–Valkó v1 (12). -/
noncomputable def diracFrame (P : DiracPath) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (√(2*P.y t))⁻¹ • !![1, -P.x t; 0, P.y t]

noncomputable def diracHamiltonian (P : DiracPath) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (diracFrame P t)ᵀ * diracFrame P t

noncomputable def diracGreenVector (P : DiracPath) (right : Bool) (t : ℝ) : Fin 2 → ℝ :=
  diracFrame P t *ᵥ if right then diracRightBoundary P.endpoint else diracLeftBoundary

theorem diracGreenVector_left (P : DiracPath) (t : ℝ) :
    diracGreenVector P false t = ![(√(2*P.y t))⁻¹, 0] := by
  ext i
  fin_cases i <;>
    simp [diracGreenVector, diracFrame, diracLeftBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem diracGreenVector_right (P : DiracPath) (t : ℝ) :
    diracGreenVector P true t =
      ![(P.x t-P.endpoint)/(√(2*P.y t)), -P.y t/(√(2*P.y t))] := by
  ext i
  fin_cases i <;>
    simp [diracGreenVector, diracFrame, diracRightBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      div_eq_mul_inv] <;> ring

private theorem sqrt_diracFrame_mul {a b : ℝ} (ha : 0 ≤ a) :
    √(2*a)*√(2*b) = 2*√(a*b) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*a)]
  rw [show 2*a*(2*b) = 4*(a*b) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

/-- The upper triangular branch is the outer product of the transformed
left and right boundary vectors. -/
theorem diracKernelBefore_eq_greenVectors (P : DiracPath) {s t : ℝ} (hs : 0 < P.y s) (_ht : 0 < P.y t)
    (i j : Fin 2) :
    diracKernelBefore P s t i j = diracGreenVector P false s i * diracGreenVector P true t j := by
  rw [diracGreenVector_left, diracGreenVector_right]
  unfold diracKernelBefore
  rw [← sqrt_diracFrame_mul hs.le]
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv] <;> ring

/-- Full Green kernel, with precisely the strict branch used in the integral
trace convention. -/
theorem diracResolventKernel_eq_greenVectors (P : DiracPath) {s t : ℝ}
    (hs : 0 < P.y s) (ht : 0 < P.y t) (i j : Fin 2) :
    diracResolventKernel P (s,t) i j =
      if s<t then diracGreenVector P false s i * diracGreenVector P true t j
      else diracGreenVector P true s i * diracGreenVector P false t j := by
  by_cases h : s < t
  · simp only [diracResolventKernel, h, ite_eq_left]
    exact diracKernelBefore_eq_greenVectors P hs ht i j
  · simp only [diracResolventKernel, h, ite_false, transpose_apply]
    rw [diracKernelBefore_eq_greenVectors P ht hs j i, mul_comm]

/-- The normalized real boundary pair has symplectic pairing one. -/
theorem diracBoundary_pairing_eq_one (q : ℝ) :
    diracLeftBoundary ⬝ᵥ (diracJ *ᵥ diracRightBoundary q) = 1 := by
  simp [diracLeftBoundary, diracRightBoundary, diracJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem diracGreenVector_boundary_jump (P : DiracPath) (t : ℝ) (f : Fin 2 → ℝ) :
    (diracGreenVector P false t ⬝ᵥ f) • diracRightBoundary P.endpoint -
      (diracGreenVector P true t ⬝ᵥ f) • diracLeftBoundary =
      -(diracJ *ᵥ ((diracFrame P t)ᵀ *ᵥ f)) := by
  ext i
  fin_cases i <;>
    simp [diracGreenVector, diracFrame, diracRightBoundary, diracLeftBoundary, diracJ, Matrix.mulVec,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  all_goals ring

end SineBetaMom

end
