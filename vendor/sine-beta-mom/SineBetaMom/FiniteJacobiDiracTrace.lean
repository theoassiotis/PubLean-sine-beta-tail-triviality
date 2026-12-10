module

public import SineBetaMom.FiniteJacobiDiracPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace SineBetaMom

private theorem finiteJacobiTrace_rotation_zero : finiteJacobiRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finiteJacobiRotation]

theorem finiteJacobiCanonicalStep_zero (x y : ℝ) (hy : y ≠ 0) :
    finiteJacobiCanonicalStep x y 0 = 1 := by
  rw [finiteJacobiCanonicalStep, finiteJacobiTrace_rotation_zero, one_mul,
    finiteJacobiX_inv_mul x y hy]

theorem finiteJacobiDiracNode_zero (γ : ℕ → ℂ) {k : ℕ}
    (hy : ∀ j < k, (finiteJacobiWalk γ j).2 ≠ 0) :
    finiteJacobiDiracNode γ 0 k = ![1, 0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finiteJacobiDiracNode, finiteJacobiCanonicalStep_zero _ _ (hy k (Nat.lt_succ_self k)),
      Matrix.one_mulVec, ih (fun j hj => hy j (Nat.lt_succ_of_lt hj))]

private theorem hasDerivAt_finiteJacobiCanonicalStep_fixed (x y : ℝ) (hy : y ≠ 0)
    (p : Fin 2 → ℂ) :
    HasDerivAt (fun t => finiteJacobiCanonicalStep x y t *ᵥ p)
      ((-2 : ℂ) • (finiteJacobiJ *ᵥ (finiteJacobiHamiltonian x y *ᵥ p))) 0 := by
  have h := hasDerivAt_finiteJacobiCellSolution x y hy 2 0 p 0
  rw [finiteJacobiCellSolution_left x y hy 2 0 p] at h
  convert h using 1
  funext t
  simp [finiteJacobiCellSolution]

private theorem hasDerivAt_finiteJacobiCanonicalStep_entry (x y : ℝ) (hy : y ≠ 0)
    (i j : Fin 2) :
    HasDerivAt (fun t => finiteJacobiCanonicalStep x y t i j)
      (((-2 : ℂ) • (finiteJacobiJ * finiteJacobiHamiltonian x y)) i j) 0 := by
  have h := (hasDerivAt_pi.mp (hasDerivAt_finiteJacobiCanonicalStep_fixed x y hy
    (Pi.single j 1))) i
  fin_cases j <;> simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single, Matrix.col_apply,
    Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.single_apply] using h

private theorem hasDerivAt_trace_mulVec {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {p : ℂ → Fin 2 → ℂ} {p' : Fin 2 → ℂ} {z : ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) z)
    (hp : HasDerivAt p p' z) :
    HasDerivAt (fun t => A t *ᵥ p t) (A' *ᵥ p z + A z *ᵥ p') z := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hA i j).mul ((hasDerivAt_pi.mp hp) j))
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using h

noncomputable def finiteJacobiTraceGenerator (x y : ℝ) : Fin 2 → ℂ :=
  (-2 : ℂ) • (finiteJacobiJ *ᵥ (finiteJacobiHamiltonian x y *ᵥ ![1, 0]))

theorem finiteJacobiTraceGenerator_eq (x y : ℝ) :
    finiteJacobiTraceGenerator x y = ![-(x : ℂ) / y, -1 / (y : ℂ)] := by
  rw [finiteJacobiTraceGenerator, finiteJacobiHamiltonian_eq_entries]
  ext i
  fin_cases i <;> simp [finiteJacobiJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

/-- The derivative at zero of the exact finite transfer, before scaling the
frequency by `1/(2N)`. -/
theorem hasDerivAt_finiteJacobiDiracNode_zero (γ : ℕ → ℂ) {k : ℕ}
    (hy : ∀ j < k, (finiteJacobiWalk γ j).2 ≠ 0) :
    HasDerivAt (fun t => finiteJacobiDiracNode γ t k)
      (∑ j ∈ Finset.range k,
        finiteJacobiTraceGenerator (finiteJacobiWalk γ j).1 (finiteJacobiWalk γ j).2) 0 := by
  induction k with
  | zero => simpa [finiteJacobiDiracNode] using hasDerivAt_const (0 : ℂ) (![1, 0] : Fin 2 → ℂ)
  | succ k ih =>
    have hk := hy k (Nat.lt_succ_self k)
    have h := hasDerivAt_trace_mulVec
      (hasDerivAt_finiteJacobiCanonicalStep_entry (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 hk)
      (ih (fun j hj => hy j (Nat.lt_succ_of_lt hj)))
    rw [finiteJacobiCanonicalStep_zero _ _ hk,
      finiteJacobiDiracNode_zero γ (fun j hj => hy j (Nat.lt_succ_of_lt hj)),
      Matrix.one_mulVec] at h
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h
    simpa only [finiteJacobiDiracNode, Finset.sum_range_succ,
      finiteJacobiTraceGenerator, add_comm] using h

/-- The exact finite staircase trace, with cell length `1/N`. The terminal
zero height is absent from the denominator. -/
noncomputable def finiteJacobiDiracTraceSum (γ : ℕ → ℂ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
    ((finiteJacobiWalk γ j).1 - (finiteJacobiWalk γ N).1) /
      (2 * (finiteJacobiWalk γ j).2)

private theorem hasDerivAt_finiteJacobiSecular_zero_vector (γ : ℕ → ℂ) (N : ℕ)
    (hy : ∀ j < N, (finiteJacobiWalk γ j).2 ≠ 0) :
    let q := ∑ j ∈ Finset.range N,
      finiteJacobiTraceGenerator (finiteJacobiWalk γ j).1 (finiteJacobiWalk γ j).2
    HasDerivAt (finiteJacobiSecular γ N)
      ((1 / (2 * (N : ℂ))) * q 0 - ((finiteJacobiWalk γ N).1 : ℂ) *
        ((1 / (2 * (N : ℂ))) * q 1)) 0 := by
  let a : ℂ := 1 / (2 * (N : ℂ))
  have hFreq : HasDerivAt (fun z : ℂ => z / (2 * (N : ℂ))) a 0 := by
    simpa [a] using (hasDerivAt_id (0 : ℂ)).div_const (2 * (N : ℂ))
  have hNode := hasDerivAt_finiteJacobiDiracNode_zero γ hy
  have hNode' : HasDerivAt (fun t => finiteJacobiDiracNode γ t N)
      (∑ j ∈ Finset.range N,
        finiteJacobiTraceGenerator (finiteJacobiWalk γ j).1 (finiteJacobiWalk γ j).2)
      ((0 : ℂ) / (2 * (N : ℂ))) := by simpa using hNode
  have h := hNode'.scomp (0 : ℂ) hFreq
  have h₀ := (hasDerivAt_pi.mp h) 0
  have h₁ := (hasDerivAt_pi.mp h) 1
  change HasDerivAt (fun z => finiteJacobiDiracNode γ (z / (2 * (N : ℂ))) N 0 -
    ((finiteJacobiWalk γ N).1 : ℂ) * finiteJacobiDiracNode γ (z / (2 * (N : ℂ))) N 1) _ 0
  simpa only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a] using
    h₀.fun_sub (h₁.const_mul ((finiteJacobiWalk γ N).1 : ℂ))

/-- The finite secular function has the exact centering derivative equal
to minus the finite staircase trace. -/
theorem hasDerivAt_finiteJacobiSecular_trace (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hy : ∀ j < N, (finiteJacobiWalk γ j).2 ≠ 0) :
    HasDerivAt (finiteJacobiSecular γ N) (-(finiteJacobiDiracTraceSum γ N : ℂ)) 0 := by
  have h := hasDerivAt_finiteJacobiSecular_zero_vector γ N hy
  dsimp only at h
  convert h using 1
  simp only [Finset.sum_apply, finiteJacobiTraceGenerator_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  unfold finiteJacobiDiracTraceSum
  push_cast
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hyC : ((finiteJacobiWalk γ j).2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hy j (Finset.mem_range.mp hj))
  field_simp
  ring

theorem deriv_finiteJacobiSecular_zero_eq_neg_traceSum (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) :
    deriv (finiteJacobiSecular γ N) 0 = -(finiteJacobiDiracTraceSum γ N : ℂ) := by
  apply (hasDerivAt_finiteJacobiSecular_trace γ hN ?_).deriv
  intro j hj
  exact (finiteJacobiWalk_y_pos γ (fun k hk => hDisk k (by omega))).ne'

end SineBetaMom

end
