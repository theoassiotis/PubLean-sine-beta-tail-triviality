module

public import SineBetaMom.FiniteJacobiDiracMatrices
public import SineBetaMom.ModifiedVerblunsky
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace SineBetaMom

/-- Li–Valkó's finite path, the product of the affine steps in (22).
The last point is on the real line when the terminal coefficient is unit. -/
noncomputable def finiteJacobiWalk (γ : ℕ → ℂ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := finiteJacobiWalk γ k
    (p.1 + finiteJacobiV (γ k) * p.2, (1 + finiteJacobiW (γ k)) * p.2)

theorem finiteJacobiWalk_y_pos (γ : ℕ → ℂ) {n : ℕ} (hDisk : ∀ k < n, ‖γ k‖ < 1) :
    0 < (finiteJacobiWalk γ n).2 := by
  induction n with
  | zero => simp [finiteJacobiWalk]
  | succ n ih =>
      have hD := hDisk n n.lt_succ_self
      have hNe : γ n ≠ 1 := by
        intro he
        rw [he, norm_one] at hD
        exact (lt_irrefl _ hD)
      have hFactor : 0 < 1 + finiteJacobiW (γ n) := by
        rw [one_add_finiteJacobiW_eq _ hNe]
        have hNorm := norm_nonneg (γ n)
        exact div_pos (by nlinarith) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe.symm)) _)
      exact mul_pos hFactor (ih fun k hk => hDisk k (Nat.lt_succ_of_lt hk))

theorem finiteJacobiWalk_y_zero_succ (γ : ℕ → ℂ) (n : ℕ) (hn : ‖γ n‖ = 1)
    (hNe : γ n ≠ 1) :
    (finiteJacobiWalk γ (n+1)).2 = 0 := by
  simp [finiteJacobiWalk, one_add_finiteJacobiW_eq _ hNe, hn]

/-- The normalized complex basis vector scaled by the half-frequency
factor in (87). The parameter `t` is `z/(2N)`. -/
noncomputable def centredModifiedSzegoVec (γ : ℕ → ℂ) (t : ℂ) (k : ℕ) : Fin 2 → ℂ :=
  let p := modifiedSzegoPair γ (Complex.exp (2 * (t * Complex.I))) k
  Complex.exp (-(k : ℂ) * (t * Complex.I)) • ![p.1, p.2]

private theorem centredModifiedSzegoVec_succ (γ : ℕ → ℂ) (t : ℂ) (k : ℕ) :
    centredModifiedSzegoVec γ t (k+1) =
      finiteJacobiSzegoTransfer (γ k) *ᵥ finiteJacobiPhaseDiagonal t *ᵥ centredModifiedSzegoVec γ t k := by
  have he : Complex.exp (-(↑(k+1) : ℂ) * (t * Complex.I)) =
      Complex.exp (-(k : ℂ) * (t * Complex.I)) * Complex.exp (-(t * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE : Complex.exp (-(t * Complex.I)) * Complex.exp (2 * (t * Complex.I)) =
      Complex.exp (t * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  ext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [centredModifiedSzegoVec, modifiedSzegoPair, he, finiteJacobiSzegoTransfer,
      finiteJacobiPhaseDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero, zero_add, div_eq_mul_inv, Complex.star_def]
    rw [← hE]
    ring

/-- Propagation across one constant cell, with `t=z/(2N)`. -/
noncomputable def finiteJacobiCanonicalStep (x y : ℝ) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  finiteJacobiXInv x y * (finiteJacobiRotation t * finiteJacobiX x y)

theorem finiteJacobiX_mul_canonicalStep (x y : ℝ) (t : ℂ) (hy : y ≠ 0) :
    finiteJacobiX x y * finiteJacobiCanonicalStep x y t =
      finiteJacobiRotation t * finiteJacobiX x y := by
  rw [finiteJacobiCanonicalStep, ← Matrix.mul_assoc, finiteJacobiX_mul_inv x y hy, one_mul]

/-- The canonical-system solution at the lattice points `k/N`. The terminal
node uses the last cell's positive height. -/
noncomputable def finiteJacobiDiracNode (γ : ℕ → ℂ) (t : ℂ) : ℕ → Fin 2 → ℂ
  | 0 => ![1, 0]
  | k + 1 =>
    let p := finiteJacobiWalk γ k
    finiteJacobiCanonicalStep p.1 p.2 t *ᵥ finiteJacobiDiracNode γ t k

private theorem finiteJacobiTransfer_step (γ t : ℂ) (x y : ℝ)
    (hγ : γ ≠ 1) (hy : y ≠ 0) :
    finiteJacobiSzegoTransfer γ * (finiteJacobiPhaseDiagonal t * (finiteJacobiBasis * finiteJacobiX x y)) =
      finiteJacobiBasis *
        (finiteJacobiX (x + finiteJacobiV γ * y) ((1 + finiteJacobiW γ) * y) *
          finiteJacobiCanonicalStep x y t) := by
  rw [← Matrix.mul_assoc (finiteJacobiPhaseDiagonal t) finiteJacobiBasis,
    finiteJacobiPhaseDiagonal_mul_basis]
  rw [Matrix.mul_assoc finiteJacobiBasis (finiteJacobiRotation t),
    ← Matrix.mul_assoc (finiteJacobiSzegoTransfer γ) finiteJacobiBasis,
    finiteJacobiSzegoTransfer_mul_basis γ hγ]
  rw [Matrix.mul_assoc finiteJacobiBasis (finiteJacobiAffine γ),
    ← finiteJacobiX_mul_canonicalStep x y t hy,
    ← Matrix.mul_assoc (finiteJacobiAffine γ) (finiteJacobiX x y),
    finiteJacobiAffine_mul_X]

/-- The two normalized Szegő polynomials, written in the finite Dirac
basis. No inverse of the terminal matrix occurs. -/
theorem centredModifiedSzegoVec_eq_finiteJacobiDiracNode (γ : ℕ → ℂ) (t : ℂ) {n : ℕ}
    (hγ : ∀ k < n, γ k ≠ 1) (hy : ∀ k < n, (finiteJacobiWalk γ k).2 ≠ 0) :
    centredModifiedSzegoVec γ t n =
      finiteJacobiBasis *ᵥ
        finiteJacobiX (finiteJacobiWalk γ n).1 (finiteJacobiWalk γ n).2 *ᵥ
        finiteJacobiDiracNode γ t n := by
  induction n with
  | zero =>
      ext i
      fin_cases i <;> simp [centredModifiedSzegoVec, modifiedSzegoPair, finiteJacobiWalk,
        finiteJacobiDiracNode, finiteJacobiBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | succ n ih =>
      rw [centredModifiedSzegoVec_succ,
        ih (fun k hk => hγ k (Nat.lt_succ_of_lt hk)) (fun k hk => hy k (Nat.lt_succ_of_lt hk))]
      simp only [finiteJacobiDiracNode, finiteJacobiWalk, Matrix.mulVec_mulVec]
      rw [finiteJacobiTransfer_step _ t _ _ (hγ n n.lt_succ_self) (hy n n.lt_succ_self)]

end SineBetaMom

end
