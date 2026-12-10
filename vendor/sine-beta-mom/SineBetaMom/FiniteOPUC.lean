module

public import SineBetaMom.Szego
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial
open scoped BigOperators Polynomial

namespace SineBetaMom

/-- The polynomial inner product of the finite atomic measure, linear in its
second argument. -/
noncomputable def atomicPolynomialInner {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (p q : ℂ[X]) : ℂ :=
  ∑ k, star (p.eval (z k)) * (w k : ℂ) * q.eval (z k)

/-- The squared polynomial norm of the finite atomic measure. -/
noncomputable def atomicPolynomialNormSq {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (p : ℂ[X]) : ℝ :=
  ∑ k, w k * ‖p.eval (z k)‖ ^ 2

theorem atomicPolynomialInner_self {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (p : ℂ[X]) :
    atomicPolynomialInner z w p p = (atomicPolynomialNormSq z w p : ℂ) := by
  rw [atomicPolynomialInner, atomicPolynomialNormSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  calc
    _ = (w k : ℂ) * ((p.eval (z k)) * star (p.eval (z k))) := by ring
    _ = _ := by rw [Complex.star_def, Complex.mul_conj']

theorem atomicPolynomialInner_star_swap {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (p q : ℂ[X]) :
    star (atomicPolynomialInner z w p q) = atomicPolynomialInner z w q p := by
  rw [atomicPolynomialInner, atomicPolynomialInner, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hw : star (w k : ℂ) = (w k : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul, star_star, hw, ← mul_assoc]

theorem atomicPolynomialInner_sub_left {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (p q r : ℂ[X]) :
    atomicPolynomialInner z w (p - q) r = atomicPolynomialInner z w p r - atomicPolynomialInner z w q r := by
  simp only [atomicPolynomialInner, eval_sub, star_sub, sub_mul, Finset.sum_sub_distrib]

theorem atomicPolynomialInner_sub_right {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (p q r : ℂ[X]) :
    atomicPolynomialInner z w p (q - r) = atomicPolynomialInner z w p q - atomicPolynomialInner z w p r := by
  simp only [atomicPolynomialInner, eval_sub, mul_sub, Finset.sum_sub_distrib]

theorem atomicPolynomialInner_C_mul_left {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (c : ℂ) (p q : ℂ[X]) :
    atomicPolynomialInner z w (C c * p) q = star c * atomicPolynomialInner z w p q := by
  simp only [atomicPolynomialInner, eval_mul, eval_C, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem atomicPolynomialInner_C_mul_right {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (c : ℂ) (p q : ℂ[X]) :
    atomicPolynomialInner z w p (C c * q) = c * atomicPolynomialInner z w p q := by
  simp only [atomicPolynomialInner, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem atomicPolynomialInner_X_mul_X_mul {N : ℕ} {z : Fin N → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (w : Fin N → ℝ) (p q : ℂ[X]) :
    atomicPolynomialInner z w (X * p) (X * q) = atomicPolynomialInner z w p q := by
  simp only [atomicPolynomialInner, eval_mul, eval_X, star_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hk : z k * star (z k) = 1 := by
    simpa only [Complex.star_def, hz k, Complex.ofReal_one, one_pow] using Complex.mul_conj' (z k)
  calc
    _ = (z k * star (z k)) * (star (p.eval (z k)) * (w k : ℂ) * q.eval (z k)) := by ring
    _ = _ := by rw [hk, one_mul]

theorem atomicPolynomialInner_left_eq_sum_coeff {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    {p : ℂ[X]} (q : ℂ[X]) {n : ℕ} (hp : p.natDegree < n) :
    atomicPolynomialInner z w p q =
      ∑ k ∈ Finset.range n, star (p.coeff k) * atomicPolynomialInner z w (X ^ k) q := by
  have hSum :
      atomicPolynomialInner z w (∑ k ∈ Finset.range n, C (p.coeff k) * X ^ k) q =
        ∑ k ∈ Finset.range n, atomicPolynomialInner z w (C (p.coeff k) * X ^ k) q := by
    simp only [atomicPolynomialInner, eval_finsetSum, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [atomicPolynomialInner_C_mul_left] at hSum
  rw [← hSum]
  exact congrArg (fun r => atomicPolynomialInner z w r q) (p.as_sum_range_C_mul_X_pow' hp)

/-- The coefficient subtracted from the forward Szegő step. -/
noncomputable def atomicSzegoProjection {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (p : ℂ[X]) : ℂ :=
  atomicPolynomialInner z w 1 (X * p) / atomicPolynomialInner z w p p

/-- The monic and reversed polynomials recursively constructed from the
finite atomic measure by the Szegő projection. -/
noncomputable def finiteOPUCPair {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) :
    ℕ → ℂ[X] × ℂ[X]
  | 0 => (1, 1)
  | n + 1 =>
      let (p, q) := finiteOPUCPair z w n
      let c := atomicSzegoProjection z w p
      (X * p - C c * q, q - C (star c) * (X * p))

noncomputable abbrev finiteOPUCPolynomial {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) : ℂ[X] :=
  (finiteOPUCPair z w n).1

noncomputable abbrev finiteOPUCReversed {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) : ℂ[X] :=
  (finiteOPUCPair z w n).2

/-- The Verblunsky coordinate in the Szegő convention of Killip–Nenciu. -/
noncomputable def finiteVerblunsky {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) : ℂ :=
  star (atomicSzegoProjection z w (finiteOPUCPolynomial z w n))

theorem finiteVerblunsky_projection {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    star (finiteVerblunsky z w n) =
      atomicPolynomialInner z w 1 (X * finiteOPUCPolynomial z w n) /
        atomicPolynomialInner z w (finiteOPUCPolynomial z w n) (finiteOPUCPolynomial z w n) := by
  rw [finiteVerblunsky, star_star, atomicSzegoProjection]

@[simp] theorem finiteOPUCPolynomial_zero {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) :
    finiteOPUCPolynomial z w 0 = 1 := rfl

@[simp] theorem finiteOPUCReversed_zero {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) :
    finiteOPUCReversed z w 0 = 1 := rfl

theorem finiteOPUCPolynomial_succ {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    finiteOPUCPolynomial z w (n + 1) =
      X * finiteOPUCPolynomial z w n - C (star (finiteVerblunsky z w n)) * finiteOPUCReversed z w n := by
  rw [finiteVerblunsky, star_star]
  rfl

theorem finiteOPUCReversed_succ {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    finiteOPUCReversed z w (n + 1) =
      finiteOPUCReversed z w n - C (finiteVerblunsky z w n) * (X * finiteOPUCPolynomial z w n) :=
  rfl

theorem finiteOPUC_eval_pair {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (x : ℂ) (n : ℕ) :
    ((finiteOPUCPolynomial z w n).eval x, (finiteOPUCReversed z w n).eval x) =
      szegoPair (finiteVerblunsky z w) x n := by
  induction n with
  | zero => simp [szegoPair]
  | succ n ih =>
    have hp := congrArg Prod.fst ih
    have hq := congrArg Prod.snd ih
    change (finiteOPUCPolynomial z w n).eval x = szegoPhi (finiteVerblunsky z w) n x at hp
    change (finiteOPUCReversed z w n).eval x = szegoRev (finiteVerblunsky z w) n x at hq
    apply Prod.ext
    · simp only [finiteOPUCPolynomial_succ, eval_sub, eval_mul, eval_X, eval_C,
        hp, hq, szegoPhi_succ]
    · simp only [finiteOPUCReversed_succ, eval_sub, eval_mul, eval_X, eval_C,
        hp, hq, szegoRev_succ]
      ring

theorem finiteOPUCPolynomial_eval {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (x : ℂ) (n : ℕ) :
    (finiteOPUCPolynomial z w n).eval x = szegoPhi (finiteVerblunsky z w) n x :=
  congrArg Prod.fst (finiteOPUC_eval_pair z w x n)

theorem finiteOPUCReversed_eval {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (x : ℂ) (n : ℕ) :
    (finiteOPUCReversed z w n).eval x = szegoRev (finiteVerblunsky z w) n x :=
  congrArg Prod.snd (finiteOPUC_eval_pair z w x n)

private theorem finiteOPUC_degrees {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    IsMonicOfDegree (finiteOPUCPolynomial z w n) n ∧ (finiteOPUCReversed z w n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hX : IsMonicOfDegree (X * finiteOPUCPolynomial z w n) (n + 1) := by
      simpa only [Nat.add_comm] using (isMonicOfDegree_X ℂ).mul ih.1
    constructor
    · rw [finiteOPUCPolynomial_succ]
      exact hX.sub ((natDegree_C_mul_le ..).trans_lt (ih.2.trans_lt (Nat.lt_succ_self _)))
    · rw [finiteOPUCReversed_succ]
      exact (natDegree_sub_le ..).trans (max_le (ih.2.trans (Nat.le_succ _))
        ((natDegree_C_mul_le ..).trans hX.natDegree_eq.le))

theorem finiteOPUCPolynomial_isMonicOfDegree {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    IsMonicOfDegree (finiteOPUCPolynomial z w n) n :=
  (finiteOPUC_degrees z w n).1

theorem finiteOPUCReversed_natDegree_le {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    (finiteOPUCReversed z w n).natDegree ≤ n :=
  (finiteOPUC_degrees z w n).2

@[simp] theorem finiteOPUCReversed_coeff_zero {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    (finiteOPUCReversed z w n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [finiteOPUCReversed_succ, ih]

theorem finiteVerblunsky_eq_neg_star_coeff_zero {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (n : ℕ) :
    finiteVerblunsky z w n = -star ((finiteOPUCPolynomial z w (n + 1)).coeff 0) := by
  simp [finiteOPUCPolynomial_succ]

/-- The nonnegative-index moment of the finite atomic probability measure. -/
noncomputable def atomicPowerMoment {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (j : ℕ) : ℂ :=
  ∑ i, (w i : ℂ) * (z i) ^ j

private theorem atomicPolynomialInner_one_X_mul_eq_sum {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    {p : ℂ[X]} {n : ℕ} (hp : p.natDegree < n) :
    atomicPolynomialInner z w 1 (X * p) =
      ∑ k ∈ Finset.range n, p.coeff k * atomicPowerMoment z w (k + 1) := by
  have heval (x : ℂ) : p.eval x = ∑ k ∈ Finset.range n, p.coeff k * x ^ k := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  simp only [atomicPolynomialInner, eval_one, star_one, one_mul, eval_mul, eval_X]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [atomicPowerMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- The lower-degree terms in the z-power moment coordinate and the diagonal
Szegő norm factor. This is the triangular identity for the moment Jacobian. -/
theorem atomicPowerMoment_succ_eq_verblunsky {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ) (j : ℕ)
    (h : atomicPolynomialNormSq z w (finiteOPUCPolynomial z w j) ≠ 0) :
    atomicPowerMoment z w (j + 1) =
      (atomicPolynomialNormSq z w (finiteOPUCPolynomial z w j) : ℂ) * star (finiteVerblunsky z w j) -
        ∑ k ∈ Finset.range j, (finiteOPUCPolynomial z w j).coeff k * atomicPowerMoment z w (k + 1) := by
  let P := finiteOPUCPolynomial z w j
  have hP : IsMonicOfDegree P j := finiteOPUCPolynomial_isMonicOfDegree z w j
  have hDegree : P.natDegree < j + 1 := hP.natDegree_eq ▸ Nat.lt_succ_self _
  have hLead : P.coeff j = 1 := ((isMonicOfDegree_iff P j).mp hP).2
  have hS := atomicPolynomialInner_one_X_mul_eq_sum z w hDegree
  rw [Finset.sum_range_succ, hLead, one_mul] at hS
  have hc : (atomicPolynomialNormSq z w P : ℂ) * star (finiteVerblunsky z w j) =
      atomicPolynomialInner z w 1 (X * P) := by
    rw [finiteVerblunsky_projection, atomicPolynomialInner_self, mul_comm]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)
  rw [hc, hS]
  ring

private theorem atomicPolynomialInner_comp_equiv {N : ℕ} (e : Fin N ≃ Fin N)
    (z : Fin N → ℂ) (w : Fin N → ℝ) (p q : ℂ[X]) :
    atomicPolynomialInner (z ∘ e) (w ∘ e) p q = atomicPolynomialInner z w p q := by
  unfold atomicPolynomialInner
  exact Equiv.sum_comp e (fun k => star (p.eval (z k)) * (w k : ℂ) * q.eval (z k))

/-- The Gram construction is invariant under simultaneous relabeling of the
nodes and their weights. -/
theorem finiteOPUCPair_comp_equiv {N : ℕ} (e : Fin N ≃ Fin N)
    (z : Fin N → ℂ) (w : Fin N → ℝ) (j : ℕ) :
    finiteOPUCPair (z ∘ e) (w ∘ e) j = finiteOPUCPair z w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [finiteOPUCPair, ih, atomicSzegoProjection, atomicPolynomialInner_comp_equiv]

theorem finiteVerblunsky_comp_equiv {N : ℕ} (e : Fin N ≃ Fin N)
    (z : Fin N → ℂ) (w : Fin N → ℝ) (j : ℕ) :
    finiteVerblunsky (z ∘ e) (w ∘ e) j = finiteVerblunsky z w j := by
  have hp : finiteOPUCPolynomial (z ∘ e) (w ∘ e) j = finiteOPUCPolynomial z w j :=
    congrArg Prod.fst (finiteOPUCPair_comp_equiv e z w j)
  simp only [finiteVerblunsky, hp, atomicSzegoProjection, atomicPolynomialInner_comp_equiv]

end SineBetaMom

end
