module

public import SineBetaMom.FiniteOPUC
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

@[expose] public section

open Polynomial
open scoped BigOperators Polynomial

namespace SineBetaMom

theorem atomicPolynomialNormSq_nonneg {N : ℕ} (z : Fin N → ℂ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (p : ℂ[X]) : 0 ≤ atomicPolynomialNormSq z w p := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem atomicPolynomialNormSq_eq_zero_iff {N : ℕ} (z : Fin N → ℂ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) (p : ℂ[X]) :
    atomicPolynomialNormSq z w p = 0 ↔ ∀ i, p.eval (z i) = 0 := by
  rw [atomicPolynomialNormSq, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))]
  constructor
  · intro h i
    have hs := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hw i).ne'
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hs)
  · intro h i _
    simp [h i]

/-- Positive weights on distinct nodes give positive norm for every nonzero
polynomial of degree smaller than the size of the support. -/
theorem atomicPolynomialNormSq_pos_of_natDegree_lt {N : ℕ} {z : Fin N → ℂ}
    (hz : Function.Injective z) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {p : ℂ[X]} (hp : p ≠ 0) (hpN : p.natDegree < N) :
    0 < atomicPolynomialNormSq z w p := by
  refine lt_of_le_of_ne (atomicPolynomialNormSq_nonneg z (fun i => (hw i).le) p) ?_
  intro he
  have hEval := (atomicPolynomialNormSq_eq_zero_iff z hw p).mp he.symm
  exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hz hEval (by simpa using hpN))

theorem finiteOPUC_normSq_pos {N : ℕ} {z : Fin N → ℂ} (hz : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {n : ℕ} (hn : n < N) :
    0 < atomicPolynomialNormSq z w (finiteOPUCPolynomial z w n) := by
  have hP := finiteOPUCPolynomial_isMonicOfDegree z w n
  exact atomicPolynomialNormSq_pos_of_natDegree_lt hz hw hP.ne_zero (by rwa [hP.natDegree_eq])

private theorem pow_mul_star_pow_of_norm_one {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) :
    x ^ n * star (x ^ n) = 1 := by
  have he : x * star x = 1 := by
    simpa only [Complex.star_def, hx, Complex.ofReal_one, one_pow] using Complex.mul_conj' x
  rw [star_pow, ← mul_pow, he, one_pow]

private theorem pow_mul_star_pow_eq_of_le {x : ℂ} (hx : ‖x‖ = 1) {k n : ℕ} (hkn : k ≤ n) :
    x ^ (n - k) * star (x ^ n) = star (x ^ k) := by
  have hSplit : x ^ n = x ^ k * x ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc
    x ^ (n - k) * star (x ^ n) = (x ^ (n - k) * star (x ^ (n - k))) * star (x ^ k) := by
      rw [hSplit, star_mul]
      ring
    _ = _ := by rw [pow_mul_star_pow_of_norm_one hx, one_mul]

/-- Reversal exchanges the low moments on the unit circle with conjugated
moments of the forward polynomial in the opposite order. -/
theorem atomicPolynomialInner_Xpow_reversed {N : ℕ} {z : Fin N → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (w : Fin N → ℝ) {n k : ℕ} (hkn : k ≤ n) :
    atomicPolynomialInner z w (X ^ k) (finiteOPUCReversed z w n) =
      star (atomicPolynomialInner z w (X ^ (n - k)) (finiteOPUCPolynomial z w n)) := by
  simp only [atomicPolynomialInner, eval_X_pow, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hP : (finiteOPUCPolynomial z w n).eval (z i) =
      (z i) ^ n * star ((finiteOPUCReversed z w n).eval (z i)) := by
    rw [finiteOPUCPolynomial_eval, finiteOPUCReversed_eval]
    exact szegoPhi_eq_reversal_on_circle (finiteVerblunsky z w) (hz i) n
  have hPc := congrArg star hP
  rw [star_mul, star_star] at hPc
  have hw : star (w i : ℂ) = (w i : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [star_mul, star_mul, star_star, hw, hPc]
  calc
    _ = ((z i) ^ (n - k) * star ((z i) ^ n)) * (w i : ℂ) *
        (finiteOPUCReversed z w n).eval (z i) := by rw [pow_mul_star_pow_eq_of_le (hz i) hkn]
    _ = _ := by ring

private theorem atomicPolynomialInner_one_reversed_eq_self {N : ℕ}
    {z : Fin N → ℂ} (hz : ∀ i, ‖z i‖ = 1) (w : Fin N → ℝ) (n : ℕ)
    (hOrth : ∀ k < n, atomicPolynomialInner z w (X ^ k) (finiteOPUCPolynomial z w n) = 0) :
    atomicPolynomialInner z w 1 (finiteOPUCReversed z w n) =
      atomicPolynomialInner z w (finiteOPUCPolynomial z w n) (finiteOPUCPolynomial z w n) := by
  let P := finiteOPUCPolynomial z w n
  have hP : IsMonicOfDegree P n := finiteOPUCPolynomial_isMonicOfDegree z w n
  have hDeg : P.natDegree < n + 1 := by rw [hP.natDegree_eq]; exact Nat.lt_succ_self _
  have hLead : P.coeff n = 1 := ((isMonicOfDegree_iff P n).mp hP).2
  have hS := atomicPolynomialInner_left_eq_sum_coeff z w P hDeg
  have hS₀ : (∑ k ∈ Finset.range n, star (P.coeff k) * atomicPolynomialInner z w (X ^ k) P) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hOrth k (Finset.mem_range.mp hk), mul_zero]
  rw [Finset.sum_range_succ, hS₀, hLead, star_one, one_mul, zero_add] at hS
  have hR := atomicPolynomialInner_Xpow_reversed hz w (Nat.zero_le n)
  rw [pow_zero, Nat.sub_zero, ← hS] at hR
  rw [hR, atomicPolynomialInner_self, Complex.star_def, Complex.conj_ofReal]

/-- The forward Szegő polynomials are orthogonal to every lower monomial,
including the degree N polynomial on an N-point support. -/
theorem finiteOPUCPolynomial_orthogonal_monomial {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (n : ℕ) (hn : n ≤ N) :
    ∀ k < n, atomicPolynomialInner z w (X ^ k) (finiteOPUCPolynomial z w n) = 0 := by
  induction n with
  | zero =>
    intro k h
    omega
  | succ j ih =>
    have hj : j < N := by omega
    have hOld := ih hj.le
    intro k hk
    rw [finiteOPUCPolynomial_succ, atomicPolynomialInner_sub_right, atomicPolynomialInner_C_mul_right]
    cases k with
    | zero =>
      rw [pow_zero, atomicPolynomialInner_one_reversed_eq_self hUnit w j hOld,
        finiteVerblunsky_projection]
      apply sub_eq_zero.mpr
      symm
      apply div_mul_cancel₀
      rw [atomicPolynomialInner_self]
      exact Complex.ofReal_ne_zero.mpr (finiteOPUC_normSq_pos hDistinct hw hj).ne'
    | succ k =>
      have hkn : k + 1 ≤ j := by omega
      have hStep :
          atomicPolynomialInner z w (X ^ (k + 1)) (X * finiteOPUCPolynomial z w j) = 0 := by
        rw [pow_succ', atomicPolynomialInner_X_mul_X_mul hUnit, hOld k (by omega)]
      rw [hStep, atomicPolynomialInner_Xpow_reversed hUnit w hkn, hOld (j - (k + 1)) (by omega),
        star_zero, mul_zero, sub_zero]

theorem finiteOPUCPolynomial_orthogonal {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {n : ℕ} (hn : n ≤ N) {p : ℂ[X]}
    (hp : p.natDegree < n) :
    atomicPolynomialInner z w p (finiteOPUCPolynomial z w n) = 0 := by
  rw [atomicPolynomialInner_left_eq_sum_coeff z w _ hp]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [finiteOPUCPolynomial_orthogonal_monomial hUnit hDistinct hw n hn k (Finset.mem_range.mp hk), mul_zero]

theorem finiteOPUCReversed_normSq_eq {N : ℕ} {z : Fin N → ℂ}
    (hUnit : ∀ i, ‖z i‖ = 1) (w : Fin N → ℝ) (n : ℕ) :
    atomicPolynomialNormSq z w (finiteOPUCReversed z w n) =
      atomicPolynomialNormSq z w (finiteOPUCPolynomial z w n) := by
  rw [atomicPolynomialNormSq, atomicPolynomialNormSq]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteOPUCReversed_eval, finiteOPUCPolynomial_eval,
    norm_szegoPhi_eq_rev_on_circle _ (hUnit i)]

/-- The squared norms satisfy the multiplicative Szegő recurrence. -/
theorem finiteOPUC_normSq_succ {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {n : ℕ} (hn : n < N) :
    atomicPolynomialNormSq z w (finiteOPUCPolynomial z w (n + 1)) =
      (1 - ‖finiteVerblunsky z w n‖ ^ 2) *
        atomicPolynomialNormSq z w (finiteOPUCPolynomial z w n) := by
  let P := finiteOPUCPolynomial z w n
  let Q := finiteOPUCReversed z w n
  let R := finiteOPUCPolynomial z w (n + 1)
  let a := finiteVerblunsky z w n
  let I := atomicPolynomialInner z w
  let H := atomicPolynomialNormSq z w
  have hR : R = X * P - C (star a) * Q := finiteOPUCPolynomial_succ z w n
  have hOrt : I Q R = 0 := finiteOPUCPolynomial_orthogonal hUnit hDistinct hw hn
    ((finiteOPUCReversed_natDegree_le z w n).trans_lt (Nat.lt_succ_self _))
  have hCross : I Q (X * P) = star a * I Q Q := by
    have h := hOrt
    dsimp only [I] at h ⊢
    rw [hR, atomicPolynomialInner_sub_right, atomicPolynomialInner_C_mul_right] at h
    exact sub_eq_zero.mp h
  have hCross' : I (X * P) Q = a * (H P : ℂ) := by
    have hNormQ : H Q = H P := finiteOPUCReversed_normSq_eq hUnit w n
    have hSwap : star (I Q (X * P)) = I (X * P) Q :=
      atomicPolynomialInner_star_swap z w Q (X * P)
    have hSelfQ : I Q Q = (H Q : ℂ) := atomicPolynomialInner_self z w Q
    rw [← hSwap, hCross, star_mul, star_star, hSelfQ, hNormQ,
      Complex.star_def, Complex.conj_ofReal, mul_comm]
  dsimp only [I] at hOrt hCross'
  apply Complex.ofReal_injective
  change (H R : ℂ) = ((1 - ‖a‖ ^ 2) * H P : ℝ)
  calc
    (H R : ℂ) = I R R := (atomicPolynomialInner_self z w R).symm
    _ = I (X * P - C (star a) * Q) R := by rw [← hR]
    _ = I (X * P) R := by
      dsimp only [I]
      rw [atomicPolynomialInner_sub_left, atomicPolynomialInner_C_mul_left, hOrt, mul_zero, sub_zero]
    _ = I (X * P) (X * P) - star a * I (X * P) Q := by
      dsimp only [I]
      rw [hR, atomicPolynomialInner_sub_right, atomicPolynomialInner_C_mul_right]
    _ = (H P : ℂ) - star a * (a * (H P : ℂ)) := by
      dsimp only [I]
      rw [atomicPolynomialInner_X_mul_X_mul hUnit, atomicPolynomialInner_self, hCross']
    _ = _ := by
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast
      ring

theorem finiteOPUC_normSq_eq_mass_mul_prod {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (n : ℕ) (hn : n ≤ N) :
    atomicPolynomialNormSq z w (finiteOPUCPolynomial z w n) =
      (∑ i, w i) * ∏ j ∈ Finset.range n, (1 - ‖finiteVerblunsky z w j‖ ^ 2) := by
  induction n with
  | zero => simp [atomicPolynomialNormSq]
  | succ n ih =>
    have hn' : n < N := hn
    rw [finiteOPUC_normSq_succ hUnit hDistinct hw hn', ih hn'.le, Finset.prod_range_succ]
    ring

theorem finiteOPUC_normSq_prod {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (hwSum : ∑ i, w i = 1) (n : ℕ) (hn : n ≤ N) :
    atomicPolynomialNormSq z w (finiteOPUCPolynomial z w n) =
      ∏ j ∈ Finset.range n, (1 - ‖finiteVerblunsky z w j‖ ^ 2) := by
  rw [finiteOPUC_normSq_eq_mass_mul_prod hUnit hDistinct hw n hn, hwSum, one_mul]

/-- The terminal polynomial agrees with the monic product of all the nodes. -/
theorem finiteOPUCPolynomial_terminal {N : ℕ} (hN : 0 < N)
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    finiteOPUCPolynomial z w N = ∏ i, (X - C (z i)) := by
  let P := finiteOPUCPolynomial z w N
  let Q := ∏ i, (X - C (z i))
  have hP : IsMonicOfDegree P N := finiteOPUCPolynomial_isMonicOfDegree z w N
  have hQm (i : Fin N) : (X - C (z i)).Monic := monic_X_sub_C _
  have hQ : IsMonicOfDegree Q N := by
    refine ⟨?_, monic_prod_of_monic _ _ fun i _ => hQm i⟩
    rw [show Q = _ from rfl, natDegree_prod_of_monic _ _ fun i _ => hQm i]
    simp
  have hQEval (i : Fin N) : Q.eval (z i) = 0 := by
    rw [show Q = _ from rfl, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  have hDiff : (P - Q).natDegree < N := hP.natDegree_sub_lt hN.ne' hQ
  have hOrt : atomicPolynomialInner z w (P - Q) P = 0 :=
    finiteOPUCPolynomial_orthogonal hUnit hDistinct hw le_rfl hDiff
  have hInnerQ : atomicPolynomialInner z w Q P = 0 := by
    simp [atomicPolynomialInner, hQEval]
  rw [atomicPolynomialInner_sub_left, hInnerQ, sub_zero, atomicPolynomialInner_self] at hOrt
  have hNP : atomicPolynomialNormSq z w P = 0 := Complex.ofReal_eq_zero.mp hOrt
  have hPEval := (atomicPolynomialNormSq_eq_zero_iff z hw P).mp hNP
  have hZero : P - Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hDistinct
    · intro i
      simp [hPEval i, hQEval i]
    · simpa using hDiff
  exact sub_eq_zero.mp hZero

theorem finiteOPUC_normSq_terminal {N : ℕ} (hN : 0 < N)
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    atomicPolynomialNormSq z w (finiteOPUCPolynomial z w N) = 0 := by
  rw [finiteOPUCPolynomial_terminal hN hUnit hDistinct hw, atomicPolynomialNormSq_eq_zero_iff z hw]
  intro i
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- The terminal coordinate is determined by the product of the nodes. -/
theorem star_finiteVerblunsky_terminal_eq_prod {N : ℕ} (hN : 0 < N)
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    star (finiteVerblunsky z w (N - 1)) = -∏ i, (-z i) := by
  rw [finiteVerblunsky_eq_neg_star_coeff_zero, star_neg, star_star, show N - 1 + 1 = N by omega,
    coeff_zero_eq_eval_zero, finiteOPUCPolynomial_terminal hN hUnit hDistinct hw, eval_prod]
  simp

theorem norm_finiteVerblunsky_lt_one {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) {n : ℕ} (hn : n + 1 < N) :
    ‖finiteVerblunsky z w n‖ < 1 := by
  have hOld := finiteOPUC_normSq_pos hDistinct hw (show n < N by omega)
  have hNext := finiteOPUC_normSq_pos hDistinct hw hn
  rw [finiteOPUC_normSq_succ hUnit hDistinct hw (by omega : n < N)] at hNext
  have hFac := pos_of_mul_pos_left hNext hOld.le
  nlinarith [norm_nonneg (finiteVerblunsky z w n)]

theorem norm_finiteVerblunsky_terminal {N : ℕ} (hN : 0 < N)
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    ‖finiteVerblunsky z w (N - 1)‖ = 1 := by
  have hn : N - 1 < N := by omega
  have hNorm := finiteOPUC_normSq_succ hUnit hDistinct hw hn
  rw [show N - 1 + 1 = N by omega, finiteOPUC_normSq_terminal hN hUnit hDistinct hw] at hNorm
  have hFac := (mul_eq_zero.mp hNorm.symm).resolve_right (finiteOPUC_normSq_pos hDistinct hw hn).ne'
  nlinarith [norm_nonneg (finiteVerblunsky z w (N - 1))]

end SineBetaMom

end
