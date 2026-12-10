module

public import SineBetaMom.FiniteJacobiDiracTransfer
public import SineBetaMom.FiniteOPUCOrthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Finset Matrix Polynomial
open scoped BigOperators ComplexConjugate

namespace SineBetaMom

/-- The terminal projection `[1, -x_N] H(1,z)` in (24). -/
noncomputable def finiteJacobiSecular (γ : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  let H := finiteJacobiDiracNode γ (z / (2 * (N : ℂ))) N
  H 0 - ((finiteJacobiWalk γ N).1 : ℂ) * H 1

private theorem finiteJacobiBasis_mul_terminal (x : ℝ) :
    finiteJacobiBasis * finiteJacobiX x 0 = !![1, -(x : ℂ); 1, -(x : ℂ)] := by
  simp [finiteJacobiBasis, finiteJacobiX]

/-- At the terminal unit coefficient the two components coincide. Their
common value is the secular projection times the centering phase's inverse. -/
theorem finiteJacobiSecular_eq_modifiedSzego (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) (hLast : ‖γ (N-1)‖ = 1) (hNe : γ (N-1) ≠ 1)
    (z : ℂ) :
    let p := modifiedSzegoPair γ (Complex.exp (Complex.I * z / (N : ℂ))) N
    (p.1 * Complex.exp (-Complex.I * z / 2), p.2 * Complex.exp (-Complex.I * z / 2)) =
      (finiteJacobiSecular γ N z, finiteJacobiSecular γ N z) := by
  let t := z / (2 * (N : ℂ))
  have hγ (k : ℕ) (hk : k < N) : γ k ≠ 1 := by
    by_cases hK : k+1 < N
    · intro h
      simpa [h] using hDisk k hK
    · have hEq : k = N-1 := by omega
      simpa only [hEq] using hNe
  have hy (k : ℕ) (hk : k < N) : (finiteJacobiWalk γ k).2 ≠ 0 :=
    (finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by omega))).ne'
  have hTerminal : (finiteJacobiWalk γ N).2 = 0 := by
    have hEq : N-1+1 = N := by omega
    simpa only [hEq] using finiteJacobiWalk_y_zero_succ γ (N-1) hLast hNe
  have hCast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hScale : 2 * (t * Complex.I) = Complex.I * z / (N : ℂ) := by
    dsimp [t]
    field_simp
  have hPhase : -(N : ℂ) * (t * Complex.I) = -Complex.I * z / 2 := by
    dsimp [t]
    field_simp
  have h := centredModifiedSzegoVec_eq_finiteJacobiDiracNode γ t hγ hy
  rw [hTerminal, Matrix.mulVec_mulVec, finiteJacobiBasis_mul_terminal] at h
  apply Prod.ext
  · have h0 := congrFun h 0
    change Complex.exp (-(N:ℂ) * (t * Complex.I)) *
      (modifiedSzegoPair γ (Complex.exp (2 * (t * Complex.I))) N).1 = _ at h0
    rw [hScale, hPhase] at h0
    simpa [finiteJacobiSecular, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, mul_comm, t] using h0
  · have h1 := congrFun h 1
    change Complex.exp (-(N:ℂ) * (t * Complex.I)) *
      (modifiedSzegoPair γ (Complex.exp (2 * (t * Complex.I))) N).2 = _ at h1
    rw [hScale, hPhase] at h1
    simpa [finiteJacobiSecular, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, mul_comm, t] using h1

/-- The finite characteristic polynomial normalized at one and centered at
half the total spectral scale equals the terminal secular projection. -/
theorem finiteJacobiSecular_eq_szegoPhi (α : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k+1 < N → ‖α k‖ < 1) (hLast : ‖α (N-1)‖ = 1)
    (hPhi : szegoPhi α N 1 ≠ 0) (z : ℂ) :
    finiteJacobiSecular (modifiedVerblunsky α) N z =
      (szegoPhi α N (Complex.exp (Complex.I * z / (N : ℂ))) / szegoPhi α N 1) *
        Complex.exp (-Complex.I * z / 2) := by
  let γ := modifiedVerblunsky α
  have hγDisk (k : ℕ) (hk : k+1 < N) : ‖γ k‖ < 1 := by
    simpa only [γ, norm_modifiedVerblunsky] using hDisk k hk
  have hγLast : ‖γ (N-1)‖ = 1 := by simpa only [γ, norm_modifiedVerblunsky] using hLast
  have hγNe : γ (N-1) ≠ 1 := by
    intro hOne
    have hf := szegoPhi_succ_one_factor α (N-1)
    have hEq : N-1+1 = N := by omega
    rw [hEq, show modifiedVerblunsky α (N-1) = 1 from hOne, sub_self, mul_zero] at hf
    exact hPhi hf
  have hNonzero (k : ℕ) (hk : k ≤ N) : szegoPhi α k 1 ≠ 0 := by
    by_cases hEq : k = N
    · simpa only [hEq] using hPhi
    · rw [szegoPhi_one_eq_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      intro h
      have hlt : ‖γ j‖ < 1 := hγDisk j (by have := Finset.mem_range.mp hj; omega)
      simp [show γ j = 1 from h.symm] at hlt
  have h := congrArg Prod.fst (finiteJacobiSecular_eq_modifiedSzego γ hN hγDisk hγLast hγNe z)
  dsimp only at h
  rw [modifiedSzegoPair_eq_normalized α _ hNonzero] at h
  exact h.symm

/-- Deterministic finite normalized Jacobi secular identity for any choice
of strictly positive weights on distinct angular nodes. -/
theorem finiteJacobiSecular_eq_centredQ {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hθ : Function.Injective fun j => unitPoint (θ j))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (z : ℂ) :
    finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N z =
      centredQ θ z := by
  let a := fun j => unitPoint (θ j)
  let α := finiteVerblunsky a w
  have hUnit (j : Fin N) : ‖a j‖ = 1 := norm_unitPoint _
  have hMonic (u : ℂ) : szegoPhi α N u = ∏ j, (u - a j) := by
    rw [← finiteOPUCPolynomial_eval, finiteOPUCPolynomial_terminal hN hUnit hθ hw]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
  have hNonzero : szegoPhi α N 1 ≠ 0 := by
    rw [hMonic]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hAtOne j).symm
  rw [finiteJacobiSecular_eq_szegoPhi α hN
    (fun k hk => norm_finiteVerblunsky_lt_one hUnit hθ hw hk)
    (norm_finiteVerblunsky_terminal hN hUnit hθ hw) hNonzero]
  simp [centredQ, scaledQ, q, hMonic, a, Finset.prod_div_distrib]

end SineBetaMom

end
