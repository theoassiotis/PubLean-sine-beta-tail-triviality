module

public import SineBetaMom.FiniteJacobiDirac
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

private theorem exp_twice_sub (a b : ℂ) :
    Complex.exp (2 * (b * Complex.I)) - Complex.exp (2 * (a * Complex.I)) =
      Complex.exp ((a+b) * Complex.I) *
        (Complex.exp (-(a-b) * Complex.I) - Complex.exp ((a-b) * Complex.I)) := by
  rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
    show (a+b)*Complex.I + -(a-b)*Complex.I = 2*(b*Complex.I) by ring,
    show (a+b)*Complex.I + (a-b)*Complex.I = 2*(a*Complex.I) by ring]

/-- A single centered, normalized linear factor in its sine form. -/
theorem centred_linearFactor_eq_sinRatio (a b : ℂ) :
    (Complex.exp (2 * (b * Complex.I)) - Complex.exp (2 * (a * Complex.I))) /
        (1 - Complex.exp (2 * (a * Complex.I))) * Complex.exp (-(b * Complex.I)) =
      Complex.sin (a-b) / Complex.sin a := by
  let S (c : ℂ) := Complex.exp (-c * Complex.I) - Complex.exp (c * Complex.I)
  have hNum : Complex.exp (2 * (b * Complex.I)) - Complex.exp (2 * (a * Complex.I)) =
      Complex.exp ((a+b) * Complex.I) * S (a-b) := exp_twice_sub a b
  have hDen : 1 - Complex.exp (2 * (a * Complex.I)) = Complex.exp (a * Complex.I) * S a := by
    simpa [S] using exp_twice_sub a 0
  have hPhase : Complex.exp ((a+b) * Complex.I) * Complex.exp (-(b * Complex.I)) =
      Complex.exp (a * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hNum, hDen, div_mul_eq_mul_div]
  have hMul : (Complex.exp ((a+b)*Complex.I) * S (a-b)) * Complex.exp (-(b*Complex.I)) =
      Complex.exp (a*Complex.I) * S (a-b) := by
    rw [mul_right_comm, hPhase]
  rw [hMul, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hEq (c : ℂ) : Complex.sin c = S c * (Complex.I / 2) := by
    rw [Complex.sin]
    exact mul_div_assoc _ _ _
  rw [hEq, hEq, mul_div_mul_right _ _ (div_ne_zero Complex.I_ne_zero (by norm_num))]

/-- The sine-product expression in (24), valid for complex spectral
parameters with the half-frequency centering. -/
theorem centredQ_eq_finiteJacobiSinProduct {N : ℕ} (hN : 0 < N) (θ : Angles N) (z : ℂ) :
    centredQ θ z = ∏ j, Complex.sin ((θ j : ℂ)/2 - z/(2*(N:ℂ))) / Complex.sin ((θ j : ℂ)/2) := by
  let b := z/(2*(N:ℂ))
  have hCast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hFreq : 2 * (b * Complex.I) = Complex.I*z/(N:ℂ) := by
    dsimp [b]
    field_simp
  have hPhase : Complex.exp (-(b * Complex.I))^N = Complex.exp (-Complex.I*z/2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [b]
    field_simp
  have hProd : (∏ _j : Fin N, Complex.exp (-(b * Complex.I))) =
      Complex.exp (-(b * Complex.I))^N := by simp
  unfold centredQ scaledQ q
  rw [← hPhase, ← hProd, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hA : Complex.exp (2 * (((θ j : ℂ)/2) * Complex.I)) = unitPoint (θ j) := by
    unfold unitPoint
    congr 1
    ring
  simpa only [hFreq, hA] using centred_linearFactor_eq_sinRatio ((θ j : ℂ)/2) b

theorem finiteJacobiSecular_eq_sinProduct {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hθ : Function.Injective fun j => unitPoint (θ j)) (hAtOne : ∀ j, unitPoint (θ j) ≠ 1)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (z : ℂ) :
    finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N z =
      ∏ j, Complex.sin ((θ j : ℂ)/2 - z/(2*(N:ℂ))) / Complex.sin ((θ j : ℂ)/2) :=
  (finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw z).trans
    (centredQ_eq_finiteJacobiSinProduct hN θ z)

private theorem finiteJacobiFrequency_eq_unitPoint_iff {N : ℕ} (hN : 0 < N) (θ : ℝ) (z : ℂ) :
    Complex.exp (Complex.I * z / (N : ℂ)) = unitPoint θ ↔
      ∃ k : ℤ, z = (((N : ℝ) * θ + (2 * Real.pi * N) * (k : ℝ) : ℝ) : ℂ) := by
  have hCast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [unitPoint, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ Complex.I_ne_zero
    push_cast
    linear_combination (div_eq_iff hCast).mp hk
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

private theorem centredQ_eq_zero_iff_node {N : ℕ} (θ : Angles N)
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (z : ℂ) :
    centredQ θ z = 0 ↔ ∃ j : Fin N, Complex.exp (Complex.I * z / (N : ℂ)) = unitPoint (θ j) := by
  rw [centredQ, scaledQ, q, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, div_eq_zero_iff, sub_eq_zero, or_iff_left
    (Ne.symm (hAtOne _))]

/-- The finite secular zero set is exactly the periodic lift on the
`x=Nθ` scale, including the assertion that the zeros are all real. -/
theorem finiteJacobiSecular_eq_zero_iff {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hθ : Function.Injective fun j => unitPoint (θ j)) (hAtOne : ∀ j, unitPoint (θ j) ≠ 1)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (z : ℂ) :
    finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N z = 0 ↔
      ∃ (j : Fin N) (k : ℤ), z = (((N : ℝ) * θ j + (2 * Real.pi * N) * (k : ℝ) : ℝ) : ℂ) := by
  rw [finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw, centredQ_eq_zero_iff_node θ hAtOne]
  simp only [finiteJacobiFrequency_eq_unitPoint_iff hN]

/-- The derivative of the normalized secular polynomial after spectral
lifting is nonzero at each zero. -/
theorem finiteJacobiSecular_deriv_ne_zero_at_zero {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hθ : Function.Injective fun j => unitPoint (θ j)) (hAtOne : ∀ j, unitPoint (θ j) ≠ 1)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) {z : ℂ}
    (hz : finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N z = 0) :
    deriv (finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N) z ≠ 0 := by
  classical
  have hCast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hLaw := finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw
  rw [hLaw] at hz
  obtain ⟨i,hi⟩ := (centredQ_eq_zero_iff_node θ hAtOne z).mp hz
  let f (j : Fin N) (u : ℂ) := (Complex.exp (Complex.I * u / (N:ℂ)) - unitPoint (θ j)) /
    (1 - unitPoint (θ j))
  let g (u : ℂ) := Complex.exp (-Complex.I * u / 2) *
    ∏ j ∈ Finset.univ.erase i, f j u
  have hFactor : f i * g =
      finiteJacobiSecular (modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)) N := by
    funext u
    rw [hLaw, centredQ, scaledQ, q]
    change f i u * (Complex.exp (-Complex.I * u / 2) * ∏ j ∈ Finset.univ.erase i, f j u) =
      (∏ j, f j u) * Complex.exp (-Complex.I * u / 2)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  have hDiff (j : Fin N) : DifferentiableAt ℂ (f j) z := by unfold f; fun_prop
  have hg : DifferentiableAt ℂ g z := by
    unfold g
    refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.fun_finsetProd ?_)
    exact fun j _ => hDiff j
  have hf0 : f i z = 0 := by simp [f,hi]
  have hg0 : g z ≠ 0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    unfold f
    apply div_ne_zero _ (sub_ne_zero.mpr (hAtOne j).symm)
    exact sub_ne_zero.mpr fun he => hji (hθ (he.symm.trans hi))
  let L (u : ℂ) := Complex.I * u / (N:ℂ)
  have hL : HasDerivAt L (Complex.I / (N:ℂ)) z := by
    simpa only [L, id_eq, mul_one] using (((hasDerivAt_id z).const_mul Complex.I).div_const (N:ℂ))
  have hF : HasDerivAt (f i) ((Complex.exp (L z) * (Complex.I / (N:ℂ))) / (1-unitPoint (θ i))) z :=
    ((hL.cexp).sub_const (unitPoint (θ i))).div_const (1 - unitPoint (θ i))
  have hDer := (hF.mul hg.hasDerivAt).deriv
  rw [hFactor, hf0, zero_mul, add_zero] at hDer
  rw [hDer]
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero Complex.I_ne_zero hCast))
      (sub_ne_zero.mpr (hAtOne i).symm)) hg0

end SineBetaMom

end
