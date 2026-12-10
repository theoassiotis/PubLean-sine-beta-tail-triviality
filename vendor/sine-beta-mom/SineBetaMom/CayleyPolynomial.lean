module

public import SineBetaMom.CayleyCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

/-- Characteristic polynomial of the Cayley coordinates divided by the rank. -/
noncomputable def cayleyScaledCharacteristic {N : ℕ} (u : Angles N) (z : ℂ) : ℂ :=
  ∏ j, (1 - z * ((u j : ℂ) / (N : ℂ)))

private theorem cayleyPolynomialFactor (u : ℝ) (t : ℂ) :
    ((Complex.exp (2 * Complex.I * t) - unitPoint (principalAngle (cayleyAngle u))) /
        (1 - unitPoint (principalAngle (cayleyAngle u)))) *
      Complex.exp (-Complex.I * t) = Complex.cos t - (u : ℂ) * Complex.sin t := by
  let U : ℂ := unitPoint (principalAngle (cayleyAngle u))
  have hRat : U = ((u : ℂ) + Complex.I) / ((u : ℂ) - Complex.I) :=
    unitPoint_principalCayleyAngle u
  have hDen : (u : ℂ) - Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  have hU : (1 - U) ≠ 0 := by
    rw [hRat, one_sub_div hDen, div_ne_zero_iff]
    refine ⟨?_, hDen⟩
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  have hexp₁ : Complex.exp (2 * Complex.I * t) * Complex.exp (-Complex.I * t) =
      Complex.exp (t * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp₂ : Complex.exp (-Complex.I * t) = Complex.cos t - Complex.sin t * Complex.I := by
    rw [show -Complex.I * t = (-t) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
  change ((Complex.exp (2 * Complex.I * t) - U) / (1 - U)) * _ = _
  rw [div_mul_eq_mul_div, div_eq_iff hU, sub_mul, hexp₁, hexp₂,
    Complex.exp_mul_I]
  have hRatio : (1 + U) = Complex.I * (u : ℂ) * (1 - U) := by
    rw [hRat, one_add_div hDen, one_sub_div hDen, ← mul_div_assoc]
    apply congrArg (fun w : ℂ => w / ((u : ℂ) - Complex.I))
    linear_combination (2 * (u : ℂ)) * Complex.I_sq
  have hSin : Complex.I * (1 + U) = -(u : ℂ) * (1 - U) := by
    rw [hRatio]
    linear_combination ((u : ℂ) * (1 - U)) * Complex.I_sq
  linear_combination Complex.sin t * hSin

/-- Exact finite centred polynomial in real Cayley coordinates, at every complex argument. -/
theorem centredQ_principalCayleyAngle {N : ℕ} (hN : 0 < N) (u : Angles N) (z : ℂ) :
    centredQ (fun j => principalAngle (cayleyAngle (u j))) z =
      ∏ j, (Complex.cos (z / (2 * (N : ℂ))) - (u j : ℂ) * Complex.sin (z / (2 * (N : ℂ)))) := by
  let t := z / (2 * (N : ℂ))
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : Complex.I * z / (N : ℂ) = 2 * Complex.I * t := by
    unfold t
    field_simp
  have hc : Complex.exp (-Complex.I * z / 2) =
      ∏ _ : Fin N, Complex.exp (-Complex.I * t) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1
    unfold t
    field_simp
  rw [centredQ, scaledQ, hz, q, hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => cayleyPolynomialFactor (u j) t

/-- The compact-open change of argument from the real Cayley row to the secular row. -/
noncomputable def cayleyRescaledArgument (N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ) * Complex.tan (z / (2 * (N : ℂ)))

theorem centredQ_eq_cayleyScaledCharacteristic {N : ℕ} (hN : 0 < N) (u : Angles N) (z : ℂ)
    (hcos : Complex.cos (z / (2 * (N : ℂ))) ≠ 0) :
    centredQ (fun j => principalAngle (cayleyAngle (u j))) z =
      (Complex.cos (z / (2 * (N : ℂ)))) ^ N *
        cayleyScaledCharacteristic u (cayleyRescaledArgument N z) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hPow (c : ℂ) : c ^ N = ∏ _ : Fin N, c := by simp
  rw [centredQ_principalCayleyAngle hN, cayleyScaledCharacteristic, cayleyRescaledArgument,
    hPow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Complex.tan]
  field_simp

end SineBetaMom

end
