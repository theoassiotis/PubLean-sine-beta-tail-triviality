module

public import SineBetaMom.ReversedCanonicalVolterra
public import SineBetaMom.DiracGreenEigenfunction
import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix MeasureTheory Set
open scoped Interval Matrix

namespace SineBetaMom

private def reversedCanonicalEntry (i j : Fin 2) : ReversedCanonicalCoefficient :=
  (if i = 0 then ContinuousLinearMap.inl ℝ ℝ ℝ else ContinuousLinearMap.inr ℝ ℝ ℝ).comp
    (if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The four canonical coefficients after writing H₂(t)=t^a W(t).
The weighted primitive accounts for the derivative of the prefactor. -/
@[no_expose]
noncomputable def reversedDiracWeightedCoefficient (P : DiracPath) (a t : ℝ) :
    ReversedCanonicalCoefficient :=
  let R := diracHamiltonian P t
  (R 1 0) • reversedCanonicalEntry 0 0 +
    (t^a * R 1 1) • reversedCanonicalEntry 0 1 +
    (-(t^(-a) * R 0 0)) • reversedCanonicalEntry 1 0 +
    (-R 0 1) • reversedCanonicalEntry 1 1

theorem reversedDiracWeightedCoefficient_apply (P : DiracPath) (a t : ℝ)
    (u : ReversedCanonicalPair) :
    reversedDiracWeightedCoefficient P a t u =
      (diracHamiltonian P t 1 0 * u.1 + (t^a * diracHamiltonian P t 1 1) * u.2,
        -(t^(-a) * diracHamiltonian P t 0 0) * u.1 - diracHamiltonian P t 0 1 * u.2) := by
  apply Prod.ext <;>
    simp [reversedDiracWeightedCoefficient, reversedCanonicalEntry, sub_eq_add_neg]

theorem intervalIntegrable_reversedDiracWeightedCoefficient {P : DiracPath} {a T : ℝ} (hT : 0 ≤ T)
    (h₀₀ : IntervalIntegrable (fun t => t^(-a) * diracHamiltonian P t 0 0) volume 0 T)
    (h₀₁ : IntervalIntegrable (fun t => diracHamiltonian P t 0 1) volume 0 T)
    (h₁₀ : IntervalIntegrable (fun t => diracHamiltonian P t 1 0) volume 0 T)
    (h₁₁ : IntervalIntegrable (fun t => t^a * diracHamiltonian P t 1 1) volume 0 T) :
    IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have h1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h₁₀).smul_const (reversedCanonicalEntry 0 0)
  have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h₁₁).smul_const
    (reversedCanonicalEntry 0 1)
  have h3 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h₀₀).neg.smul_const
    (reversedCanonicalEntry 1 0)
  have h4 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h₀₁).neg.smul_const
    (reversedCanonicalEntry 1 1)
  exact ((h1.add h2).add h3).add h4

/-- Returning to the original two coordinates recovers the exact
canonical differential coefficient, including its spectral sign. -/
theorem diracCanonicalRHS_reversedDiracWeightedCoefficient {P : DiracPath} {t : ℝ}
    (ht : 0 < t) (a z : ℝ) (u : ReversedCanonicalPair) :
    diracCanonicalRHS P z t ![u.1, t^a * u.2] =
      ![z * (reversedDiracWeightedCoefficient P a t u).1,
        z * (t^a * (reversedDiracWeightedCoefficient P a t u).2)] := by
  have hCancel : t^a * t^(-a) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  rw [reversedDiracWeightedCoefficient_apply]
  ext i
  fin_cases i
  · change (diracCanonicalRHS P z t ![u.1,t^a*u.2]) 0 =
      z * (diracHamiltonian P t 1 0 * u.1 + (t^a * diracHamiltonian P t 1 1) * u.2)
    simp only [diracCanonicalRHS, diracJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · change (diracCanonicalRHS P z t ![u.1,t^a*u.2]) 1 =
      z * (t^a * (-(t^(-a) * diracHamiltonian P t 0 0) * u.1 - diracHamiltonian P t 0 1 * u.2))
    simp only [diracCanonicalRHS, diracJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (z * diracHamiltonian P t 0 0 * u.1) * hCancel

end SineBetaMom

end
