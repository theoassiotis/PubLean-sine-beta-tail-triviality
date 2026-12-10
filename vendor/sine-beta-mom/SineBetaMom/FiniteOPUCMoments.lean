module

public import SineBetaMom.FiniteOPUCOrthogonality
public import SineBetaMom.MonicMoments
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

open Polynomial
open scoped BigOperators Polynomial

namespace SineBetaMom

/-- The recursively computed coefficients produce the same polynomials as
the Szegő recurrence applied to the resulting coefficient sequence. -/
theorem finiteOPUCPair_eq_szegoPolynomialPair {N : ℕ}
    (z : Fin N → ℂ) (w : Fin N → ℝ) (j : ℕ) :
    finiteOPUCPair z w j = szegoPolynomialPair (finiteVerblunsky z w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Prod.ext
    · change finiteOPUCPolynomial z w (j + 1) = (szegoPolynomialPair (finiteVerblunsky z w) (j + 1)).1
      rw [finiteOPUCPolynomial_succ, szegoPolynomialPair]
      dsimp only
      change X * (finiteOPUCPair z w j).1 -
          C (star (finiteVerblunsky z w j)) * (finiteOPUCPair z w j).2 = _
      rw [ih]
    · change finiteOPUCReversed z w (j + 1) = (szegoPolynomialPair (finiteVerblunsky z w) (j + 1)).2
      rw [finiteOPUCReversed_succ, szegoPolynomialPair]
      dsimp only
      change (finiteOPUCPair z w j).2 -
          C (finiteVerblunsky z w j) * (X * (finiteOPUCPair z w j).1) = _
      rw [ih]

/-- The power moments of the atomic measure are the moments of the Szegő
coordinates, scaled by the mass. This includes the terminal moment. -/
theorem atomicPowerMoment_eq_mass_mul_szegoMoment {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (hDistinct : Function.Injective z)
    {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (j : ℕ) (hj : j ≤ N) :
    atomicPowerMoment z w j = ((∑ i, w i : ℝ) : ℂ) * szegoMoment (finiteVerblunsky z w) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [atomicPowerMoment, szegoMoment, Complex.ofReal_sum]
    | succ j =>
      have hj₀ : j < N := hj
      rw [atomicPowerMoment_succ_eq_verblunsky z w j (finiteOPUC_normSq_pos hDistinct hw hj₀).ne',
        finiteOPUC_normSq_eq_mass_mul_prod hUnit hDistinct hw j hj₀.le, Complex.ofReal_mul,
        szegoMoment, szegoNormProduct]
      have hP : finiteOPUCPolynomial z w j = (szegoPolynomialPair (finiteVerblunsky z w) j).1 :=
        congrArg Prod.fst (finiteOPUCPair_eq_szegoPolynomialPair z w j)
      rw [hP, ← Fin.sum_univ_eq_sum_range]
      have hLower :
          (∑ k : Fin j, ((szegoPolynomialPair (finiteVerblunsky z w) j).1).coeff k.val *
            atomicPowerMoment z w (k.val + 1)) =
          ((∑ i, w i : ℝ) : ℂ) *
            ∑ k : Fin j, ((szegoPolynomialPair (finiteVerblunsky z w) j).1).coeff k.val *
              szegoMoment (finiteVerblunsky z w) (k.val + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [ih (k.val + 1) (Nat.succ_lt_succ k.isLt)
          ((Nat.succ_le_of_lt k.isLt).trans hj₀.le)]
        ring
      rw [hLower]
      ring

/-- Negative integer moments are conjugates of positive moments for real
weights on the unit circle. -/
theorem atomicPowerMoment_star_eq_zpow_neg {N : ℕ}
    {z : Fin N → ℂ} (hUnit : ∀ i, ‖z i‖ = 1) (w : Fin N → ℝ) (j : ℕ) :
    star (atomicPowerMoment z w j) =
      ∑ i, (w i : ℂ) * (z i) ^ (-(j : ℤ)) := by
  rw [atomicPowerMoment, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw : star (w i : ℂ) = (w i : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [star_mul, hw, star_pow, Complex.star_def, ← Complex.inv_eq_conj (hUnit i),
    zpow_neg, zpow_natCast, inv_pow, mul_comm]

/-- On fixed distinct nodes the first N power moments determine the weights
by nonsingularity of the Vandermonde matrix. -/
theorem atomicWeight_eq_of_powerMoments_eq {N : ℕ} {z : Fin N → ℂ}
    (hDistinct : Function.Injective z) {w v : Fin N → ℝ}
    (hMom : ∀ j < N, atomicPowerMoment z w j = atomicPowerMoment z v j) :
    w = v := by
  let d (i : Fin N) : ℂ := (w i : ℂ) - (v i : ℂ)
  have hZero : d = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hDistinct
    intro j
    have h := hMom j.val j.isLt
    unfold atomicPowerMoment at h
    simp only [d, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  have h := congrFun hZero i
  change (w i : ℂ) - (v i : ℂ) = 0 at h
  exact Complex.ofReal_injective (sub_eq_zero.mp h)

end SineBetaMom

end
