module

public import SineBetaMom.FiniteOPUC
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Polynomial
open scoped BigOperators

namespace SineBetaMom

/-- A common scaling of all atomic masses scales the polynomial inner product. -/
theorem atomicPolynomialInner_weight_mul {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    (c : ℝ) (p q : ℂ[X]) :
    atomicPolynomialInner z (fun i => c * w i) p q =
      (c : ℂ) * atomicPolynomialInner z w p q := by
  simp only [atomicPolynomialInner, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The projection is unchanged by a nonzero common scaling of the masses. -/
theorem atomicSzegoProjection_weight_mul {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    {c : ℝ} (hc : c ≠ 0) (p : ℂ[X]) :
    atomicSzegoProjection z (fun i => c * w i) p = atomicSzegoProjection z w p := by
  simp only [atomicSzegoProjection, atomicPolynomialInner_weight_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc)

/-- Both finite monic Szegő polynomials are invariant under common nonzero
weight scaling, without restrictions on the nodes or on the polynomial degree. -/
theorem finiteOPUCPair_weight_mul {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : ℕ) :
    finiteOPUCPair z (fun i => c * w i) j = finiteOPUCPair z w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [finiteOPUCPair, ih, atomicSzegoProjection_weight_mul z w hc]

theorem finiteVerblunsky_weight_mul {N : ℕ} (z : Fin N → ℂ) (w : Fin N → ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : ℕ) :
    finiteVerblunsky z (fun i => c * w i) j = finiteVerblunsky z w j := by
  have hp := congrArg Prod.fst (finiteOPUCPair_weight_mul z w hc j)
  simp only [finiteVerblunsky, hp, atomicSzegoProjection_weight_mul z w hc]

/-- Normalize every weight by the total raw mass. -/
noncomputable def normalizedSpectralGammaWeights {N : ℕ} (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i => w i / ∑ j, w j

theorem finiteOPUCPair_normalizedSpectralGammaWeights {N : ℕ} (z : Fin N → ℂ)
    {w : Fin N → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteOPUCPair z (normalizedSpectralGammaWeights w) j = finiteOPUCPair z w j := by
  change finiteOPUCPair z (fun i => w i / ∑ k, w k) j = _
  simpa only [div_eq_mul_inv, mul_comm]
    using finiteOPUCPair_weight_mul z w (inv_ne_zero hw) j

theorem finiteOPUCPolynomial_normalizedSpectralGammaWeights {N : ℕ} (z : Fin N → ℂ)
    {w : Fin N → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteOPUCPolynomial z (normalizedSpectralGammaWeights w) j = finiteOPUCPolynomial z w j :=
  congrArg Prod.fst (finiteOPUCPair_normalizedSpectralGammaWeights z hw j)

theorem finiteOPUCReversed_normalizedSpectralGammaWeights {N : ℕ} (z : Fin N → ℂ)
    {w : Fin N → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteOPUCReversed z (normalizedSpectralGammaWeights w) j = finiteOPUCReversed z w j :=
  congrArg Prod.snd (finiteOPUCPair_normalizedSpectralGammaWeights z hw j)

theorem finiteVerblunsky_normalizedSpectralGammaWeights {N : ℕ} (z : Fin N → ℂ)
    {w : Fin N → ℝ} (hw : (∑ i, w i) ≠ 0) (j : ℕ) :
    finiteVerblunsky z (normalizedSpectralGammaWeights w) j = finiteVerblunsky z w j := by
  change finiteVerblunsky z (fun i => w i / ∑ k, w k) j = _
  simpa only [div_eq_mul_inv, mul_comm]
    using finiteVerblunsky_weight_mul z w (inv_ne_zero hw) j

end SineBetaMom

end
