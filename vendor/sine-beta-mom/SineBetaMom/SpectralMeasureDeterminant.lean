module

public import SineBetaMom.Ensembles
import SineBetaMom.FiniteLaws
import SineBetaMom.FiniteCorrelation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Matrix

namespace SineBetaMom

/-- The atomic moment matrix factors through the weighted Vandermonde
matrix. For points on the circle this is the spectral-coordinate side
of the determinant identity in Killip–Nenciu, Lemma 4.1. -/
theorem det_atomicMomentMatrix {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n =>
      ∑ k, star (z k)^i.val * (w k : ℂ) * (z k)^j.val).det =
      (((∏ k, w k) * pairProduct (fun i j => ‖z i-z j‖^2)) : ℂ) := by
  let V := Matrix.vandermonde z
  let D := Matrix.diagonal fun k => (w k : ℂ)
  have hGram : (Matrix.of fun i j : Fin n =>
      ∑ k, star (z k)^i.val * (w k : ℂ) * (z k)^j.val) = Vᴴ * (D * V) := by
    ext i j
    simp [V, D, Matrix.mul_apply, Matrix.vandermonde, Matrix.diagonal_apply, mul_assoc]
  have hVandermonde : ‖V.det‖^2 = pairProduct (fun i j => ‖z i-z j‖^2) := by
    have hFilter (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
      ext j
      simp
    rw [show V.det = _ from Matrix.det_vandermonde z, pairProduct]
    simp only [norm_prod, ← Finset.prod_pow, hFilter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split <;> simp [norm_sub_rev (z j) (z i)]
  rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal]
  change star V.det * ((∏ k, (w k : ℂ)) * V.det) = _
  calc
    _ = (∏ k, (w k : ℂ)) * (V.det * star V.det) := by ring
    _ = _ := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hVandermonde,
        Complex.ofReal_prod]

/-- Killip–Nenciu's Toeplitz determinant in the radian angle convention.
The entries use the integer moments indexed by row minus column. -/
theorem det_circularToeplitzMomentMatrix {n : ℕ} (θ : Angles n) (w : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n =>
      ∑ k, (w k : ℂ) * unitPoint (θ k)^((i.val : ℤ)-(j.val : ℤ))).det =
      (((∏ k, w k) * circularWeight 2 θ) : ℂ) := by
  let T := Matrix.of fun i j : Fin n =>
    ∑ k, (w k : ℂ) * unitPoint (θ k)^((i.val : ℤ)-(j.val : ℤ))
  have hM : T.transpose = Matrix.of (fun i j : Fin n =>
      ∑ k, star (unitPoint (θ k))^i.val * (w k : ℂ) * unitPoint (θ k)^j.val) := by
    ext i j
    change (∑ k, (w k : ℂ) * unitPoint (θ k)^((j.val : ℤ)-(i.val : ℤ))) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    have hNonzero : unitPoint (θ k) ≠ 0 := by
      intro h
      have hN := norm_unitPoint (θ k)
      simp [h] at hN
    rw [zpow_sub₀ hNonzero, zpow_natCast, zpow_natCast, Complex.star_def,
      ← Complex.inv_eq_conj (norm_unitPoint _), inv_pow, div_eq_mul_inv]
    ring
  change T.det = _
  rw [← Matrix.det_transpose T, hM, det_atomicMomentMatrix]
  simp only [circularWeight, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]

/-- The determinant tilt in Killip–Nenciu Proposition 4.2 gives the
β-ensemble weight and the Dirichlet factors, including for β below two. -/
theorem circularWeight_mul_spectralDeterminant_rpow {n : ℕ} (β : ℝ)
    (θ : Angles n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hθ : ∀ i, θ i ∈ angleInterval) (hDistinct : Function.Injective θ) :
    circularWeight 2 θ * ((∏ k, w k) * circularWeight 2 θ)^(β/2-1) =
      circularWeight β θ * ∏ k, (w k)^(β/2-1) := by
  have hC : 0 < circularWeight 2 θ := circularWeight_pos 2 hθ hDistinct
  have hW : 0 ≤ ∏ k, w k := Finset.prod_nonneg fun i _ => (hw i).le
  have hPow : (circularWeight 2 θ)^(β/2) = circularWeight β θ := by
    let f (i j : Fin n) : ℝ := if i < j then ‖unitPoint (θ i) - unitPoint (θ j)‖^(2 : ℝ) else 1
    have hf (i j : Fin n) : 0 ≤ f i j := by
      dsimp [f]
      split <;> positivity
    change (∏ i, ∏ j, f i j)^(β/2) = _
    rw [prod_rpow_nonneg _ _ (fun i _ => Finset.prod_nonneg fun j _ => hf i j)]
    unfold circularWeight pairProduct
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_rpow_nonneg _ _ (fun j _ => hf i j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [f]
    split
    · rw [← Real.rpow_mul (norm_nonneg _), show 2*(β/2) = β by ring]
    · exact Real.one_rpow _
  rw [Real.mul_rpow hW hC.le, prod_rpow_nonneg _ _ (fun i _ => (hw i).le)]
  have hCombine : circularWeight 2 θ * (circularWeight 2 θ)^(β/2-1) = circularWeight β θ := by
    have h := Real.rpow_add hC 1 (β/2-1)
    rw [show 1+(β/2-1) = β/2 by ring, Real.rpow_one, hPow] at h
    exact h.symm
  calc
    _ = (circularWeight 2 θ * (circularWeight 2 θ)^(β/2-1)) * ∏ k, (w k)^(β/2-1) := by ring
    _ = _ := by rw [hCombine]

end SineBetaMom

end
