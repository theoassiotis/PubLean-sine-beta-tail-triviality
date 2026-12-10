/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.EulerPairSums

/-! # Scalar staircase weights in the second spectral coefficient -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def staircaseSum (n : ℕ) : ℝ := ∑ i : Fin n, (n - 1 - i.val : ℕ)

noncomputable def staircasePairSum (n : ℕ) : ℝ :=
  ∑ ij ∈ circularPairs n, ((n - 1 - ij.1.val : ℕ) : ℝ) * (n - 1 - ij.2.val : ℕ)

theorem sum_coordinate_complement_weights {n : ℕ} (c : Fin n → ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) :
    (∑ i : Fin n, f i * ∑ j ∈ univ \ {i}, MvPolynomial.C (c j)) =
      MvPolynomial.C (∑ j, c j) * (∑ i, f i) - ∑ i, MvPolynomial.C (c i) * f i := by
  have hc (i : Fin n) : (∑ j ∈ univ \ {i}, MvPolynomial.C (σ := Fin n) (c j)) =
      MvPolynomial.C (∑ j, c j) - MvPolynomial.C (c i) := by
    have he := sum_sdiff (subset_univ ({i} : Finset (Fin n))) (f := fun j => (MvPolynomial.C (c j) : MvPolynomial (Fin n) ℝ))
    rw [sum_singleton] at he
    have hfull : (∑ j : Fin n, MvPolynomial.C (σ := Fin n) (c j)) = MvPolynomial.C (∑ j, c j) :=
      (map_sum MvPolynomial.C c univ).symm
    rw [hfull] at he
    exact eq_sub_iff_add_eq.mpr he
  simp_rw [hc]
  calc
    _ = ∑ i : Fin n, (MvPolynomial.C (∑ j, c j) * f i - MvPolynomial.C (c i) * f i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum]

theorem sum_coordinate_complement_staircase {n : ℕ} (delta : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (∑ i : Fin n, jackEuler i p * ∑ j ∈ univ \ {i}, MvPolynomial.C (delta * (n - 1 - j.val : ℕ))) =
      MvPolynomial.C (delta * staircaseSum n) * (∑ i, jackEuler i p) -
        MvPolynomial.C delta * ∑ i : Fin n, MvPolynomial.C ((n - 1 - i.val : ℕ) : ℝ) * jackEuler i p := by
  rw [sum_coordinate_complement_weights]
  have hs : (∑ j : Fin n, delta * ((n - 1 - j.val : ℕ) : ℝ)) = delta * staircaseSum n := by
    rw [staircaseSum, mul_sum]
  rw [hs]
  simp only [map_mul, mul_sum, mul_assoc]

theorem sum_pair_staircase_weights (n : ℕ) (delta : ℝ) :
    (∑ ij ∈ circularPairs n,
      MvPolynomial.C (delta * (n - 1 - ij.1.val : ℕ)) * MvPolynomial.C (delta * (n - 1 - ij.2.val : ℕ))) =
      (MvPolynomial.C (delta ^ 2 * staircasePairSum n) : MvPolynomial (Fin n) ℝ) := by
  rw [map_mul, staircasePairSum, map_sum, mul_sum]
  apply sum_congr rfl
  intro ij _
  simp only [map_mul, map_pow]
  ring

theorem coeff_sourceSpectralProduct_second {n : ℕ} (hn : 2 ≤ n) (delta : ℝ) (top : Signature n) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (MvPolynomial.C (signatureSpectralNode delta top i)))).coeff (n - 2) =
      (MvPolynomial.C (∑ ij ∈ circularPairs n, signatureSpectralNode delta top ij.1 * signatureSpectralNode delta top ij.2) :
        MvPolynomial (Fin n) ℝ) := by
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa only [card_univ, Fintype.card_fin] using (show n - 2 ≤ n by omega))]
  simp only [card_univ, Fintype.card_fin]
  rw [show n - (n - 2) = 2 by omega, sum_powersetCard_two_univ, map_sum]
  apply sum_congr rfl
  intro ij hij
  rw [prod_pair (ne_of_lt (mem_filter.mp hij).2), map_mul]

end CBetaE

end
