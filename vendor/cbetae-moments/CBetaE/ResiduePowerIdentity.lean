/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ResidueChangeOfVariables
public import CBetaE.SymmetricPairPowers

/-! # The Dirichlet density in interlacing gap coordinates -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def dixonCrossProduct {m n : ℕ} (z : Fin m → ℝ)
    (a : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, |z i - y j| ^ (a i - 1)

noncomputable def dixonUpperProduct {n : ℕ} (z a : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then |z i - z j| ^ (a i + a j - 1) else 1

theorem dixonUpperProduct_pos {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    (a : Fin (n + 1) → ℝ) : 0 < dixonUpperProduct z a := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (fun he => hij.ne (hz.injective he)))) _
  · exact zero_lt_one

theorem interlacingResidue_eq_abs_ratio {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) (i : Fin (n + 1)) :
    interlacingResidue z hz y i =
      (∏ j : Fin n, |z i - y j|) / ∏ j ∈ Finset.univ.erase i, |z i - z j| := by
  calc
    _ = |interlacingResidue z hz y i| := (abs_of_pos (interlacingResidue_pos hz hy i)).symm
    _ = _ := by simp only [interlacingResidue, abs_div, Finset.abs_prod]

theorem interlacingResidue_product_powers {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    (a : Fin (n + 1) → ℝ) {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) :
    (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1)) =
      dixonCrossProduct z a y /
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, |z i - z j| ^ (a i - 1)) := by
  have he (i : Fin (n + 1)) : (interlacingResidue z hz y i) ^ (a i - 1) =
      (∏ j : Fin n, |z i - y j| ^ (a i - 1)) /
        (∏ j ∈ Finset.univ.erase i, |z i - z j| ^ (a i - 1)) := by
    rw [interlacingResidue_eq_abs_ratio hz hy i,
      Real.div_rpow (Finset.prod_nonneg fun j _ => abs_nonneg _)
        (Finset.prod_nonneg fun j _ => abs_nonneg _)]
    rw [finset_prod_rpow_nonneg _ _ (fun j _ => abs_nonneg _) (a i - 1),
      finset_prod_rpow_nonneg _ _ (fun j _ => abs_nonneg _) (a i - 1)]
  simp_rw [he, Finset.prod_div_distrib]
  rfl

/-- All poles and lower-row gaps have been accounted for in the Jacobian factor. -/
theorem residue_dirichlet_density_eq_dixon {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    (a : Fin (n + 1) → ℝ) {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) :
    (absoluteVandermonde y / absoluteVandermonde z) *
        (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1)) =
      (absoluteVandermonde y * dixonCrossProduct z a y) / dixonUpperProduct z a := by
  rw [interlacingResidue_product_powers hz a hy]
  have he : dixonUpperProduct z a = absoluteVandermonde z *
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, |z i - z j| ^ (a i - 1)) :=
    (absoluteVandermonde_mul_pair_powers z a hz.injective).symm
  rw [he]
  exact div_mul_div_comm _ _ _ _

end CBetaE

end
