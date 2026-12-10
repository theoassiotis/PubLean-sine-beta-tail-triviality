/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergKernel

/-! # Endpoint factorisation for the two Dixon-Anderson orders in Selberg's proof -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def selbergEndpointParameters (n : ℕ) (a b c : ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons b (Fin.snoc (fun _ : Fin n => c) a)

theorem dixonUpperProduct_cons {n : ℕ} (u beta : ℝ) (z a : Fin n → ℝ) :
    dixonUpperProduct (Fin.cons u z : Fin (n + 1) → ℝ) (Fin.cons beta a : Fin (n + 1) → ℝ) =
      (∏ j : Fin n, |u - z j| ^ (beta + a j - 1)) * dixonUpperProduct z a := by
  unfold dixonUpperProduct
  rw [Fin.prod_univ_succ]
  have hfirst : (∏ j : Fin (n + 1), if (0 : Fin (n + 1)) < j then
      |(Fin.cons u z : Fin (n + 1) → ℝ) 0 - (Fin.cons u z : Fin (n + 1) → ℝ) j| ^ ((Fin.cons beta a : Fin (n + 1) → ℝ) 0 + (Fin.cons beta a : Fin (n + 1) → ℝ) j - 1) else 1) =
      ∏ j : Fin n, |u - z j| ^ (beta + a j - 1) := by
    rw [Fin.prod_univ_succ]
    simp only [lt_self_iff_false, ite_false, Fin.cons_zero, Fin.cons_succ, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    rw [ite_eq_left (show (0 : Fin (n + 1)) < j.succ by change 0 < j.val + 1; omega)]
  rw [hfirst]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp only [not_lt_zero, ite_false, one_mul, Fin.succ_lt_succ_iff, Fin.cons_succ]

theorem dixonUpperProduct_snoc {n : ℕ} (v gamma : ℝ) (z a : Fin n → ℝ) :
    dixonUpperProduct (Fin.snoc z v : Fin (n + 1) → ℝ) (Fin.snoc a gamma : Fin (n + 1) → ℝ) =
      dixonUpperProduct z a * (∏ i : Fin n, |z i - v| ^ (a i + gamma - 1)) := by
  unfold dixonUpperProduct
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1), if Fin.last n < j then
      |(Fin.snoc z v : Fin (n + 1) → ℝ) (Fin.last n) - (Fin.snoc z v : Fin (n + 1) → ℝ) j| ^
        ((Fin.snoc a gamma : Fin (n + 1) → ℝ) (Fin.last n) + (Fin.snoc a gamma : Fin (n + 1) → ℝ) j - 1) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [ite_eq_right (not_lt.mpr (Fin.le_last j))]
  rw [hlast, mul_one]
  have hrow (i : Fin n) :
      (∏ j : Fin (n + 1), if i.castSucc < j then
        |(Fin.snoc z v : Fin (n + 1) → ℝ) i.castSucc - (Fin.snoc z v : Fin (n + 1) → ℝ) j| ^
          ((Fin.snoc a gamma : Fin (n + 1) → ℝ) i.castSucc + (Fin.snoc a gamma : Fin (n + 1) → ℝ) j - 1) else 1) =
      (∏ j : Fin n, if i < j then |z i - z j| ^ (a i + a j - 1) else 1) *
        |z i - v| ^ (a i + gamma - 1) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true,
      Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib]

theorem dixonCrossProduct_cons {m n : ℕ} (u beta : ℝ) (z a : Fin m → ℝ) (y : Fin n → ℝ) :
    dixonCrossProduct (Fin.cons u z : Fin (m + 1) → ℝ) (Fin.cons beta a : Fin (m + 1) → ℝ) y =
      (∏ j : Fin n, |u - y j| ^ (beta - 1)) * dixonCrossProduct z a y := by
  unfold dixonCrossProduct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem dixonCrossProduct_snoc {m n : ℕ} (v gamma : ℝ) (z a : Fin m → ℝ) (y : Fin n → ℝ) :
    dixonCrossProduct (Fin.snoc z v : Fin (m + 1) → ℝ) (Fin.snoc a gamma : Fin (m + 1) → ℝ) y =
      dixonCrossProduct z a y * (∏ j : Fin n, |v - y j| ^ (gamma - 1)) := by
  unfold dixonCrossProduct
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem dixonCrossProduct_transpose_const {m n : ℕ} (z : Fin m → ℝ) (y : Fin n → ℝ) (c : ℝ) :
    dixonCrossProduct z (fun _ => c) y = dixonCrossProduct y (fun _ => c) z := by
  unfold dixonCrossProduct
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_sub_comm]

theorem selbergEndpointParameters_pos (n : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, 0 < selbergEndpointParameters n a b c i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [selbergEndpointParameters, Fin.cons_zero] using hb
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [selbergEndpointParameters, Fin.cons_succ, Fin.snoc_last] using ha
    · simpa only [selbergEndpointParameters, Fin.cons_succ, Fin.snoc_castSucc] using hc

theorem prod_Gamma_selbergEndpointParameters (n : ℕ) (a b c : ℝ) :
    (∏ i, Real.Gamma (selbergEndpointParameters n a b c i)) =
      Real.Gamma a * Real.Gamma b * Real.Gamma c ^ n := by
  rw [Fin.prod_univ_succ]
  simp only [selbergEndpointParameters, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem sum_selbergEndpointParameters (n : ℕ) (a b c : ℝ) :
    (∑ i, selbergEndpointParameters n a b c i) = a + b + (n : ℝ) * c := by
  rw [Fin.sum_univ_succ]
  simp only [selbergEndpointParameters, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem dixonCrossProduct_endpoints {n : ℕ} (a b c : ℝ) (z : Fin n → ℝ)
    {y : Fin (n + 1) → ℝ} (hy : y ∈ orderedUnitRegion (n + 1)) :
    dixonCrossProduct (Continuous.edgeExtension z) (selbergEndpointParameters n a b c) y =
      selbergEndpointProduct a b y * dixonCrossProduct y (fun _ => c) z := by
  rw [Continuous.edgeExtension, selbergEndpointParameters, dixonCrossProduct_cons, dixonCrossProduct_snoc,
    dixonCrossProduct_transpose_const z y c]
  have hfirst : (∏ j : Fin (n + 1), |1 - y j| ^ (b - 1)) =
      ∏ j : Fin (n + 1), (1 - y j) ^ (b - 1) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [abs_of_pos (sub_pos.mpr (hy.2 j).2)]
  have hlast : (∏ j : Fin (n + 1), |0 - y j| ^ (a - 1)) =
      ∏ j : Fin (n + 1), (y j) ^ (a - 1) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [zero_sub, abs_neg, abs_of_pos (hy.2 j).1]
  rw [hfirst, hlast]
  simp only [selbergEndpointProduct, Finset.prod_mul_distrib]
  ring

theorem dixonUpperProduct_endpoints {n : ℕ} (a b c : ℝ) {z : Fin n → ℝ}
    (hz : z ∈ orderedUnitRegion n) :
    dixonUpperProduct (Continuous.edgeExtension z) (selbergEndpointParameters n a b c) =
      (absoluteVandermonde z) ^ (2 * c - 1) * selbergEndpointProduct (a + c) (b + c) z := by
  rw [Continuous.edgeExtension, selbergEndpointParameters, dixonUpperProduct_cons, dixonUpperProduct_snoc]
  have hfirst : (∏ j : Fin (n + 1),
      |1 - (Fin.snoc z (0 : ℝ) : Fin (n + 1) → ℝ) j| ^
        (b + (Fin.snoc (fun _ : Fin n => c) a : Fin (n + 1) → ℝ) j - 1)) =
      ∏ j : Fin n, (1 - z j) ^ (b + c - 1) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_zero, abs_one, Real.one_rpow, mul_one]
    apply Finset.prod_congr rfl
    intro j _
    rw [abs_of_pos (sub_pos.mpr (hz.2 j).2)]
  have hlast : (∏ j : Fin n, |z j - 0| ^ (c + a - 1)) =
      ∏ j : Fin n, (z j) ^ (a + c - 1) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [sub_zero, abs_of_pos (hz.2 j).1, show c + a - 1 = a + c - 1 by ring]
  rw [hfirst, hlast, dixonUpperProduct_const]
  simp only [selbergEndpointProduct, Finset.prod_mul_distrib]
  ring

end CBetaE

end
