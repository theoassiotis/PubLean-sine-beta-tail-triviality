/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedDegreeBounds

/-! # Highest homogeneous components under bounded products and substitutions -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem homogeneousComponent_mul_of_degree_le {σ : Type*}
    (p q : MvPolynomial σ ℝ) (a b : ℕ) (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  ext d
  by_cases hd : d.degree = a + b
  · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hd, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    apply sum_congr rfl
    intro uv huv
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases hu : p.coeff uv.1 = 0
    · simp only [hu, ite_self, zero_mul]
    by_cases hv : q.coeff uv.2 = 0
    · simp only [hv, ite_self, mul_zero]
    have hdu : uv.1.degree ≤ a := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hu)).trans hp
    have hdv : uv.2.degree ≤ b := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hv)).trans hq
    have hsum : uv.1.degree + uv.2.degree = a + b := by
      rw [← map_add Finsupp.degree, mem_antidiagonal.mp huv, hd]
    simp only [show uv.1.degree = a by omega, show uv.2.degree = b by omega, ite_true]
  · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right hd]
    symm
    exact ((MvPolynomial.homogeneousComponent_isHomogeneous a p).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous b q)).coeff_eq_zero hd

theorem totalDegree_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i :=
  (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum hf)

theorem homogeneousComponent_prod_of_degree_le {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    MvPolynomial.homogeneousComponent (∑ i ∈ s, d i) (∏ i ∈ s, f i) =
      ∏ i ∈ s, MvPolynomial.homogeneousComponent (d i) (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi,
      homogeneousComponent_mul_of_degree_le _ _ _ _ (hf i (mem_insert_self _ _))
        (totalDegree_prod_le s f d (fun j hj => hf j (mem_insert_of_mem hj))),
      ih (fun j hj => hf j (mem_insert_of_mem hj)), prod_insert hi]

theorem homogeneousComponent_pow_of_degree_le {σ : Type*} (p : MvPolynomial σ ℝ)
    (a k : ℕ) (hp : p.totalDegree ≤ a) :
    MvPolynomial.homogeneousComponent (k * a) (p ^ k) =
      MvPolynomial.homogeneousComponent a p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul,
      homogeneousComponent_mul_of_degree_le _ _ _ _
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)) hp, ih, pow_succ]

theorem homogeneousComponent_eval₂_linear_top {σ : Type*}
    (f : σ → MvPolynomial σ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (htop : ∀ i, MvPolynomial.homogeneousComponent 1 (f i) = MvPolynomial.X i)
    (p : MvPolynomial σ ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.eval₂ MvPolynomial.C f p) =
      MvPolynomial.homogeneousComponent d p := by
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [MvPolynomial.eval₂_eq, map_sum, map_sum]
  apply sum_congr rfl
  intro m hm
  have hmd : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hp
  have hmon : (MvPolynomial.monomial m (p.coeff m)).totalDegree ≤ m.degree :=
    MvPolynomial.totalDegree_monomial_le _ _
  have heval : (MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, f i ^ m i).totalDegree ≤ m.degree := by
    have he := totalDegree_eval₂_affine_le f hf (MvPolynomial.monomial m (p.coeff m))
    rw [MvPolynomial.eval₂_monomial] at he
    exact he.trans hmon
  rcases hmd.lt_or_eq with hlt | heq
  · rw [MvPolynomial.homogeneousComponent_eq_zero d _ (heval.trans_lt hlt),
      MvPolynomial.homogeneousComponent_eq_zero d _ (hmon.trans_lt hlt)]
  · rw [← heq, MvPolynomial.homogeneousComponent_C_mul]
    have hpow (i : σ) : (f i ^ m i).totalDegree ≤ m i := by
      simpa using (MvPolynomial.totalDegree_pow (f i) (m i)).trans (Nat.mul_le_mul_left (m i) (hf i))
    have hprod := homogeneousComponent_prod_of_degree_le m.support (fun i => f i ^ m i) (fun i => m i)
      (fun i _ => hpow i)
    change MvPolynomial.homogeneousComponent m.degree (∏ i ∈ m.support, f i ^ m i) = _ at hprod
    rw [hprod]
    simp_rw [show ∀ i, MvPolynomial.homogeneousComponent (m i) (f i ^ m i) = MvPolynomial.X i ^ m i from
      fun i => by simpa only [mul_one, htop] using homogeneousComponent_pow_of_degree_le (f i) 1 (m i) (hf i)]
    rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial (p.coeff m) rfl),
      MvPolynomial.monomial_eq]
    rfl

theorem homogeneousComponent_X_add_C {n : ℕ} (i : Fin n) (c : ℝ) :
    MvPolynomial.homogeneousComponent 1 (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.X i := by
  rw [map_add, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X _ _),
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) c)]
  simp

theorem homogeneousComponent_subsetShift {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent d (subsetShift s p) = MvPolynomial.homogeneousComponent d p := by
  change MvPolynomial.homogeneousComponent d
    (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i - if i ∈ s then 1 else 0) p) = _
  apply homogeneousComponent_eval₂_linear_top _ _ _ p d hp
  · intro i
    by_cases hi : i ∈ s
    · simpa only [hi, ite_true, MvPolynomial.C_1, MvPolynomial.totalDegree_X] using
        MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (R := ℝ) i) 1
    · simp only [hi, ite_false, sub_zero, MvPolynomial.totalDegree_X, le_refl]
  · intro i
    by_cases hi : i ∈ s
    · simpa only [hi, ite_true, map_neg, map_one, sub_eq_add_neg] using homogeneousComponent_X_add_C i (-1)
    · simp only [hi, ite_false, sub_zero]
      exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X _ _)

end CBetaE

end
