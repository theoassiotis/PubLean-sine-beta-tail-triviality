/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SekiguchiRowPrincipalSymbol

/-! # The differential highest homogeneous action of the shifted operator -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def differentialSekiguchiSeed {n : ℕ} (delta t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s : Finset (Fin n), (∏ i ∈ s, sekiguchiRowShift i) *
    (∏ i ∈ univ \ s, sekiguchiDifferentialRow delta t i) * mixedPartial s p

noncomputable def differentialSekiguchiOperator {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  ⟨alternationQuotient (differentialSekiguchiSeed delta t p.val), isSymmetric_alternationQuotient _⟩

theorem differentialSekiguchiOperator_spec {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    polynomialAlternation (differentialSekiguchiSeed delta t p.val) =
      circularVandermonde n * (differentialSekiguchiOperator delta t p).val := alternationQuotient_spec _

theorem homogeneousComponent_shiftedSekiguchiSeed {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent ((∑ i : Fin n, (n - 1 - i.val)) + d)
        (shiftedSekiguchiSeed delta t p) =
      differentialSekiguchiSeed delta t (MvPolynomial.homogeneousComponent d p) := by
  rw [shiftedSekiguchiSeed_differences, map_sum, differentialSekiguchiSeed]
  apply sum_congr rfl
  intro s _
  by_cases hsmall : d < s.card
  · rw [(subsetDifference_degree_control s p d hp).1 hsmall,
      mixedPartial_eq_zero_of_card_gt s _ d (MvPolynomial.homogeneousComponent_isHomogeneous d p) hsmall,
      mul_zero, mul_zero, map_zero]
  · have hcard : s.card ≤ d := by omega
    let a := ∑ i ∈ s, ((n - 1 - i.val) + 1)
    let b := ∑ i ∈ univ \ s, (n - 1 - i.val)
    have hsel : (∏ i ∈ s, sekiguchiRowShift i).totalDegree ≤ a := by
      exact totalDegree_prod_le _ _ _ (fun i _ => (totalDegree_sekiguchiRowShift n i).le)
    have hother : (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i)).totalDegree ≤ b :=
      totalDegree_prod_le _ _ _ (fun i _ => totalDegree_sekiguchiRowDifference_le delta t i)
    have hweight : ((∏ i ∈ s, sekiguchiRowShift i) *
        (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i))).totalDegree ≤ a + b :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hsel hother)
    have hsum : a + b = (∑ i : Fin n, (n - 1 - i.val)) + s.card := by
      have hs := sum_sdiff (subset_univ s) (f := fun i : Fin n => n - 1 - i.val)
      have ha : a = (∑ i ∈ s, (n - 1 - i.val)) + s.card := by
        simp only [a, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      dsimp only [b]
      omega
    have hselHC : MvPolynomial.homogeneousComponent a (∏ i ∈ s, sekiguchiRowShift i) =
        ∏ i ∈ s, sekiguchiRowShift i :=
      MvPolynomial.homogeneousComponent_eq_self
        (MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X_pow i _))
    have hotherHC : MvPolynomial.homogeneousComponent b
        (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i)) =
        ∏ i ∈ univ \ s, sekiguchiDifferentialRow delta t i := by
      rw [homogeneousComponent_prod_of_degree_le _ _ _ (fun i _ => totalDegree_sekiguchiRowDifference_le delta t i)]
      apply prod_congr rfl
      intro i _
      exact homogeneousComponent_sekiguchiRowDifference delta t i
    have he : (∑ i : Fin n, (n - 1 - i.val)) + d = (a + b) + (d - s.card) := by omega
    rw [he, homogeneousComponent_mul_of_degree_le _ _ _ _ hweight
      (subsetDifference_degree_control s p d hp).2,
      homogeneousComponent_mul_of_degree_le _ _ _ _ hsel hother,
      hselHC, hotherHC, homogeneousComponent_subsetDifference s p d hp hcard]

noncomputable def symmetricHomogeneousComponent {n : ℕ} (d : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  ⟨MvPolynomial.homogeneousComponent d p.val, by
    intro e
    rw [MvPolynomial.rename_homogeneousComponent, p.property e]⟩

theorem homogeneousComponent_shiftedSekiguchiOperator {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (d : ℕ) (hp : p.val.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent d (shiftedSekiguchiOperator delta t p).val =
      (differentialSekiguchiOperator delta t (symmetricHomogeneousComponent d p)).val := by
  have he := congrArg (MvPolynomial.homogeneousComponent ((∑ i : Fin n, (n - 1 - i.val)) + d))
    (shiftedSekiguchiOperator_spec delta t p)
  rw [homogeneousComponent_polynomialAlternation, homogeneousComponent_shiftedSekiguchiSeed delta t p.val d hp] at he
  change polynomialAlternation (differentialSekiguchiSeed delta t (symmetricHomogeneousComponent d p).val) = _ at he
  rw [differentialSekiguchiOperator_spec,
    homogeneousComponent_mul_of_degree_le _ _ _ _ (isHomogeneous_circularVandermonde n).totalDegree_le
      ((totalDegree_shiftedSekiguchiOperator_le delta t p).trans hp),
    MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_circularVandermonde n)] at he
  exact mul_left_cancel₀ (circularVandermonde_ne_zero n) he.symm

end CBetaE

end
