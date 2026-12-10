/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordWeights
public import CBetaE.CircularEnsemble

/-! # Exact Vandermonde form and collision support of the source CbetaE density -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem real_rpow_finsetProd {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i ^ r) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, Real.one_rpow]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self _ _)) (prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

theorem cbetaDensity_eq_prod_circularPairs {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) :
    cbetaDensity beta hb theta = cbetaNormalization n beta *
      ∏ ij ∈ circularPairs n, ‖unitPoint (theta ij.1) - unitPoint (theta ij.2)‖ ^ beta := by
  rw [cbetaDensity, prod_circularPairs]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  have hs : (univ.filter fun j : Fin n => i < j) = Ioi i := by ext j; simp
  rw [hs]

theorem cbetaDensity_eq_norm_vandermonde {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) :
    cbetaDensity beta hb theta = cbetaNormalization n beta *
      ‖MvPolynomial.eval₂ Complex.ofRealHom (fun i => unitPoint (theta i)) (circularVandermonde n)‖ ^ beta := by
  rw [cbetaDensity_eq_prod_circularPairs]
  simp only [circularVandermonde, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_X, norm_prod]
  rw [real_rpow_finsetProd _ _ (fun _ _ => norm_nonneg _) beta]

theorem cbetaDensity_eq_zero_of_collision {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) (i j : Fin n) (hij : i < j)
    (he : unitPoint (theta i) = unitPoint (theta j)) : cbetaDensity beta hb theta = 0 := by
  rw [cbetaDensity_eq_prod_circularPairs]
  have hp : (∏ ij ∈ circularPairs n, ‖unitPoint (theta ij.1) - unitPoint (theta ij.2)‖ ^ beta) = 0 := by
    apply prod_eq_zero (mem_filter.mpr ⟨mem_univ (i, j), hij⟩)
    simp only [he, sub_self, norm_zero, Real.zero_rpow (ne_of_gt hb)]
  rw [hp, mul_zero]

theorem cbetaDensity_pos_iff_nodes_injective {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) :
    0 < cbetaDensity beta hb theta ↔ Function.Injective (fun i => unitPoint (theta i)) := by
  constructor
  · intro hpos i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · rw [cbetaDensity_eq_zero_of_collision hb theta i j hij he] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    · rw [cbetaDensity_eq_zero_of_collision hb theta j i hji he.symm] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
  · intro hinj
    rw [cbetaDensity_eq_prod_circularPairs]
    apply mul_pos (cbetaNormalization_pos n hb)
    apply prod_pos
    intro ij hij
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (ne_of_lt (mem_filter.mp hij).2)))) beta

theorem unitPoint_injective : Function.Injective unitPoint := by
  intro a b he
  have hc : AddCircle.toCircle a = AddCircle.toCircle b := by
    apply Subtype.ext
    simpa only [unitPoint, fourier_apply, one_zsmul] using he
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero hc

theorem cbetaDensity_pos_iff_injective {n : ℕ} {beta : ℝ} (hb : 0 < beta)
    (theta : Fin n → Angle) : 0 < cbetaDensity beta hb theta ↔ Function.Injective theta := by
  rw [cbetaDensity_pos_iff_nodes_injective]
  exact ⟨fun h i j he => h (congrArg unitPoint he), fun h => unitPoint_injective.comp h⟩

end CBetaE

end
