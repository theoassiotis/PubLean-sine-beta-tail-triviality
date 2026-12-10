/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularDensityGradient
public import CBetaE.CircleChordLogDerivative

/-! # Logarithmic density gradient and its exact values on collisions -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem circleChordTorusDerivative_self (delta : ℝ) (s : Angle) :
    circleChordTorusDerivative delta s s = 0 := by
  simp only [circleChordTorusDerivative, sub_self, inner_zero_left, mul_zero, zero_mul]

theorem circleChordTorusProductDerivative_eq_zero_of_collision {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (t : Angle)
    (j : ι) (hj : j ∈ s) (he : t = z j) :
    circleChordTorusProductDerivative s delta z t = 0 := by
  unfold circleChordTorusProductDerivative
  apply sum_eq_zero
  intro k hk
  by_cases hkj : k = j
  · rw [hkj, he, circleChordTorusDerivative_self, mul_zero]
  · have hp : (∏ l ∈ s.erase k, ‖unitPoint t - unitPoint (z l)‖ ^ (2 * delta)) = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hkj, hj⟩)
      simp only [he, sub_self, norm_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0)]
    rw [hp, zero_mul]

theorem cbetaDensitySliceConstant_eq_zero_of_collision {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i j k : Fin n)
    (hjk : j < k) (hji : j ≠ i) (hki : k ≠ i) (he : theta j = theta k) :
    cbetaDensitySliceConstant (2 * delta) theta i = 0 := by
  unfold cbetaDensitySliceConstant
  have hp : (∏ p ∈ (circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)),
      ‖unitPoint (theta p.1) - unitPoint (theta p.2)‖ ^ (2 * delta)) = 0 := by
    apply prod_eq_zero (show (j, k) ∈ (circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)) from by
      simp only [mem_filter, circularPairs, mem_univ, true_and, not_or]
      exact ⟨hjk, hji, hki⟩)
    simp only [he, sub_self, norm_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0)]
  rw [hp, mul_zero]

theorem cbetaDensityGradient_eq_zero_of_not_injective {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) (hn : ¬ Function.Injective theta) :
    cbetaDensityGradient delta i theta = 0 := by
  simp only [Function.Injective] at hn
  push Not at hn
  obtain ⟨j, k, he, hjk⟩ := hn
  by_cases hij : i = j
  · subst i
    unfold cbetaDensityGradient
    rw [circleChordTorusProductDerivative_eq_zero_of_collision (univ.erase j) hd theta (theta j) k
      (mem_erase.mpr ⟨Ne.symm hjk, mem_univ _⟩) he, mul_zero]
  · by_cases hik : i = k
    · subst i
      unfold cbetaDensityGradient
      rw [circleChordTorusProductDerivative_eq_zero_of_collision (univ.erase k) hd theta (theta k) j
        (mem_erase.mpr ⟨hjk, mem_univ _⟩) he.symm, mul_zero]
    · unfold cbetaDensityGradient
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · rw [cbetaDensitySliceConstant_eq_zero_of_collision hd theta i j k hlt (Ne.symm hij) (Ne.symm hik) he, zero_mul]
      · rw [cbetaDensitySliceConstant_eq_zero_of_collision hd theta i k j hlt (Ne.symm hik) (Ne.symm hij) he.symm, zero_mul]

theorem circleChordTorusProductDerivative_eq_log {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (t : Angle)
    (hne : ∀ j ∈ s, unitPoint t ≠ unitPoint (z j)) :
    (circleChordTorusProductDerivative s delta z t : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * delta *
        (∏ j ∈ s, (‖unitPoint t - unitPoint (z j)‖ ^ (2 * delta) : ℝ)) *
          ∑ j ∈ s, (unitPoint t + unitPoint (z j)) / (unitPoint t - unitPoint (z j)) := by
  unfold circleChordTorusProductDerivative
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hgap : unitPoint t - unitPoint (z j) ≠ 0 := sub_ne_zero.mpr (hne j hj)
  have hdj := circleChordTorusDerivative_mul_gap hd (z j) t
  have he : (circleChordTorusDerivative delta (z j) t : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * delta *
        (‖unitPoint t - unitPoint (z j)‖ ^ (2 * delta) : ℝ) *
          (unitPoint t + unitPoint (z j)) / (unitPoint t - unitPoint (z j)) :=
    (eq_div_iff hgap).mpr hdj
  rw [he, ← prod_erase_mul s (fun k => ((‖unitPoint t - unitPoint (z k)‖ ^ (2 * delta) : ℝ) : ℂ)) hj]
  ring

theorem cbetaDensityGradient_eq_log {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (theta : Fin n → Angle) (i : Fin n) :
    (cbetaDensityGradient delta i theta : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * delta *
        (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
          ∑ j ∈ univ.erase i,
            (unitPoint (theta i) + unitPoint (theta j)) / (unitPoint (theta i) - unitPoint (theta j)) := by
  by_cases hn : Function.Injective theta
  · have hne : ∀ j ∈ univ.erase i, unitPoint (theta i) ≠ unitPoint (theta j) := by
      intro j hj he
      exact (mem_erase.mp hj).1 (hn (unitPoint_injective he)).symm
    unfold cbetaDensityGradient
    rw [Complex.ofReal_mul, circleChordTorusProductDerivative_eq_log (univ.erase i) hd theta (theta i) hne]
    have hw := cbetaDensity_update_eq_chordProduct hd theta i
      (AddCircle.equivIco (1 : ℝ) 0 (theta i) : ℝ)
    rw [AddCircle.coe_equivIco, Function.update_eq_self] at hw
    rw [hw]
    unfold circleChordProduct circleChordWeight
    rw [AddCircle.coe_equivIco]
    push_cast
    ring
  · have hw : cbetaDensity (2 * delta) (by positivity) theta = 0 := by
      have hnpos : ¬ 0 < cbetaDensity (2 * delta) (by positivity) theta :=
        mt (cbetaDensity_pos_iff_injective (by positivity) theta).mp hn
      exact le_antisymm (le_of_not_gt hnpos) (cbetaDensity_nonneg (by positivity) theta)
    rw [cbetaDensityGradient_eq_zero_of_not_injective hd theta i hn, hw,
      Complex.ofReal_zero, mul_zero, zero_mul]

end CBetaE

end
