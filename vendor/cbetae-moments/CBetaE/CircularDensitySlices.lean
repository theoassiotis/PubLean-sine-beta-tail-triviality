/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordIntegrationByParts
public import CBetaE.CircularDensityVandermonde

/-! # Exact one-coordinate chord-product factorization of the CbetaE density -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

def circularIncidentPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i, j) else (j, i)

theorem prod_circularIncidentPairs {n : ℕ} {M : Type*} [CommMonoid M]
    (i : Fin n) (f : Fin n × Fin n → M) :
    (∏ p ∈ (circularPairs n).filter (fun p => p.1 = i ∨ p.2 = i), f p) =
      ∏ j ∈ univ.erase i, f (circularIncidentPair i j) := by
  symm
  apply prod_bij (fun j _ => circularIncidentPair i j)
  · intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp only [circularIncidentPair]
    split_ifs with h
    · simp [circularPairs, h]
    · have hlt : j < i := lt_of_le_of_ne (le_of_not_gt h) hji
      simp [circularPairs, hlt]
  · intro j hj k hk he
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hki : k ≠ i := (mem_erase.mp hk).1
    unfold circularIncidentPair at he
    split_ifs at he <;> simp_all
  · intro p hp
    have hlt : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases (mem_filter.mp hp).2 with h | h
    · refine ⟨p.2, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · rw [← h]; exact ne_of_gt hlt
      · simp only [circularIncidentPair, ← h, ite_eq_left hlt, Prod.mk.eta]
    · refine ⟨p.1, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · rw [← h]; exact ne_of_lt hlt
      · simp only [circularIncidentPair, ← h, ite_eq_right (not_lt_of_ge hlt.le), Prod.mk.eta]
  · intro j hj
    rfl

/-- The unchanged factors, including the original Gamma normalization. -/
noncomputable def cbetaDensitySliceConstant {n : ℕ} (beta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) : ℝ :=
  cbetaNormalization n beta * ∏ p ∈ (circularPairs n).filter
    (fun p => ¬ (p.1 = i ∨ p.2 = i)),
      ‖unitPoint (theta p.1) - unitPoint (theta p.2)‖ ^ beta

theorem cbetaDensity_update_eq_chordProduct {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) (t : ℝ) :
    cbetaDensity (2 * delta) (by positivity) (Function.update theta i (t : Angle)) =
      cbetaDensitySliceConstant (2 * delta) theta i *
        circleChordProduct (univ.erase i) delta theta t := by
  rw [cbetaDensity_eq_prod_circularPairs]
  rw [← prod_filter_mul_prod_filter_not (circularPairs n)
    (fun p => p.1 = i ∨ p.2 = i)]
  rw [prod_circularIncidentPairs]
  have hincident : (∏ j ∈ univ.erase i,
      ‖unitPoint (Function.update theta i (t : Angle) (circularIncidentPair i j).1) -
        unitPoint (Function.update theta i (t : Angle) (circularIncidentPair i j).2)‖ ^ (2 * delta)) =
      circleChordProduct (univ.erase i) delta theta t := by
    unfold circleChordProduct
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    unfold circularIncidentPair circleChordWeight
    split_ifs with h
    · simp only [Function.update_self, Function.update_of_ne hji]
    · simp only [Function.update_self, Function.update_of_ne hji, norm_sub_rev]
  rw [hincident]
  have hother : (∏ p ∈ (circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)),
      ‖unitPoint (Function.update theta i (t : Angle) p.1) -
        unitPoint (Function.update theta i (t : Angle) p.2)‖ ^ (2 * delta)) =
      ∏ p ∈ (circularPairs n).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)),
        ‖unitPoint (theta p.1) - unitPoint (theta p.2)‖ ^ (2 * delta) := by
    apply prod_congr rfl
    intro p hp
    have h := (mem_filter.mp hp).2
    rw [Function.update_of_ne (fun he => h (Or.inl he)),
      Function.update_of_ne (fun he => h (Or.inr he))]
  rw [hother]
  unfold cbetaDensitySliceConstant
  ring

noncomputable def cbetaDensityAngularDerivative {n : ℕ} (delta : ℝ)
    (theta : Fin n → Angle) (i : Fin n) (t : ℝ) : ℝ :=
  cbetaDensitySliceConstant (2 * delta) theta i *
    circleChordProductDerivative (univ.erase i) delta theta t

theorem intervalIntegrable_cbetaDensityAngularDerivative {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) (a b : ℝ) :
    IntervalIntegrable (cbetaDensityAngularDerivative delta theta i) volume a b :=
  (intervalIntegrable_circleChordProductDerivative (univ.erase i) hd theta a b).const_mul _

theorem hasDerivAt_cbetaDensity_slice {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n) (a t : ℝ)
    (ht : t ∈ Set.Ioo a (a + 1))
    (hex : t ∉ circleChordCollisionSet (univ.erase i) theta a) :
    HasDerivAt (fun x : ℝ => cbetaDensity (2 * delta) (by positivity)
      (Function.update theta i (x : Angle))) (cbetaDensityAngularDerivative delta theta i t) t := by
  have hfun : (fun x : ℝ => cbetaDensity (2 * delta) (by positivity)
      (Function.update theta i (x : Angle))) = fun x =>
      cbetaDensitySliceConstant (2 * delta) theta i *
        circleChordProduct (univ.erase i) delta theta x :=
    funext (cbetaDensity_update_eq_chordProduct hd theta i)
  rw [hfun]
  exact (hasDerivAt_circleChordProduct (univ.erase i) delta theta t
    (circleChordProduct_no_collision (univ.erase i) theta a t ht hex)).const_mul _

/-- Periodic integration by parts for the literal density, valid for every
positive parameter, including slices with coincident fixed coordinates. -/
theorem integral_cbetaDensity_slice_parts {n : ℕ} {delta : ℝ}
    (hd : 0 < delta) (theta : Fin n → Angle) (i : Fin n)
    (g g' : ℝ → ℂ) (a : ℝ) (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hperiod : g (a + 1) = g a) :
    (∫ t in a..a + 1, (cbetaDensityAngularDerivative delta theta i t : ℂ) * g t) =
      -(∫ t in a..a + 1, (cbetaDensity (2 * delta) (by positivity)
        (Function.update theta i (t : Angle)) : ℂ) * g' t) := by
  simp_rw [cbetaDensityAngularDerivative, cbetaDensity_update_eq_chordProduct hd,
    Complex.ofReal_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_circleChordProduct_parts (univ.erase i) hd theta g g' a hg hg' hderiv hperiod,
    mul_neg]

end CBetaE

end
