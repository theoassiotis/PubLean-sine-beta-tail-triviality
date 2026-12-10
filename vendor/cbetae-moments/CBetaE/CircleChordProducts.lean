/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircleChordTranslations

/-! # Finite products of chord weights through their collision points -/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace CBetaE

set_option backward.isDefEq.respectTransparency false

noncomputable def circleChordProduct {ι : Type*} (s : Finset ι)
    (delta : ℝ) (z : ι → Angle) (t : ℝ) : ℝ :=
  ∏ j ∈ s, circleChordWeight delta (unitPoint (z j)) t

noncomputable def circleChordProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (delta : ℝ) (z : ι → Angle) (t : ℝ) : ℝ :=
  ∑ j ∈ s, (∏ k ∈ s.erase j, circleChordWeight delta (unitPoint (z k)) t) *
    circleChordDerivative delta (unitPoint (z j)) t

theorem continuous_circleChordProduct {ι : Type*} (s : Finset ι)
    {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) :
    Continuous (circleChordProduct s delta z) := by
  exact continuous_finsetProd s (fun j _ => continuous_circleChordWeight hd (unitPoint (z j)))

theorem hasDerivAt_circleChordProduct {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (delta : ℝ) (z : ι → Angle) (t : ℝ)
    (hne : ∀ j ∈ s, unitPoint (t : Angle) ≠ unitPoint (z j)) :
    HasDerivAt (circleChordProduct s delta z) (circleChordProductDerivative s delta z t) t := by
  unfold circleChordProduct circleChordProductDerivative
  convert HasDerivAt.fun_finsetProd (fun j hj =>
      hasDerivAt_circleChordWeight_derivative delta (unitPoint (z j)) t (hne j hj)) using 1

theorem intervalIntegrable_circleChordProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (a b : ℝ) :
    IntervalIntegrable (circleChordProductDerivative s delta z) volume a b := by
  have hi := IntervalIntegrable.sum s (fun j _ =>
    (intervalIntegrable_circleChordDerivative_center hd (z j) a b).continuousOn_mul
      (continuous_circleChordProduct (s.erase j) hd z).continuousOn)
  convert hi using 1
  funext t
  simp only [Finset.sum_apply, circleChordProduct, circleChordProductDerivative]

theorem circleChordProduct_periodic {ι : Type*} (s : Finset ι)
    (delta : ℝ) (z : ι → Angle) : Function.Periodic (circleChordProduct s delta z) 1 := by
  intro t
  unfold circleChordProduct
  apply Finset.prod_congr rfl
  intro j hj
  exact circleChordWeight_periodic delta (unitPoint (z j)) t

/-- Choose one real representative of each possible collision in a period. -/
noncomputable def circleChordCollisionSet {ι : Type*} (s : Finset ι)
    (z : ι → Angle) (a : ℝ) : Finset ℝ :=
  s.image (fun j => (AddCircle.equivIco (1 : ℝ) a (z j) : ℝ))

theorem circleChordProduct_no_collision {ι : Type*} (s : Finset ι)
    (z : ι → Angle) (a t : ℝ) (ht : t ∈ Ioo a (a + 1))
    (hex : t ∉ circleChordCollisionSet s z a) :
    ∀ j ∈ s, unitPoint (t : Angle) ≠ unitPoint (z j) := by
  intro j hj he
  have heq : (t : Angle) = z j := unitPoint_injective he
  have hr : (AddCircle.equivIco (1 : ℝ) a (z j) : ℝ) = t := by
    rw [← heq]
    exact AddCircle.equivIco_coe_of_mem ⟨ht.1.le, ht.2⟩
  apply hex
  exact Finset.mem_image.mpr ⟨j, hj, hr⟩

theorem integral_circleChordProductDerivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {delta : ℝ} (hd : 0 < delta) (z : ι → Angle) (a : ℝ) :
    (∫ t in a..a + 1, circleChordProductDerivative s delta z t) = 0 := by
  have h := intervalIntegral_eq_sub_off_finset (circleChordCollisionSet s z a)
    (circleChordProduct s delta z) (circleChordProductDerivative s delta z) a (a + 1)
    (by linarith) (continuous_circleChordProduct s hd z).continuousOn
    (fun t ht he => hasDerivAt_circleChordProduct s delta z t
      (circleChordProduct_no_collision s z a t ht he))
    (intervalIntegrable_circleChordProductDerivative s hd z a (a + 1))
  rw [circleChordProduct_periodic s delta z a, sub_self] at h
  exact h

end CBetaE

end
