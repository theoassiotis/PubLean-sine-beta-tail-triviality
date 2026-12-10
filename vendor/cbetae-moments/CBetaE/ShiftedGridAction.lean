/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedJackConstruction

/-! # Exact action of the shifted elementary operators on interpolation data -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem Signature.exists_strip_of_lowerSet_eq {n r : ℕ} (top source : Signature n)
    (s : Finset (Fin n)) (hs : top.CanLowerSet s) (hc : s.card = r)
    (he : top.lowerSet s hs = source) :
    ∃ t : source.StripIndex r, t.val = s ∧ t.raised = top := by
  subst source
  exact ⟨⟨s, hc, top.lowerSet_canRaiseSet s hs⟩, rfl, top.raiseSet_lowerSet s hs⟩

theorem eval_circularVandermonde_spectral_ne_zero {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (top : Signature n) :
    MvPolynomial.eval (signatureSpectralNode delta top) (circularVandermonde n) ≠ 0 := by
  simp only [circularVandermonde, map_prod, map_sub, MvPolynomial.eval_X]
  apply prod_ne_zero_iff.mpr
  intro ij hij
  have hlt : ij.1 < ij.2 := (mem_filter.mp hij).2
  exact sub_ne_zero.mpr ((signatureSpectralNode_strictAnti hd top).injective.ne hlt.ne)

/-- On grid values of degree at most the source degree plus r, the shifted
operator has exactly the original source Pieri strip coefficients. -/
theorem eval_shiftedElementaryOperator_grid {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (source target : Signature n) (r : ℕ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ)
    (hp : ∀ mu : Signature n, rowSum mu.val ≤ rowSum source.val →
      MvPolynomial.eval (signatureSpectralNode delta mu) p.val =
        if mu = source then shiftedHookNormalization delta source else 0)
    (hdeg : rowSum target.val ≤ rowSum source.val + r) :
    MvPolynomial.eval (signatureSpectralNode delta target)
        (shiftedElementaryOperator delta r p).val =
      ∑ s : source.StripIndex r,
        if s.raised = target then
          stripHookProduct delta source s.val * shiftedHookNormalization delta target else 0 := by
  let x := signatureSpectralNode delta target
  let v := MvPolynomial.eval x (circularVandermonde n)
  have hv : v ≠ 0 := eval_circularVandermonde_spectral_ne_zero hd target
  have he := congrArg (MvPolynomial.eval x) (shiftedElementaryOperator_determinant delta r p)
  simp only [map_mul, map_sum] at he
  have hterm (s : Finset (Fin n)) (hc : s ∈ (univ : Finset (Fin n)).powersetCard r)
      (hn : ¬ ∃ t : source.StripIndex r, t.val = s ∧ t.raised = target) :
      MvPolynomial.eval x (shiftedCoefficientPolynomial delta s) *
        MvPolynomial.eval x (subsetShift s p.val) = 0 := by
    by_cases hs : target.CanLowerSet s
    · rw [eval_subsetShift_spectral delta target s hs]
      have hcard : s.card = r := (mem_powersetCard.mp hc).2
      have hsum := target.rowSum_lowerSet_add_card s hs
      have hle : rowSum (target.lowerSet s hs).val ≤ rowSum source.val := by omega
      have hne : target.lowerSet s hs ≠ source := by
        intro h
        exact hn (target.exists_strip_of_lowerSet_eq source s hs hcard h)
      rw [hp _ hle, ite_eq_right hne, mul_zero]
    · rw [shiftedCoefficientPolynomial_eq_zero_of_not_canLowerSet delta target s hs, zero_mul]
  by_cases hex : ∃ s : source.StripIndex r, s.raised = target
  · obtain ⟨s, hs⟩ := hex
    have hsingle : (∑ t ∈ (univ : Finset (Fin n)).powersetCard r,
        MvPolynomial.eval x (shiftedCoefficientPolynomial delta t) *
          MvPolynomial.eval x (subsetShift t p.val)) =
        MvPolynomial.eval x (shiftedCoefficientPolynomial delta s.val) *
          MvPolynomial.eval x (subsetShift s.val p.val) := by
      apply sum_eq_single s.val
      · intro t ht hts
        apply hterm t ht
        rintro ⟨u, hu, hut⟩
        have hus : u = s := Signature.StripIndex.raised_injective source (hut.trans hs.symm)
        exact hts (hu.symm.trans (congrArg Subtype.val hus))
      · intro hn
        exact False.elim (hn (mem_powersetCard.mpr ⟨subset_univ _, s.property.1⟩))
    have hshift : MvPolynomial.eval x (subsetShift s.val p.val) =
        shiftedHookNormalization delta source := by
      dsimp only [x]
      have hl : s.raised.lowerSet s.val (source.canLowerSet_raiseSet s.val s.property.2) = source :=
        source.lowerSet_raiseSet s.val s.property.2
      rw [← hs, eval_subsetShift_spectral delta s.raised s.val (source.canLowerSet_raiseSet _ _),
        hl, hp source le_rfl, ite_eq_left rfl]
    have hg := shiftedCoefficientPolynomial_pieri_gauge hd source s.val s.property.2
    change MvPolynomial.eval (signatureSpectralNode delta s.raised)
        (shiftedCoefficientPolynomial delta s.val) * shiftedHookNormalization delta source =
      MvPolynomial.eval (signatureSpectralNode delta s.raised) (circularVandermonde n) *
        stripHookProduct delta source s.val * shiftedHookNormalization delta s.raised at hg
    rw [hs] at hg
    rw [hsingle, hshift] at he
    have hout : MvPolynomial.eval x (shiftedElementaryOperator delta r p).val =
        stripHookProduct delta source s.val * shiftedHookNormalization delta target := by
      apply mul_left_cancel₀ hv
      calc
        _ = MvPolynomial.eval x (shiftedCoefficientPolynomial delta s.val) *
              shiftedHookNormalization delta source := he
        _ = _ := by simpa only [x, v, mul_assoc] using hg
    rw [hout, sum_eq_single s]
    · rw [ite_eq_left hs]
    · intro t _ hts
      apply ite_eq_right
      intro ht
      exact hts (Signature.StripIndex.raised_injective source (ht.trans hs.symm))
    · intro hn
      exact False.elim (hn (mem_univ _))
  · have hz : (∑ t ∈ (univ : Finset (Fin n)).powersetCard r,
        MvPolynomial.eval x (shiftedCoefficientPolynomial delta t) *
          MvPolynomial.eval x (subsetShift t p.val)) = 0 := by
      apply sum_eq_zero
      intro t ht
      exact hterm t ht (fun ⟨s, _, hs⟩ => hex ⟨s, hs⟩)
    rw [hz] at he
    have hout : MvPolynomial.eval x (shiftedElementaryOperator delta r p).val = 0 :=
      (mul_eq_zero.mp he).resolve_left hv
    rw [hout]
    symm
    apply sum_eq_zero
    intro s _
    exact ite_eq_right (fun hs => hex ⟨s, hs⟩)

end CBetaE

end
