/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularPolynomialDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Fundamental theorem and integration by parts across finitely many exceptional points -/

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace CBetaE

/-- Continuity and an integrable derivative away from finitely many points
suffice for the fundamental theorem. Each exceptional point is an interval
endpoint in the induction; no derivative at that point is assumed. -/
theorem intervalIntegral_eq_sub_off_finset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ℝ) (f f' : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ s → HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) :
    (∫ x in a..b, f' x) = f b - f a := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun x hx => hd x hx (by simp)) hi
  | @insert c s hcs ih =>
    by_cases hcab : c ∈ Ioo a b
    · have hac : a ≤ c := hcab.1.le
      have hcb : c ≤ b := hcab.2.le
      have hleft : IntervalIntegrable f' volume a c := hi.mono_set (by
        rw [uIcc_of_le hac, uIcc_of_le hab]
        exact Icc_subset_Icc le_rfl hcb)
      have hright : IntervalIntegrable f' volume c b := hi.mono_set (by
        rw [uIcc_of_le hcb, uIcc_of_le hab]
        exact Icc_subset_Icc hac le_rfl)
      have hL := ih a c hac (hc.mono (Icc_subset_Icc le_rfl hcb))
        (fun x hx hxs => hd x ⟨hx.1, hx.2.trans_le hcb⟩ (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt hx.2, hxs⟩)) hleft
      have hR := ih c b hcb (hc.mono (Icc_subset_Icc hac le_rfl))
        (fun x hx hxs => hd x ⟨hac.trans_lt hx.1, hx.2⟩ (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_gt hx.1, hxs⟩)) hright
      rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hL, hR]
      abel
    · apply ih a b hab hc _ hi
      intro x hx hxs
      apply hd x hx
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hcab (he ▸ hx), hxs⟩

/-- Periodic endpoint cancellation gives integration by parts even when the
two functions have finitely many interior derivative exceptions. The two
product integrability hypotheses will be discharged for the actual density. -/
theorem intervalIntegral_parts_off_finset (s : Finset ℝ) (f f' g g' : ℝ → ℂ)
    (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, x ∉ s → HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo a b, x ∉ s → HasDerivAt g (g' x) x)
    (hi₁ : IntervalIntegrable (fun x => f' x * g x) volume a b)
    (hi₂ : IntervalIntegrable (fun x => f x * g' x) volume a b)
    (hboundary : f b * g b = f a * g a) :
    (∫ x in a..b, f' x * g x) = -(∫ x in a..b, f x * g' x) := by
  have he := intervalIntegral_eq_sub_off_finset s (fun x => f x * g x)
    (fun x => f' x * g x + f x * g' x) a b hab (hf.mul hg)
    (fun x hx hs => (hfd x hx hs).mul (hgd x hx hs)) (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂, hboundary, sub_self] at he
  linear_combination he

end CBetaE

end
