/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # The Gamma-product monotonicity in Remark 3.4 -/

@[expose] public section

open Set

namespace CBetaE

theorem monotoneOn_deriv_logGamma :
    MonotoneOn (deriv (fun x : ℝ => Real.log (Real.Gamma x))) (Ioi 0) := by
  apply Real.convexOn_log_Gamma.monotoneOn_deriv
  intro x hx
  exact (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem antitoneOn_logGamma_product (q : ℕ) :
    AntitoneOn (fun t : ℝ => (q : ℝ) ^ 2 * Real.log (Real.Gamma t) +
      ∑ i : Fin q, (Real.log (Real.Gamma (t * ((i.val : ℝ) + 1))) -
        Real.log (Real.Gamma (t * ((q : ℝ) + i.val + 1))))) (Ioi 0) := by
  let D := deriv (fun x : ℝ => Real.log (Real.Gamma x))
  let L := fun t : ℝ => (q : ℝ) ^ 2 * Real.log (Real.Gamma t) +
    ∑ i : Fin q, (Real.log (Real.Gamma (t * ((i.val : ℝ) + 1))) -
      Real.log (Real.Gamma (t * ((q : ℝ) + i.val + 1))))
  let L' := fun t : ℝ => (q : ℝ) ^ 2 * D t +
    ∑ i : Fin q, (D (t * ((i.val : ℝ) + 1)) * ((i.val : ℝ) + 1) -
      D (t * ((q : ℝ) + i.val + 1)) * ((q : ℝ) + i.val + 1))
  have hlog {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => Real.log (Real.Gamma x)) (D x) x :=
    ((Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.log (Real.Gamma_pos_of_pos hx).ne').hasDerivAt
  have hder {t : ℝ} (ht : 0 < t) : HasDerivAt L (L' t) t := by
    have hi (i : Fin q) := ((hlog (by positivity : 0 < t * ((i.val : ℝ) + 1))).comp t
      ((hasDerivAt_id t).mul_const ((i.val : ℝ) + 1))).fun_sub
      ((hlog (by positivity : 0 < t * ((q : ℝ) + i.val + 1))).comp t
        ((hasDerivAt_id t).mul_const ((q : ℝ) + i.val + 1)))
    simpa only [L, L', Function.comp_def, Pi.add_apply, Pi.sub_apply, id_eq, one_mul] using
      ((hlog ht).const_mul ((q : ℝ) ^ 2)).fun_add (HasDerivAt.fun_sum (fun i _ => hi i))
  have hnonpos {t : ℝ} (ht : 0 < t) : L' t ≤ 0 := by
    have hterm (i : Fin q) :
        D (t * ((i.val : ℝ) + 1)) * ((i.val : ℝ) + 1) -
          D (t * ((q : ℝ) + i.val + 1)) * ((q : ℝ) + i.val + 1) ≤ -(q : ℝ) * D t := by
      have h1 : t ≤ t * ((i.val : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
      have h2 : t * ((i.val : ℝ) + 1) ≤ t * ((q : ℝ) + i.val + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hm1 := monotoneOn_deriv_logGamma ht
        (show 0 < t * ((i.val : ℝ) + 1) by positivity) h1
      have hm2 := monotoneOn_deriv_logGamma
        (show 0 < t * ((i.val : ℝ) + 1) by positivity)
        (show 0 < t * ((q : ℝ) + i.val + 1) by positivity) h2
      have hm2' := mul_le_mul_of_nonneg_right hm2
        (by positivity : (0 : ℝ) ≤ (q : ℝ) + i.val + 1)
      have hm1' := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (α := ℝ) q)
      change D t ≤ D (t * ((i.val : ℝ) + 1)) at hm1
      change D (t * ((i.val : ℝ) + 1)) ≤ D (t * ((q : ℝ) + i.val + 1)) at hm2
      change D (t * ((i.val : ℝ) + 1)) * ((q : ℝ) + i.val + 1) ≤
        D (t * ((q : ℝ) + i.val + 1)) * ((q : ℝ) + i.val + 1) at hm2'
      change (q : ℝ) * D t ≤ (q : ℝ) * D (t * ((i.val : ℝ) + 1)) at hm1'
      nlinarith
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) => hterm i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    dsimp [L']
    nlinarith
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht => (hder ht).continuousAt.continuousWithinAt)
  · intro t ht
    exact (hder ((interior_subset (s := Ioi (0 : ℝ))) ht)).hasDerivWithinAt
  · intro t ht
    exact hnonpos ((interior_subset (s := Ioi (0 : ℝ))) ht)

/-- Remark 3.4, with j=1,...,q represented by i.val+1 for i : Fin q. -/
theorem antitoneOn_Gamma_product (q : ℕ) :
    AntitoneOn (fun t : ℝ => Real.Gamma t ^ (q ^ 2) *
      ∏ i : Fin q, Real.Gamma (t * ((i.val : ℝ) + 1)) /
        Real.Gamma (t * ((q : ℝ) + i.val + 1))) (Ioi 0) := by
  have hpos {t : ℝ} (ht : 0 < t) : 0 < Real.Gamma t ^ (q ^ 2) *
      ∏ i : Fin q, Real.Gamma (t * ((i.val : ℝ) + 1)) /
        Real.Gamma (t * ((q : ℝ) + i.val + 1)) :=
    mul_pos (pow_pos (Real.Gamma_pos_of_pos ht) _) (Finset.prod_pos fun i _ =>
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
  have hlog {t : ℝ} (ht : 0 < t) :
      Real.log (Real.Gamma t ^ (q ^ 2) *
        ∏ i : Fin q, Real.Gamma (t * ((i.val : ℝ) + 1)) /
          Real.Gamma (t * ((q : ℝ) + i.val + 1))) =
      (q : ℝ) ^ 2 * Real.log (Real.Gamma t) +
        ∑ i : Fin q, (Real.log (Real.Gamma (t * ((i.val : ℝ) + 1))) -
          Real.log (Real.Gamma (t * ((q : ℝ) + i.val + 1)))) := by
    have hG (c : ℝ) (hc : 0 < c) : Real.Gamma (t * c) ≠ 0 :=
      (Real.Gamma_pos_of_pos (mul_pos ht hc)).ne'
    rw [Real.log_mul (pow_pos (Real.Gamma_pos_of_pos ht) _).ne'
      (Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (hG _ (by positivity)) (hG _ (by positivity)))),
      Real.log_pow, Real.log_prod (fun i _ => div_ne_zero (hG _ (by positivity)) (hG _ (by positivity))),
      Nat.cast_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Real.log_div (hG _ (by positivity)) (hG _ (by positivity))
  intro x hx y hy hxy
  apply (Real.log_le_log_iff (hpos hy) (hpos hx)).mp
  rw [hlog hx, hlog hy]
  exact antitoneOn_logGamma_product q hx hy hxy

end CBetaE

end
