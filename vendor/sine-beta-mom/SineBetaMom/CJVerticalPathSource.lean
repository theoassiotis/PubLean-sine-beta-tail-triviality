module

public import SineBetaMom.CJVerticalPathEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The disk shapes for source matrix size `N=n+1`; the last is `β/2`. -/
noncomputable def cjVerticalSourceShape (β : ℝ) (n : ℕ) (j : Fin n) : ℝ := β * ((n - j.val : ℕ) : ℝ) / 2

noncomputable def cjVerticalSourceSecondShape (β δ : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  cjVerticalSourceShape β n j + 2 * δ + 1

noncomputable def cjVerticalSourceBase (n k : ℕ) : ℝ := 1 - (k : ℝ) / (n + 1 : ℕ)

theorem cjVerticalSourceShape_ge {β : ℝ} (hβ : 0 < β) (n : ℕ) (j : Fin n) :
    β / 2 ≤ cjVerticalSourceShape β n j := by
  have hnj : (1 : ℝ) ≤ (n - j.val : ℕ) := by exact_mod_cast (show 1 ≤ n - j.val by omega)
  unfold cjVerticalSourceShape
  nlinarith

theorem cjVerticalSourceBase_pos {n k : ℕ} (hk : k ≤ n) : 0 < cjVerticalSourceBase n k := by
  unfold cjVerticalSourceBase
  apply sub_pos.mpr
  apply (div_lt_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).2
  exact_mod_cast Nat.lt_succ_of_le hk

theorem cjVerticalSourceBase_le_one (n k : ℕ) : cjVerticalSourceBase n k ≤ 1 := by
  unfold cjVerticalSourceBase
  have h : (0 : ℝ) ≤ (k : ℝ) / (n + 1 : ℕ) := by positivity
  linarith

/-- The precise scalar log-Gamma expression to be estimated in Proposition 34. -/
noncomputable def cjVerticalGammaSum {n : ℕ} (s t : Fin n → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ cjVerticalPrefixIndices n k,
    (Real.log (Real.Gamma (s j + r)) + Real.log (Real.Gamma (t j - r)) -
      Real.log (Real.Gamma (s j)) - Real.log (Real.Gamma (t j)))

theorem log_cjVerticalMomentProduct {n : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) (k : ℕ) :
    Real.log (cjVerticalMomentProduct s t r k) = cjVerticalGammaSum s t r k := by
  unfold cjVerticalMomentProduct cjVerticalGammaSum
  rw [Real.log_prod (fun j _ => (cjVerticalMoment_pos (hs j) (ht j) (hr₁ j) (hr₂ j)).ne')]
  apply Finset.sum_congr rfl
  intro j _
  have hsG := (Real.Gamma_pos_of_pos (hs j)).ne'
  have htG := (Real.Gamma_pos_of_pos (ht j)).ne'
  have hsr := (Real.Gamma_pos_of_pos (by linarith [hr₁ j] : 0 < s j + r)).ne'
  have htr := (Real.Gamma_pos_of_pos (by linarith [hr₂ j] : 0 < t j - r)).ne'
  unfold cjVerticalMoment
  rw [Real.log_div (mul_ne_zero hsr htr) (mul_ne_zero hsG htG),
    Real.log_mul hsr htr, Real.log_mul hsG htG]
  ring

theorem cjVerticalMomentProduct_bound_of_gammaSum {n : ℕ} {s t : Fin n → ℝ} {r C E b : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) (k : ℕ) (hb : 0 < b)
    (hLog : cjVerticalGammaSum s t r k ≤ C + E * Real.log b) :
    cjVerticalMomentProduct s t r k ≤ Real.exp C * b ^ E := by
  rw [← log_cjVerticalMomentProduct hs ht hr₁ hr₂] at hLog
  have h := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log (cjVerticalMomentProduct_pos hs ht hr₁ hr₂ k), Real.exp_add] at h
  rw [Real.rpow_def_of_pos hb]
  simpa only [mul_comm E (Real.log b)] using h

end SineBetaMom

end
