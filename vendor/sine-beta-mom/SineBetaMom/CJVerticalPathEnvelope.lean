module

public import SineBetaMom.CJVerticalPathBetaPrime

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

theorem cjVerticalY_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (k : ℕ) :
    0 < cjVerticalY k x := Finset.prod_pos fun j _ => abs_pos.mpr (hx j).ne'

theorem ae_cjVerticalY_pos {n : ℕ} {s t : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j) :
    ∀ᵐ x ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j)), ∀ k, 0 < cjVerticalY k x := by
  letI : ∀ j, IsProbabilityMeasure (cjBetaPrimeLaw (s j) (t j)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  have hx : ∀ᵐ x ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j)), ∀ j, 0 < x j :=
    eventually_all.2 fun j => Measure.tendsto_eval_ae_ae.eventually (ae_cjBetaPrime_pos (s j) (t j))
  exact hx.mono fun x hx k => cjVerticalY_pos hx k

/-- Finite-rank vertical-path envelope estimate. The only analytic input is
the displayed deterministic bound on the two exact Gamma moment products.
The endpoint `k=n` is included. The source matrix size is `N=n+1`. -/
theorem cjVertical_envelope_probability {n : ℕ} {s t : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j) {lam c d ε C R : ℝ}
    (hlam : 0 < lam) (hsmall : d * lam ≤ ε) (hR : 0 < R)
    (hr₁ : ∀ j, -s j < lam) (hr₂ : ∀ j, lam < t j)
    (hr₃ : ∀ j, -s j < -lam) (hr₄ : ∀ j, -lam < t j)
    (b : ℕ → ℝ) (hb : ∀ k ≤ n, 0 < b k) (hb₁ : ∀ k ≤ n, b k ≤ 1)
    (hPlus : ∀ k ≤ n, cjVerticalMomentProduct s t lam k ≤
      Real.exp C * b k ^ (c * lam - d * lam ^ (2 : ℕ)))
    (hMinus : ∀ k ≤ n, cjVerticalMomentProduct s t (-lam) k ≤
      Real.exp C * b k ^ ((-c) * lam - d * lam ^ (2 : ℕ))) :
    Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))
      {x | ∃ k ≤ n, R * b k ^ (c - ε) ≤ cjVerticalY k x ∨
        R * b k ^ (-c - ε) ≤ (cjVerticalY k x)⁻¹} ≤
      (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ +
        (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ := by
  let μ := Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))
  letI : ∀ j, IsProbabilityMeasure (cjBetaPrimeLaw (s j) (t j)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  have hT : 0 < R ^ lam / Real.exp C := div_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)
  have hp := cjVertical_martingale_maximal (martingale_cjVerticalPower hs ht hr₁ hr₂)
    (cjVerticalPowerMartingale_nonneg hs ht hr₁ hr₂)
    (integral_cjVerticalPowerMartingale hs ht hr₁ hr₂) n hT
  have hm := cjVertical_martingale_maximal (martingale_cjVerticalPower hs ht hr₃ hr₄)
    (cjVerticalPowerMartingale_nonneg hs ht hr₃ hr₄)
    (integral_cjVerticalPowerMartingale hs ht hr₃ hr₄) n hT
  apply le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add hp hm))
  filter_upwards [ae_cjVerticalY_pos hs ht] with x hx
  rintro ⟨k, hk, hkp | hkm⟩
  · left
    refine ⟨k, hk, ?_⟩
    rw [cjVerticalPowerMartingale_eq]
    exact cjVertical_power_barrier (hx k) (hb k hk) (hb₁ k hk)
      (cjVerticalMomentProduct_pos hs ht hr₁ hr₂ k) hR hlam hsmall (hPlus k hk) hkp
  · right
    refine ⟨k, hk, ?_⟩
    rw [cjVerticalPowerMartingale_eq]
    have h := cjVertical_power_barrier (inv_pos.mpr (hx k)) (hb k hk) (hb₁ k hk)
      (cjVerticalMomentProduct_pos hs ht hr₃ hr₄ k) hR hlam hsmall (hMinus k hk) hkm
    simpa only [Real.inv_rpow (hx k).le, Real.rpow_neg (hx k).le] using h

end SineBetaMom

end
