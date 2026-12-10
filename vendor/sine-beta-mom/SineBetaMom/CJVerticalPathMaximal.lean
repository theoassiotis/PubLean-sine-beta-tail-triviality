module

public import SineBetaMom.CJHyperbolicMomentsBetaPrime
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SineBetaMom

/-- The finite positive-martingale maximal inequality, in the event form
used for the two powers of the vertical path. -/
theorem cjVertical_martingale_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hMpos : ∀ k ω, 0 ≤ M k ω)
    (hMean : ∀ k, (∫ ω, M k ω ∂μ) = 1) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    μ {ω | ∃ k ≤ n, R ≤ M k ω} ≤ (ENNReal.ofReal R)⁻¹ := by
  have hsub : Submartingale M ℱ μ := hM.submartingale
  have h := maximal_ineq hsub (show 0 ≤ M from hMpos) (ε := ⟨R, hR.le⟩) n
  have hSet : {ω | R ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω)} =
      {ω | ∃ k ≤ n, R ≤ M k ω} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  have hInt : (∫ ω in {ω | ∃ k ≤ n, R ≤ M k ω}, M n ω ∂μ) ≤ 1 := by
    rw [← hMean n]
    exact setIntegral_le_integral (hM.integrable n) (Eventually.of_forall (hMpos n))
  change ENNReal.ofNNReal (NNReal.mk R hR.le) * μ {ω | R ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω)} ≤ ENNReal.ofReal (∫ ω in {ω | R ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω)}, M n ω ∂μ) at h
  rw [hSet] at h
  have hcoe : ENNReal.ofNNReal (NNReal.mk R hR.le) = ENNReal.ofReal R :=
    ENNReal.coe_nnreal_eq _
  rw [hcoe] at h
  have hb : ENNReal.ofReal R * μ {ω | ∃ k ≤ n, R ≤ M k ω} ≤ 1 := by
    exact h.trans ((ENNReal.ofReal_le_ofReal hInt).trans_eq ENNReal.ofReal_one)
  rw [← one_div]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hR).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa only [mul_comm] using hb

/-- A deterministic power-barrier estimate. The small power condition
`d*lam≤ε` absorbs the quadratic log-moment term uniformly up to the last cell. -/
theorem cjVertical_power_barrier {y b A R lam c d ε C : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hb₁ : b ≤ 1) (hA : 0 < A) (hR : 0 < R)
    (hlam : 0 < lam) (hsmall : d * lam ≤ ε)
    (hMoment : A ≤ Real.exp C * b ^ (c * lam - d * lam ^ (2 : ℕ)))
    (hBarrier : R * b ^ (c - ε) ≤ y) :
    R ^ lam / Real.exp C ≤ y ^ lam / A := by
  apply (le_div_iff₀ hA).2
  have he : (c - ε) * lam ≤ c * lam - d * lam ^ (2 : ℕ) := by nlinarith
  have hp : b ^ (c * lam - d * lam ^ (2 : ℕ)) ≤ b ^ ((c - ε) * lam) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb₁ he
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ R * b ^ (c - ε)) hBarrier hlam.le
  rw [Real.mul_rpow hR.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le] at hPow
  have hStep : A * (R ^ lam / Real.exp C) ≤ b ^ ((c - ε) * lam) * R ^ lam := by
    calc
      _ ≤ (Real.exp C * b ^ (c * lam - d * lam ^ (2 : ℕ))) * (R ^ lam / Real.exp C) :=
        mul_le_mul_of_nonneg_right hMoment (by positivity)
      _ = b ^ (c * lam - d * lam ^ (2 : ℕ)) * R ^ lam := by
        field_simp [(Real.exp_pos C).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _)
  have hStep' : R ^ lam / Real.exp C * A ≤ R ^ lam * b ^ ((c - ε) * lam) := by
    simpa only [mul_comm] using hStep
  exact hStep'.trans hPow

end SineBetaMom

end
