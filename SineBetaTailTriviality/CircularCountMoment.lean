module

public import SineBetaTailTriviality.CircularCountCoefficient
public import SineBetaTailTriviality.CircularCountFactorial
public import SineBetaTailTriviality.MorrisCountExponentialMoment
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR SineBetaMom

private theorem circularCountConstant_mul_short_length_le {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) (hShort : (β/2)*L ≤ 1) (m : ℕ) :
    correlationConstantDysonProposal β m * L^(circularCountRepulsionExponent β m+(m:ℝ))
      ≤ (Real.Gamma (1+β/2) / Real.pi * L)^m := by
  let e := circularCountRepulsionExponent β m
  let C := Real.Gamma (1+β/2) / Real.pi
  have he : 0 ≤ e := mul_nonneg hβ.le (Nat.cast_nonneg _)
  have hC : 0 ≤ C := (div_pos (Real.Gamma_pos_of_pos (by positivity)) Real.pi_pos).le
  have hRepulsion : ((β/2)*L)^e ≤ 1 :=
    Real.rpow_le_one (by positivity) hShort he
  calc
    _ ≤ (C^m * (β/2)^e) * L^(e+(m:ℝ)) :=
      mul_le_mul_of_nonneg_right (correlationConstantDysonProposal_beta_le hβ m)
        (Real.rpow_nonneg hL.le _)
    _ = (C*L)^m * ((β/2)*L)^e := by
      rw [Real.rpow_add hL, Real.rpow_natCast, Real.mul_rpow (by positivity) hL.le,
        mul_pow]
      ring
    _ ≤ (C*L)^m * 1 := mul_le_mul_of_nonneg_left hRepulsion (pow_nonneg (mul_nonneg hC hL.le) _)
    _ = _ := mul_one _

/-- At unit intensity the native Sineβ law has the local exponential count
moment used in the correlation proof. The argument uses the checked Morris
moment and fixed-order circular convergence. -/
theorem sineBeta_localCountExponentialMoment (β : ℝ) (hβ : 0 < β) :
    LocalCountExponentialMoment (sineBetaLaw β hβ) := by
  apply localCountExponentialMoment_of_short_Ioc_descFactorial
    (δ := 1/(β*Real.pi)) (by positivity)
  intro a b hab hLength
  let L := (2*Real.pi)*(b-a)
  have hL : 0 < L := mul_pos (by positivity) (sub_pos.mpr hab)
  have hShort : (β/2)*L ≤ 1 := by
    calc
      (β/2)*L = (b-a)*(β*Real.pi) := by dsimp [L]; ring
      _ ≤ 1 := (le_div_iff₀ (mul_pos hβ Real.pi_pos)).mp hLength
  refine ⟨Real.Gamma (1+β/2) / Real.pi * L,
    mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le Real.pi_pos.le) hL.le, ?_⟩
  intro m
  by_cases hm : 0 < m
  · exact (sineBeta_lintegral_descFactorial_le_circularCountConstant β hβ hm hab).trans
      (ENNReal.ofReal_le_ofReal (circularCountConstant_mul_short_length_le hβ hL hShort m))
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    simp [hm0]

end SineBetaTailTriviality

end
