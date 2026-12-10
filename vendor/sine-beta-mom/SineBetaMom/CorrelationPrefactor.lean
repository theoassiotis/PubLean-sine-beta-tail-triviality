module

public import SineBetaMom.DysonBridge
public import SineBetaMom.FiniteTargets
public import SineBetaMom.RealGammaRatio
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology Asymptotics

namespace SineBetaMom

theorem tendsto_correlationCombinatorialFactor (m : ℕ) :
    Tendsto (fun N : ℕ => correlationCombinatorialFactor N m / (N : ℝ) ^ (m : ℝ))
      atTop (𝓝 1) := by
  have h := (tendsto_gamma_ratio_real 1 (1 - (m : ℝ))).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  change (Real.Gamma ((N : ℝ) + 1) / Real.Gamma ((N : ℝ) + (1 - (m : ℝ)))) /
    (N : ℝ) ^ (1 - (1 - (m : ℝ))) = _
  rw [show (N : ℝ) + (1 - (m : ℝ)) = ((N - m : ℕ) : ℝ) + 1 by
    rw [Nat.cast_sub hN]; ring]
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, sub_sub_cancel]
  rfl

private theorem circularZ_rank_ratio {β : ℝ} (hβ : 0 < β) {N m : ℕ} (hN : m ≤ N) :
    circularZ β (N - m) / circularZ β N =
      (Real.Gamma (1 + β / 2) ^ m / (2 * Real.pi) ^ m) *
        (Real.Gamma (β / 2 * (N : ℝ) + (1 - β / 2 * (m : ℝ))) /
          Real.Gamma (β / 2 * (N : ℝ) + 1)) := by
  rw [circularZ_eq_dysonCircularZ (N - m) hβ, circularZ_eq_dysonCircularZ N hβ]
  unfold dysonCircularZ
  rw [show 1 + β * ((N - m : ℕ) : ℝ) / 2 =
    β / 2 * (N : ℝ) + (1 - β / 2 * (m : ℝ)) by rw [Nat.cast_sub hN]; ring,
    show 1 + β * (N : ℝ) / 2 = β / 2 * (N : ℝ) + 1 by ring]
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hG : Real.Gamma (1 + β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGN : Real.Gamma (β / 2 * (N : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [show (2 * Real.pi) ^ N = (2 * Real.pi) ^ (N - m) * (2 * Real.pi) ^ m by
      rw [← pow_add, Nat.sub_add_cancel hN],
    show Real.Gamma (1 + β / 2) ^ N =
      Real.Gamma (1 + β / 2) ^ (N - m) * Real.Gamma (1 + β / 2) ^ m by
      rw [← pow_add, Nat.sub_add_cancel hN]]
  field_simp [hπ, hG, hGN]

theorem tendsto_circularZ_rank_ratio {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Tendsto (fun N : ℕ => (circularZ β (N - m) / circularZ β N) /
      (N : ℝ) ^ (-(β / 2 * (m : ℝ)))) atTop
      (𝓝 (Real.Gamma (1 + β / 2) ^ m / (2 * Real.pi) ^ m *
        (β / 2) ^ (-(β / 2 * (m : ℝ))))) := by
  have hγ : 0 < β / 2 := by positivity
  have hbase : Tendsto (fun N : ℕ => β / 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hγ
  have h := (tendsto_gamma_ratio_real (1 - β / 2 * (m : ℝ)) 1).comp hbase
  rw [show 1 - β / 2 * (m : ℝ) - 1 = -(β / 2 * (m : ℝ)) by ring] at h
  have hscaled := h.const_mul (Real.Gamma (1 + β / 2) ^ m / (2 * Real.pi) ^ m *
    (β / 2) ^ (-(β / 2 * (m : ℝ))))
  rw [mul_one] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hm
  rw [Function.comp_apply, circularZ_rank_ratio hβ hm,
    Real.mul_rpow hγ.le (Nat.cast_nonneg _)]
  have hc := Real.rpow_pos_of_pos hγ (-(β / 2 * (m : ℝ)))
  field_simp [hc.ne']

private theorem tendsto_shifted_normalised_moment {β r : ℝ} (m : ℕ)
    (h : Tendsto (fun N : ℕ => onePointMoment β r N / (N : ℝ) ^ (2 * r ^ (2 : ℕ) / β))
      atTop (𝓝 (onePointConstant β r))) :
    Tendsto (fun N : ℕ => onePointMoment β r (N - m) / (N : ℝ) ^ (2 * r ^ (2 : ℕ) / β))
      atTop (𝓝 (onePointConstant β r)) := by
  have hRatio : Tendsto (fun N : ℕ => ((N - m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat m).1
    simpa only [Nat.add_sub_cancel_right, Nat.cast_add] using
      tendsto_natCast_div_add_atTop (m : ℝ)
  have hPow := hRatio.rpow_const (p := 2 * r ^ (2 : ℕ) / β) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hPow
  have hProduct := (h.comp (tendsto_sub_atTop_nat m)).mul hPow
  rw [mul_one] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [eventually_gt_atTop m] with N hN
  rw [Function.comp_apply, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hNm : 0 < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hN)
  have hp := Real.rpow_pos_of_pos hNm (2 * r ^ (2 : ℕ) / β)
  field_simp [hp.ne']

private theorem correlationConstant_factorisation {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    (Real.Gamma (1 + β / 2) ^ m / (2 * Real.pi) ^ m *
      (β / 2) ^ (-(β / 2 * (m : ℝ)))) * onePointConstant β ((m : ℝ) * β / 2) =
      correlationConstantDysonProposal β m := by
  unfold correlationConstantDysonProposal correlationConstant onePointConstant
  rw [show 1 + 2 * ((m : ℝ) * β / 2) - β / 2 = 1 + β * ((m : ℝ) - 1 / 2) by ring,
    show 1 + (m : ℝ) * β / 2 - β / 2 = 1 + β / 2 * ((m : ℝ) - 1) by ring,
    show (m : ℝ) * (β / 2 - 1) = β / 2 * (m : ℝ) - (m : ℝ) by ring,
    show β * (m : ℝ) / 2 = β / 2 * (m : ℝ) by ring,
    Real.rpow_neg (by positivity : 0 ≤ β / 2),
    Real.div_rpow hβ.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_pow]
  have hβp : 0 < β ^ (β / 2 * (m : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hp : 0 < (2 : ℝ) ^ (β / 2 * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp [hβp.ne', hp.ne', Real.pi_ne_zero]

theorem correlationConstantDysonProposal_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    0 < correlationConstantDysonProposal β m := by
  rw [← correlationConstant_factorisation hβ m]
  unfold onePointConstant
  have hG : 0 < Real.Gamma (1 + β / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hγ : 0 < β / 2 := by positivity
  exact mul_pos (mul_pos (div_pos (pow_pos hG _) (pow_pos hπ _)) (Real.rpow_pos_of_pos hγ _))
    (Real.exp_pos _)

/-- The corrected prefactor asymptotic in Lemma 2.13 of arXiv:2602.08739v1.
The one-point limit is Lemma 2.6 instantiated at the correlation moment parameter. -/
theorem tendsto_correlationPrefactor_of_onePoint {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (hOnePoint : Tendsto (fun N : ℕ =>
      onePointMoment β ((m : ℝ) * β / 2) N /
        (N : ℝ) ^ (2 * ((m : ℝ) * β / 2) ^ (2 : ℕ) / β))
      atTop (𝓝 (onePointConstant β ((m : ℝ) * β / 2)))) :
    Tendsto (fun N : ℕ =>
      (correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
        onePointMoment β ((m : ℝ) * β / 2) (N - m)) /
        (N : ℝ) ^ (β * (m : ℝ) / 2 * ((m : ℝ) - 1) + (m : ℝ)))
      atTop (𝓝 (correlationConstantDysonProposal β m)) := by
  have h := ((tendsto_correlationCombinatorialFactor m).mul
      (tendsto_circularZ_rank_ratio hβ m)).mul (tendsto_shifted_normalised_moment m hOnePoint)
  rw [one_mul, correlationConstant_factorisation hβ m] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add hN', ← Real.rpow_add hN']
  congr 2
  field_simp [hβ.ne']
  ring

                                                                            
                                                               
theorem correlationPrefactor_isEquivalent_of_lemma2_6 {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (hOnePoint : lemma2_6) :
    (fun N : ℕ => correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
      onePointMoment β ((m : ℝ) * β / 2) (N - m))
      ~[atTop] (fun N : ℕ => correlationConstantDysonProposal β m *
        (N : ℝ) ^ (β * (m : ℝ) / 2 * ((m : ℝ) - 1) + (m : ℝ))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (tendsto_correlationPrefactor_of_onePoint hβ m
    (hOnePoint β ((m : ℝ) * β / 2) hβ (by positivity))).div_const
      (correlationConstantDysonProposal β m)
  rw [div_self (correlationConstantDysonProposal_pos hβ m).ne'] at h
  refine h.congr fun N => ?_
  rw [div_div, Pi.div_apply, mul_comm (correlationConstantDysonProposal β m)]

end SineBetaMom

end
