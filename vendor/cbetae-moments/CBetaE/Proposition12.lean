/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GeneralBetaPatternLimit

/-! # Proposition 1.2: the general-beta moment asymptotic

Matsumoto's identity is the sole explicit external hypothesis.
The lattice limit, including collision-boundary control, is proved internally.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

                                                                              
theorem proposition_1_2 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ)
    (hbeta : beta ∈ admissible k q)
    (hM : ∀ (N : ℕ), 0 < N → ∀ t : Fin k → CBetaE.Angle,
      (CBetaE.mixedMoment (N := N) q beta hbeta.choose t : ℂ) =
        CBetaE.jackMomentIntegrand N k q beta hbeta.choose t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        CBetaE.cbetaMoment N k q beta hbeta.choose)
      atTop (𝓝 (leadingCoefficient k q beta hbeta.choose).toReal) := by
  have h := tendsto_pattern_mass hq beta hbeta.choose hbeta.choose_spec
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNp : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by positivity
  rw [proposition_2_8 N k q hNp hk hq hbeta.choose (hM N hNp)]
  have hmk : k ≤ k * q := by nlinarith
  have hm : 1 ≤ k * q := by omega
  have hd : k - 1 ≤ (k * q) ^ 2 := by nlinarith [Nat.sub_le k 1]
  have hdim : (Fintype.card (FreeIndex k q) : ℝ) =
      ((k * q : ℕ) : ℝ) ^ 2 - (k - 1 : ℕ) := by
    rw [card_freeIndex hq, Nat.cast_sub hd, Nat.cast_pow]
  have hexp : -(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ)) =
      -(((k * q : ℕ) : ℝ) ^ 2 * (2 / beta - 1)) -
        (Fintype.card (FreeIndex k q) : ℝ) := by rw [hdim]; ring
  rw [hexp, sub_eq_add_neg, Real.rpow_add hNr,
    Real.rpow_neg hNr.le, Real.rpow_neg hNr.le, Real.rpow_natCast,
    Finset.mul_sum]
  unfold patternMass scaledPatternWeight
  apply Finset.sum_congr rfl
  intro a _
  rw [one_div_pow]
  ring

end CBetaE.Continuous

end
