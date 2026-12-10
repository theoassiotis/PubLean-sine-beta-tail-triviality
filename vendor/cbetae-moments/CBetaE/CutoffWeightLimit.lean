/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.UniformPatternWeight
public import CBetaE.InteriorCutoff
public import CBetaE.GridRiemann
public import CBetaE.PatternBoundaryTightness

/-! # Weighted pattern sums converge for compact interior cutoffs -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CBetaE.Continuous

noncomputable def patternCutoffSum (N k q : ℕ) (delta : ℝ)
    (f : (FreeIndex k q → ℝ) → ℝ) : ℝ :=
  ∑ a : IPattern N k q, f (restrict (normalisedSquare a.val)) * scaledPatternWeight delta a

theorem tendsto_pattern_cutoff_sum {k q : ℕ} (hq : 0 < q) {delta : ℝ} (hd : 0 < delta)
    (f : C((FreeIndex k q → ℝ), ℝ)) (hK : IsCompact (tsupport f))
    (hsub : tsupport f ⊆ strictRegion k q) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    Tendsto (fun N : ℕ => patternCutoffSum N k q delta f) atTop
      (𝓝 (∫ x in region k q, f x * (arrayDensity k q delta hd x).toReal)) := by
  classical
  let F := fun x => f x * (arrayDensity k q delta hd x).toReal
  let R := fun N : ℕ => (∑ a : IPattern N k q, F (restrict (normalisedSquare a.val))) /
    (N : ℝ) ^ ((k * q) ^ 2 - (k - 1))
  have hR : Tendsto R atTop (𝓝 (∫ x in region k q, F x)) :=
    tendsto_pattern_riemann_sum k q hq F (continuous_cutoff_density hd f hsub)
  have herr : Tendsto (fun N : ℕ => patternCutoffSum N k q delta f - R N) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    let M : ℝ := (volume (region k q)).toReal + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let e : ℝ := eps / (2 * M)
    have he : 0 < e := div_pos heps (by positivity)
    have hc := (tendsto_pattern_count k q hq).eventually_lt_const
      (show (volume (region k q)).toReal < M by dsimp [M]; linarith)
    filter_upwards [uniform_pattern_weight_on_compact hq hd hK hsub e he,
      hc, eventually_ge_atTop 1] with N hN hcount hNp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
    have hcell : 0 ≤ (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q) := by positivity
    have heach (a : IPattern N k q) :
        |f (restrict (normalisedSquare a.val)) *
          (a.val.weight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) -
            (arrayDensity k q delta hd (restrict (normalisedSquare a.val))).toReal)| ≤ e := by
      let x := restrict (normalisedSquare a.val)
      by_cases hx : x ∈ tsupport f
      · rw [abs_mul, abs_of_nonneg (hf x).1]
        exact (mul_le_mul_of_nonneg_left (hN a hx).le (hf x).1).trans
          (by nlinarith [(hf x).2])
      · have hz := image_eq_zero_of_notMem_tsupport hx
        simp only [show f (restrict (normalisedSquare a.val)) = 0 from hz, zero_mul, abs_zero]
        exact he.le
    have hcellEq : (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q) =
        1 / (N : ℝ) ^ ((k * q) ^ 2 - (k - 1)) := by
      rw [card_freeIndex hq, one_div_pow]
    have heq : patternCutoffSum N k q delta f - R N =
        (∑ a : IPattern N k q, f (restrict (normalisedSquare a.val)) *
          (a.val.weight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) -
            (arrayDensity k q delta hd (restrict (normalisedSquare a.val))).toReal)) *
              (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q) := by
      simp only [patternCutoffSum, scaledPatternWeight, R, F, hcellEq]
      rw [Finset.sum_div]
      simp only [Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
    rw [Real.dist_eq, sub_zero, heq, abs_mul, abs_of_nonneg hcell]
    calc
      _ ≤ (∑ _a : IPattern N k q, e) * (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q) :=
        mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun a _ => heach a))) hcell
      _ = e * ((Nat.card (IPattern N k q) : ℝ) /
          (N : ℝ) ^ ((k * q) ^ 2 - (k - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcellEq,
          Nat.card_eq_fintype_card]
        ring
      _ ≤ e * M := mul_le_mul_of_nonneg_left hcount.le he.le
      _ < eps := by dsimp [e]; field_simp; linarith
  have h := herr.add hR
  simpa only [zero_add, sub_add_cancel] using h

end CBetaE.Continuous

end
