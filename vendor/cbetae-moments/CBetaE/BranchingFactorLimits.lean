/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingGamma
public import CBetaE.ScaledGammaRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Interior limits for individual branching factors -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

theorem tendsto_scaled_nat_gap {a b : ℕ → ℕ} {x y : ℝ}
    (hab : ∀ᶠ N in atTop, b N ≤ a N)
    (ha : Tendsto (fun N : ℕ => (a N : ℝ) / N) atTop (𝓝 x))
    (hb : Tendsto (fun N : ℕ => (b N : ℝ) / N) atTop (𝓝 y)) :
    Tendsto (fun N : ℕ => ((a N - b N : ℕ) : ℝ) / N) atTop (𝓝 (x - y)) := by
  apply (ha.sub hb).congr'
  filter_upwards [hab] with N hN
  rw [Nat.cast_sub hN, sub_div]

theorem tendsto_scaled_gammaGap {delta x : ℝ} (hd : 0 < delta) (hx : 0 < x)
    (s : ℕ) (g : ℕ → ℕ)
    (hg : Tendsto (fun N : ℕ => (g N : ℝ) / N) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ => gammaGap delta s (g N) / (N : ℝ) ^ (delta - 1))
      atTop (𝓝 (x ^ (delta - 1))) := by
  have he : delta * (s : ℝ) + delta - (delta * s + 1) = delta - 1 := by ring
  have h := tendsto_scaled_gamma_ratio
    (by positivity : 0 < delta * (s : ℝ) + delta)
    (by positivity : 0 < delta * (s : ℝ) + 1) hx g hg
  rw [he] at h
  convert h using 1
  funext N
  unfold gammaGap
  rw [show delta * (s : ℝ) + delta + g N = (g N : ℝ) + delta * s + delta by ring,
    show delta * (s : ℝ) + 1 + g N = (g N : ℝ) + delta * s + 1 by ring]

/-- Off-diagonal factors have degree zero in the lattice denominator. -/
theorem tendsto_branchFactor_offDiagonal {delta : ℝ} (hd : 0 < delta) (s : ℕ)
    (a b c d : ℕ → ℕ) (horder : ∀ N, c N ≤ a N ∧ c N ≤ b N ∧ d N ≤ c N)
    {A B C D : ℝ}
    (ha : Tendsto (fun N : ℕ => (a N : ℝ) / N) atTop (𝓝 A))
    (hb : Tendsto (fun N : ℕ => (b N : ℝ) / N) atTop (𝓝 B))
    (hc : Tendsto (fun N : ℕ => (c N : ℝ) / N) atTop (𝓝 C))
    (hd' : Tendsto (fun N : ℕ => (d N : ℝ) / N) atTop (𝓝 D))
    (hAC : C < A) (hBC : C < B) (hCD : D < C) :
    Tendsto (fun N => branchFactor delta (a N) (b N) (c N) (d N) s) atTop
      (𝓝 (((B - D) ^ (delta - 1) / (B - C) ^ (delta - 1)) *
        ((A - C) ^ (delta - 1) / (A - D) ^ (delta - 1)))) := by
  have hBD : D < B := hCD.trans hBC
  have hAD : D < A := hCD.trans hAC
  have h1 := tendsto_scaled_gammaGap hd (sub_pos.mpr hBD) s (fun N => b N - d N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).2.2.trans (horder N).2.1) hb hd')
  have h2 := tendsto_scaled_gammaGap hd (sub_pos.mpr hBC) s (fun N => b N - c N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).2.1) hb hc)
  have h3 := tendsto_scaled_gammaGap hd (sub_pos.mpr hAC) s (fun N => a N - c N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).1) ha hc)
  have h4 := tendsto_scaled_gammaGap hd (sub_pos.mpr hAD) s (fun N => a N - d N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).2.2.trans (horder N).1) ha hd')
  have h := (h1.div h2 (Real.rpow_pos_of_pos (sub_pos.mpr hBC) _).ne').mul
    (h3.div h4 (Real.rpow_pos_of_pos (sub_pos.mpr hAD) _).ne')
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [branchFactor_eq_gammaGap hd (horder N).1 (horder N).2.1 (horder N).2.2]
  have hp : (N : ℝ) ^ (delta - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0 < (N : ℝ)) _).ne'
  change ((gammaGap delta s (b N - d N) / (N : ℝ) ^ (delta - 1)) /
      (gammaGap delta s (b N - c N) / (N : ℝ) ^ (delta - 1))) *
    ((gammaGap delta s (a N - c N) / (N : ℝ) ^ (delta - 1)) /
      (gammaGap delta s (a N - d N) / (N : ℝ) ^ (delta - 1))) = _
  field_simp

/-- Each diagonal factor contributes one power `N^(delta-1)` and one Gamma normaliser. -/
theorem tendsto_branchFactor_diagonal {delta : ℝ} (hd : 0 < delta)
    (a b d : ℕ → ℕ) (horder : ∀ N, d N ≤ b N ∧ b N ≤ a N)
    {A B D : ℝ}
    (ha : Tendsto (fun N : ℕ => (a N : ℝ) / N) atTop (𝓝 A))
    (hb : Tendsto (fun N : ℕ => (b N : ℝ) / N) atTop (𝓝 B))
    (hd' : Tendsto (fun N : ℕ => (d N : ℝ) / N) atTop (𝓝 D))
    (hAB : B < A) (hBD : D < B) :
    Tendsto (fun N : ℕ => branchFactor delta (a N) (b N) (b N) (d N) 0 /
      (N : ℝ) ^ (delta - 1)) atTop
      (𝓝 (((B - D) ^ (delta - 1) / Real.Gamma delta) *
        ((A - B) ^ (delta - 1) / (A - D) ^ (delta - 1)))) := by
  have hAD : D < A := hBD.trans hAB
  have h1 := tendsto_scaled_gammaGap hd (sub_pos.mpr hBD) 0 (fun N => b N - d N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).1) hb hd')
  have h2 := tendsto_scaled_gammaGap hd (sub_pos.mpr hAB) 0 (fun N => a N - b N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).2) ha hb)
  have h3 := tendsto_scaled_gammaGap hd (sub_pos.mpr hAD) 0 (fun N => a N - d N)
    (tendsto_scaled_nat_gap (.of_forall fun N => (horder N).1.trans (horder N).2) ha hd')
  have h := (h1.div_const (Real.Gamma delta)).mul
    (h2.div h3 (Real.rpow_pos_of_pos (sub_pos.mpr hAD) _).ne')
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [branchFactor_eq_gammaGap hd (horder N).2 le_rfl (horder N).1, Nat.sub_self,
    gammaGap_zero hd]
  have hp : (N : ℝ) ^ (delta - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0 < (N : ℝ)) _).ne'
  change ((gammaGap delta 0 (b N - d N) / (N : ℝ) ^ (delta - 1)) / Real.Gamma delta) *
    ((gammaGap delta 0 (a N - b N) / (N : ℝ) ^ (delta - 1)) /
      (gammaGap delta 0 (a N - d N) / (N : ℝ) ^ (delta - 1))) = _
  field_simp

end CBetaE

end
