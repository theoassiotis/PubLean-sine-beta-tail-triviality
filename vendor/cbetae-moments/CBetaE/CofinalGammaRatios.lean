/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GammaRatios
import Mathlib.Tactic.FieldSimp

/-! # Gamma-ratio limits along arbitrary cofinal lattice denominators -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

theorem tendsto_scaled_gamma_ratio_along {α : Type*} {l : Filter α} {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (g D : α → ℕ)
    (hD : Tendsto D l atTop)
    (hg : Tendsto (fun t => (g t : ℝ) / D t) l (𝓝 x)) :
    Tendsto (fun t => (Real.Gamma (a + g t) / Real.Gamma (b + g t)) /
      (D t : ℝ) ^ (a - b)) l (𝓝 (x ^ (a - b))) := by
  have hDen : Tendsto (fun t => (D t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hD
  have hginf : Tendsto (fun t => (g t : ℝ)) l atTop := hDen.num hx hg
  have hgNat : Tendsto g l atTop := tendsto_natCast_atTop_iff.mp hginf
  have hratio := (tendsto_gamma_ratio ha hb).comp hgNat
  have hpower := hg.rpow_const (p := a - b) (Or.inl hx.ne')
  have h := hratio.mul hpower
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop 1),
    hgNat.eventually (eventually_ge_atTop 1)] with t hDt hgt
  have hgp : 0 < (g t : ℝ) := by exact_mod_cast hgt
  have hDp : 0 < (D t : ℝ) := by exact_mod_cast hDt
  have hp := (Real.rpow_pos_of_pos hgp (a - b)).ne'
  change (Real.Gamma (a + g t) / Real.Gamma (b + g t)) /
    (g t : ℝ) ^ (a - b) * ((g t : ℝ) / D t) ^ (a - b) = _
  rw [Real.div_rpow hgp.le hDp.le]
  field_simp

end CBetaE

end
