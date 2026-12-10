/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GammaRatios
import Mathlib.Tactic.FieldSimp

/-! # Gamma-ratio limits along varying lattice gaps -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

/-- If a lattice gap divided by the denominator approaches a positive value,
the normalised Gamma ratio approaches the corresponding continuous power. -/
theorem tendsto_scaled_gamma_ratio {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (g : ℕ → ℕ) (hg : Tendsto (fun N : ℕ => (g N : ℝ) / N) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ =>
      (Real.Gamma (a + g N) / Real.Gamma (b + g N)) / (N : ℝ) ^ (a - b))
      atTop (𝓝 (x ^ (a - b))) := by
  have hginf : Tendsto (fun N : ℕ => (g N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.num hx hg
  have hgNat : Tendsto g atTop atTop := by
    exact tendsto_natCast_atTop_iff.mp hginf
  have hratio := (tendsto_gamma_ratio ha hb).comp hgNat
  have hpower := hg.rpow_const (p := a - b) (Or.inl hx.ne')
  have h := hratio.mul hpower
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1, hgNat.eventually (eventually_ge_atTop 1)] with N hN hgN
  have hgp : 0 < (g N : ℝ) := by exact_mod_cast hgN
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp := (Real.rpow_pos_of_pos hgp (a - b)).ne'
  change (Real.Gamma (a + g N) / Real.Gamma (b + g N)) /
    (g N : ℝ) ^ (a - b) * ((g N : ℝ) / N) ^ (a - b) = _
  rw [Real.div_rpow hgp.le hNp.le]
  field_simp

end CBetaE

end
