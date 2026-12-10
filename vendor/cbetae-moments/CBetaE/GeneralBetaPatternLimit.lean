/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternCutoffError
public import CBetaE.RealCoefficientIntegral

/-! # General-beta convergence of the complete constrained pattern sum -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

/-- Interior convergence and proved uniform boundary tightness give the entire
coefficient, under precisely its source finiteness assumption. -/
theorem tendsto_pattern_mass {k q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    Tendsto (fun N : ℕ => patternMass N k q (2 / beta)) atTop
      (𝓝 (leadingCoefficient k q beta hb).toReal) := by
  classical
  have hd : 0 < 2 / beta := div_pos (by norm_num) hb
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have he : 0 < eps / 3 := by positivity
  obtain ⟨etaD, hetaD, hD⟩ := pattern_boundary_tightness hq beta hb hfin (eps / 3) he
  obtain ⟨j, hj⟩ := ((tendsto_coefficient_boundary_mass_toReal k q beta hb hfin).eventually_lt_const he).exists
  let etaC : ℝ := 1 / ((j : ℝ) + 1)
  have hetaC : 0 < etaC := by dsimp [etaC]; positivity
  let eta := min etaD etaC
  have heta : 0 < eta := lt_min hetaD hetaC
  obtain ⟨f, hone, hK, hsub, hf⟩ := exists_interior_cutoff k q heta
  have hcont := cutoff_integral_error hb hfin eta f hsub hf hone
  have hfinite : coefficientMeasure k q beta hb (boundaryLayer k q etaC) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    rw [coefficientMeasure_region]
    exact hfin
  have hsmall : (coefficientMeasure k q beta hb (boundaryLayer k q eta)).toReal < eps / 3 :=
    (ENNReal.toReal_mono hfinite
      (measure_mono (boundaryLayer_mono k q (min_le_right etaD etaC)))).trans_lt hj
  have hcut := Metric.tendsto_nhds.mp (tendsto_pattern_cutoff_sum hq hd f hK hsub hf) (eps / 3) he
  filter_upwards [hD, hcut, eventually_ge_atTop 1] with N hdisc hcutN hNp
  have herr := pattern_cutoff_error (by omega : 0 < N) hq hd eta f hf hone
  have hdiscrete : patternMass N k q (2 / beta) - patternCutoffSum N k q (2 / beta) f < eps / 3 :=
    herr.2.trans_lt ((patternBoundaryMass_mono hd (min_le_left etaD etaC)).trans_lt hdisc)
  rw [Real.dist_eq] at hcutN ⊢
  have habs := abs_lt.mp hcutN
  apply abs_lt.mpr
  constructor <;> linarith [hcont.1, hcont.2, herr.1]

end CBetaE.Continuous

end
