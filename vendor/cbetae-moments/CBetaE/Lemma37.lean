/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OffEndpointDivergence
public import CBetaE.SourceDensityMass

/-! # Lemma 3.7: the large-beta exclusion, including the critical endpoint -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE.Continuous

theorem leadingCoefficient_eq_top_of_large_beta {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (beta : ℝ) (hb : 0 < beta) (hcrit : 2 * (k : ℝ) * (q : ℝ) ^ 2 ≤ beta) :
    leadingCoefficient k q beta hb = ⊤ := by
  have hd : 0 < 2 / beta := div_pos (by norm_num) hb
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hb2 : 2 ≤ beta := by nlinarith [mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ (k : ℝ))]
  have hd' : 2 / beta ≤ 1 := (div_le_one hb).mpr hb2
  have hcritical : 2 / beta * (k * q ^ 2 : ℕ) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    rw [div_mul_eq_mul_div]
    exact (div_le_one hb).mpr (by simpa only [mul_assoc] using hcrit)
  have hinf := offEndpoint_integral_eq_top hk hq hd' hcritical
  have hle : (∫⁻ x in strictRegion k q, ENNReal.ofReal (offEndpointProduct k q (2 / beta) x)) ≤
      ∫⁻ x in strictRegion k q,
        ENNReal.ofReal (affinePowerProduct (sourceGap k q) (sourcePower k q (2 / beta)) x) := by
    apply setLIntegral_mono' (isOpen_strictRegion k q).measurableSet
    intro x hx
    exact ENNReal.ofReal_le_ofReal (offEndpointProduct_le_sourceAtom hd hd' hx)
  rw [hinf, sourceAtom_integral_eq_density hd (isOpen_strictRegion k q).measurableSet (Subset.rfl),
    ← leadingCoefficient_eq_strictRegion k q beta hb] at hle
  by_contra hfinite
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) (top_le_iff.mp hle)

/-- The excluded half-line is closed: the critical beta itself diverges. -/
theorem lemma_3_7 {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    Ici (2 * (k : ℝ) * (q : ℝ) ^ 2) ∩ admissible k q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro beta ⟨hcrit, hb, hfinite⟩
  exact (ne_of_lt hfinite) (leadingCoefficient_eq_top_of_large_beta hk hq beta hb hcrit)

end CBetaE.Continuous

end
