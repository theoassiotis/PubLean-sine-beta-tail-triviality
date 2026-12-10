/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingParameterComparison
public import CBetaE.SourceDensityMass

/-! # Parameter comparison for the complete source density -/

@[expose] public section

open scoped ENNReal

namespace CBetaE.Continuous

theorem gamma_normalised_arrayDensity_eq {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    (x : FreeIndex k q → ℝ) :
    Real.Gamma delta ^ ((k * q) ^ 2) * (arrayDensity k q delta hd x).toReal =
      (∏ r : Fin (k * q), Real.Gamma delta ^ r.val *
        (branchingDensity delta hd (leftRow (restore x) r.val (by omega))
          (leftRow (restore x) (r.val + 1) r.isLt)).toReal) *
      (∏ r : Fin (k * q), Real.Gamma delta ^ (r.val + 1) *
        (branchingDensity delta hd (rightRow (restore x) (r.val + 1) r.isLt)
          (edgeExtension (rightRow (restore x) r.val (by omega)))).toReal) := by
  simp only [Finset.prod_mul_distrib, arrayDensity, ENNReal.toReal_mul, ENNReal.toReal_prod]
  rw [← paired_gamma_powers (Real.Gamma delta) (k * q)]
  ring

theorem arrayDensity_normalised_comparison_strict {k q : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    Real.Gamma delta ^ ((k * q) ^ 2) * (arrayDensity k q delta hd x).toReal ≤
      Real.Gamma delta' ^ ((k * q) ^ 2) * (arrayDensity k q delta' hd' x).toReal := by
  have hxR := strictRegion_subset_region k q hx
  have hl (r : Fin (k * q)) := branchingDensity_parameter_comparison_strict hd hd' hdd
    (leftRow_strictAnti hx r.val (by omega)) (hx.2.1 r.val r.isLt)
    (fun i => (hxR.1 _).2) (fun i => (hxR.1 _).1)
  have hr (r : Fin (k * q)) := branchingDensity_parameter_comparison_strict hd hd' hdd
    (rightRow_strictAnti hx (r.val + 1) r.isLt)
    (rightRow_strictly_interlaces_extension hx r.val r.isLt)
    (fun i => (hxR.1 _).2) (by
      intro i
      refine Fin.cases (by norm_num [edgeExtension]) (fun j => ?_) i
      refine Fin.lastCases (by simp [edgeExtension]) (fun j => ?_) j
      simp only [edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]
      exact (hxR.1 _).1)
  rw [gamma_normalised_arrayDensity_eq hd x, gamma_normalised_arrayDensity_eq hd' x]
  apply mul_le_mul
  · exact Finset.prod_le_prod₀ (fun r _ => mul_nonneg
      (pow_pos (Real.Gamma_pos_of_pos hd) _).le ENNReal.toReal_nonneg) (fun r _ => hl r)
  · exact Finset.prod_le_prod₀ (fun r _ => mul_nonneg
      (pow_pos (Real.Gamma_pos_of_pos hd) _).le ENNReal.toReal_nonneg) (fun r _ => hr r)
  · exact Finset.prod_nonneg fun r _ => mul_nonneg
      (pow_pos (Real.Gamma_pos_of_pos hd) _).le ENNReal.toReal_nonneg
  · exact Finset.prod_nonneg fun r _ => mul_nonneg
      (pow_pos (Real.Gamma_pos_of_pos hd') _).le ENNReal.toReal_nonneg

/-- This pointwise comparison is used only on the strict region; its null
complement has no effect on the coefficient integral. -/
theorem arrayDensity_parameter_comparison_strict {k q : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    arrayDensity k q delta hd x ≤
      ENNReal.ofReal ((Real.Gamma delta' / Real.Gamma delta) ^ ((k * q) ^ 2)) *
        arrayDensity k q delta' hd' x := by
  have hn := arrayDensity_normalised_comparison_strict hd hd' hdd hx
  have hG : 0 < Real.Gamma delta ^ ((k * q) ^ 2) := pow_pos (Real.Gamma_pos_of_pos hd) _
  have hr : (arrayDensity k q delta hd x).toReal ≤
      (Real.Gamma delta' / Real.Gamma delta) ^ ((k * q) ^ 2) *
        (arrayDensity k q delta' hd' x).toReal := by
    calc
      _ ≤ (Real.Gamma delta' ^ ((k * q) ^ 2) * (arrayDensity k q delta' hd' x).toReal) /
          Real.Gamma delta ^ ((k * q) ^ 2) := (le_div_iff₀ hG).mpr (by simpa only [mul_comm] using hn)
      _ = _ := by rw [div_pow]; ring
  have he := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_toReal (arrayDensity_ne_top hd hx),
    ENNReal.ofReal_mul (pow_pos (div_pos (Real.Gamma_pos_of_pos hd') (Real.Gamma_pos_of_pos hd)) _).le,
    ENNReal.ofReal_toReal (arrayDensity_ne_top hd' hx)] at he
  exact he

                                                                        
                                    
theorem arrayDensity_parameter_comparison_ae {k q : ℕ} {delta delta' : ℝ}
    (hd : 0 < delta) (hd' : 0 < delta') (hdd : delta' ≤ delta) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (region k q),
      arrayDensity k q delta hd x ≤
        ENNReal.ofReal ((Real.Gamma delta' / Real.Gamma delta) ^ ((k * q) ^ 2)) *
          arrayDensity k q delta' hd' x := by
  rw [restrict_region_eq_restrict_strictRegion]
  filter_upwards [MeasureTheory.ae_restrict_mem (isOpen_strictRegion k q).measurableSet] with x hx
  exact arrayDensity_parameter_comparison_strict hd hd' hdd hx

end CBetaE.Continuous

end
