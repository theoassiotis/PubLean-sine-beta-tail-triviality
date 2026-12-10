/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GridBoundaryMass

/-! # Uniform disappearance of the actual discrete boundary mass -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

theorem tendsto_coefficient_boundary_mass_toReal (k q : ℕ) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    Tendsto (fun n : ℕ => (coefficientMeasure k q beta hb
      (boundaryLayer k q (1 / ((n : ℝ) + 1)))).toReal) atTop (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_coefficient_boundary_mass k q beta hb hfin)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using h

/-- Finiteness of the source coefficient controls all discrete boundary samples,
uniformly in the size and choice of the finite sample set. -/
theorem grid_boundary_tightness {k q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
      ∀ᶠ N in atTop, ∀ hN : 2 ≤ N, ∀ S : Finset (GridPoint N k q),
        (∀ z ∈ S, scaledCoordinates N z.val ∈ boundaryLayer k q eta) →
        (∑ z ∈ S,
          ((gridIPattern (by omega : 0 < N) hq z).val.weight (2 / beta) /
            (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (2 / beta - 1))) *
              (1 / (N : ℝ)) ^ Fintype.card (FreeIndex k q)) < eps := by
  classical
  obtain ⟨C, hC, B, hB, hbound⟩ := grid_boundary_mass_bound hq beta hb hfin
  let G : ℝ := Real.Gamma (2 / beta) ^ ((k * q) ^ 2)
  have hG : 0 < G := pow_pos (Real.Gamma_pos_of_pos (div_pos (by norm_num) hb)) _
  intro eps heps
  have ht := (tendsto_coefficient_boundary_mass_toReal k q beta hb hfin).const_mul G
  have hs : ∀ᶠ j : ℕ in atTop,
      G * (coefficientMeasure k q beta hb
        (boundaryLayer k q (1 / ((j : ℝ) + 1)))).toReal < C * eps := by
    apply Tendsto.eventually_lt_const (mul_pos hC heps)
    simpa only [mul_zero] using ht
  obtain ⟨j, hj⟩ := hs.exists
  let eta : ℝ := 1 / (2 * ((j : ℝ) + 1))
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hetwo : 2 * eta = 1 / ((j : ℝ) + 1) := by
    dsimp [eta]
    field_simp
  refine ⟨eta, heta, ?_⟩
  have hBN : Tendsto (fun N : ℕ => B / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hBN.eventually_lt_const heta] with N hNeta
  intro hN S hS
  have h := hbound N hN eta S hS
  have hsub : boundaryLayer k q (eta + B / N) ⊆
      boundaryLayer k q (1 / ((j : ℝ) + 1)) :=
    boundaryLayer_mono k q (by linarith)
  have hfinite : coefficientMeasure k q beta hb
      (boundaryLayer k q (1 / ((j : ℝ) + 1))) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    rw [coefficientMeasure_region]
    exact hfin
  have hm := ENNReal.toReal_mono hfinite (measure_mono hsub)
  have hlt := h.trans_lt ((mul_le_mul_of_nonneg_left hm hG.le).trans_lt hj)
  exact (mul_lt_mul_iff_right₀ hC).mp hlt

end CBetaE.Continuous

end
