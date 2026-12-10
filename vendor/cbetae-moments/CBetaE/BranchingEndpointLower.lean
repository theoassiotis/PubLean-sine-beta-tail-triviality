/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingEndpointBound

/-! # Endpoint singularities give a uniform lower bound when delta<=1 -/

@[expose] public section

open Finset

namespace CBetaE

noncomputable def endpointPowerProduct {n : ℕ} (delta : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i, (y i * (1 - y i)) ^ (delta - 1)

theorem endpointPowerProduct_eq {n : ℕ} (delta : ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i ∧ y i < 1) :
    endpointPowerProduct delta y = (selbergEndpointProduct 2 2 y) ^ (delta - 1) := by
  simp only [endpointPowerProduct, selbergEndpointProduct, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact (finset_prod_rpow_nonneg _ _ (fun i _ => mul_nonneg (hy i).1.le (sub_pos.mpr (hy i).2).le) _).symm

/-- No asymptotic or integrability premise: this is a pointwise lower bound
on the strict source domain, with the exact Gamma factor retained. -/
theorem branchingLimitProduct_endpoint_lower {n : ℕ} {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hyU : ∀ i, 0 < y i ∧ y i < 1) (hzU : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    endpointPowerProduct delta y ≤ Real.Gamma delta ^ n * branchingLimitProduct delta y z := by
  rw [endpointPowerProduct_eq delta y hyU, branchingLimitProduct_eq_base_power hd hy hi]
  exact Real.rpow_le_rpow_of_nonpos (branchingLimitProduct_pos (by norm_num) hy hi)
    (branchingLimitProduct_two_le_endpoint n y z hy hi hzU) (by linarith)

end CBetaE

end
