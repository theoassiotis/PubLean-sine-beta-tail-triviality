/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousDensityIdentity

                                                                              

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

theorem branchingLimitProduct_pos {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    0 < branchingLimitProduct delta y z := by
  have hz := strictly_interlacing_upper_strictAnti hi
  rw [branchingLimitProduct_eq_symmetric_ratio delta hy.antitone
    (fun i => ⟨(hi i).1.le, (hi i).2.le⟩)]
  apply div_pos
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Real.rpow_pos_of_pos (strictly_interlacing_cross_gap_pos hi i j) _
  · exact mul_pos (pow_pos (Real.Gamma_pos_of_pos hd) _)
      (mul_pos (rowGapPowerProduct_pos (delta - 1) hy) (rowGapPowerProduct_pos (delta - 1) hz))

theorem branchingDensity_toReal_eq_limit {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    (Continuous.branchingDensity delta hd y z).toReal = branchingLimitProduct delta y z := by
  rw [branchingDensity_eq_ofReal_limit hd hy hi,
    ENNReal.toReal_ofReal (branchingLimitProduct_pos hd hy hi).le]

theorem denominator_edge_degree (delta : ℝ) (n N : ℕ) :
    ((N : ℝ) ^ (delta - 1)) ^ n = (N : ℝ) ^ ((n : ℝ) * (delta - 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), mul_comm]

                                                                              
                                                                                
theorem tendsto_branchingDensity {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : ℕ → Fin n → ℕ) (lam : ℕ → Fin (n + 1) → ℕ)
    (hmu : ∀ N, Antitone (mu N)) (hi : ∀ N, Interlaces (mu N) (lam N))
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (hy : StrictAnti y)
    (hz : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hym : ∀ i, Tendsto (fun N : ℕ => (mu N i : ℝ) / N) atTop (𝓝 (y i)))
    (hzm : ∀ i, Tendsto (fun N : ℕ => (lam N i : ℝ) / N) atTop (𝓝 (z i))) :
    Tendsto (fun N : ℕ => branchingProduct delta (mu N) (lam N) /
      (N : ℝ) ^ ((n : ℝ) * (delta - 1))) atTop
      (𝓝 (Continuous.branchingDensity delta hd y z).toReal) := by
  rw [branchingDensity_toReal_eq_limit hd hy hz]
  simpa only [denominator_edge_degree] using
    tendsto_branchingProduct_interior hd mu lam hmu hi y z hy hz hym hzm

end CBetaE

end
