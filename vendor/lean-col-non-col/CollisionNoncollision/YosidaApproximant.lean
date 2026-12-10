module

public import CollisionNoncollision.ResolventApproximation
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Bounded semigroup approximants of the variational resolvent. -/

@[expose] public section

namespace CollisionNoncollision

noncomputable section

local instance (μ : Law) : NormedAlgebra ℚ (ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

def yosidaGenerator (μ : Law) (n : ℕ) : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ :=
  ((n : ℝ) + 1) • (normalizedResolventSequence μ n - 1)

def yosidaSemigroup (μ : Law) (n : ℕ) (t : ℝ) : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ :=
  NormedSpace.exp (t • yosidaGenerator μ n)

theorem yosidaSemigroup_zero (μ : Law) (n : ℕ) : yosidaSemigroup μ n 0 = 1 := by
  unfold yosidaSemigroup
  have he : (0 : ℝ) • yosidaGenerator μ n = 0 := by ext f; simp
  rw [he, NormedSpace.exp_zero]

theorem yosidaSemigroup_add (μ : Law) (n : ℕ) (s t : ℝ) :
    yosidaSemigroup μ n (s + t) = yosidaSemigroup μ n s * yosidaSemigroup μ n t := by
  unfold yosidaSemigroup
  have he : (s + t) • yosidaGenerator μ n = s • yosidaGenerator μ n + t • yosidaGenerator μ n := by
    ext f
    simp [add_smul]
  rw [he]
  apply NormedSpace.exp_add_of_commute
  ext f
  simp [smul_smul, mul_comm s t]

theorem continuous_yosidaSemigroup (μ : Law) (n : ℕ) :
    Continuous (yosidaSemigroup μ n) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Poissonization of the normalized contraction resolvent. -/
theorem yosidaSemigroup_eq_scaled_exp (μ : Law) (n : ℕ) (t : ℝ) :
    yosidaSemigroup μ n t =
      Real.exp (-(t * ((n : ℝ) + 1))) •
        NormedSpace.exp ((t * ((n : ℝ) + 1)) • normalizedResolventSequence μ n) := by
  let c := t * ((n : ℝ) + 1)
  let R := normalizedResolventSequence μ n
  change NormedSpace.exp (t • (((n : ℝ) + 1) • (R - 1))) = Real.exp (-c) • NormedSpace.exp (c • R)
  rw [smul_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
  change NormedSpace.exp (c • R + (-c) • 1) = _
  have hc : Commute ((-c) • (1 : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ)) (c • R) := by
    ext f
    simp [smul_smul]
  rw [add_comm, NormedSpace.exp_add_of_commute hc]
  have he : NormedSpace.exp ((-c) • (1 : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ)) =
      Real.exp (-c) • (1 : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (-c) (𝔸 := ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ)).symm
  rw [he]
  ext f
  simp

end

end CollisionNoncollision

end
