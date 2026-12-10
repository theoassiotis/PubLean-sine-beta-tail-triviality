module

public import SineBetaMom.CJGaussianPathIdentities
public import SineBetaMom.CJGaussianPhysicalMeshIntegral
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SineBetaMom

/-- The geometric Brownian height as a continuous Brownian-time observable. -/
noncomputable def cjGaussianHeightPath (δ : ℝ) (w : OneSidedRealPath) : OneSidedRealPath :=
  ⟨fun u => Real.exp (w u - (δ+1/2) * (u : ℝ)), by fun_prop⟩

theorem measurable_cjGaussianHeightPath (δ : ℝ) : Measurable (cjGaussianHeightPath δ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun w : OneSidedRealPath => Real.exp (w u - (δ+1/2) * (u : ℝ)))
  exact Real.continuous_exp.measurable.comp ((ContinuousMap.measurable_eval u).sub measurable_const)

theorem cjGaussianIdealHeight_eq_physicalMesh {β : ℝ} (hβ : 0 < β) (δ : ℝ) {n : ℕ}
    (v : Fin n → ℝ × ℝ) {w : OneSidedRealPath} (hW : w 0 = 0)
    (hStd : ∀ j, brownianGridStandardIncrement (cjGaussianGrid β n) w j = (v j).2) (t : ℝ) :
    cjGaussianIdealHeight β δ v (finiteJacobiCellIndex (n+1) t) =
      cjGaussianHeightPath δ w (cjGaussianPhysicalMeshTime β n t) := by
  have hk := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.succ_pos n) t)
  rw [cjGaussianIdealHeight_eq_grid hβ δ v hW hStd hk]
  change _ = Real.exp (w (cjGaussianGrid β n _) - (δ+1/2) * (cjGaussianGrid β n _ : ℝ))
  rw [coe_cjGaussianGrid hβ]

theorem cjGaussianIdealHorizontal_eq_physicalMesh {β : ℝ} (hβ : 0 < β) (δ : ℝ) {n : ℕ}
    (v h : Fin n → ℝ × ℝ) {B W : OneSidedRealPath} (hB₀ : B 0 = 0)
    (hV : ∀ j, brownianGridStandardIncrement (cjGaussianGrid β n) B j = (v j).2)
    (hH : ∀ j, brownianGridStandardIncrement (cjGaussianGrid β n) W j = (h j).2) (t : ℝ) :
    cjGaussianIdealHorizontal β δ v h (finiteJacobiCellIndex (n+1) t) =
      cjGaussianPhysicalMeshWeightedSum β n (hyperbolicHeight (δ+1/2) (extendOneSidedPath B)) W t := by
  unfold cjGaussianIdealHorizontal cjGaussianPhysicalMeshWeightedSum brownianWeightedMeshSum cjHorizontalPartial
  apply Finset.sum_congr rfl
  intro j _
  change Real.sqrt (cjGaussianDiskClock β j) * cjGaussianIdealHeight β δ v j.val * (h j).2 =
    hyperbolicHeight (δ+1/2) (extendOneSidedPath B) (cjGaussianGrid β n j.castSucc : ℝ) *
      (W (cjGaussianGrid β n j.succ) - W (cjGaussianGrid β n j.castSucc))
  rw [cjGaussianIdealHeight_eq_grid hβ δ v hB₀ hV j.isLt.le]
  have hG : hyperbolicHeight (δ+1/2) (extendOneSidedPath B) (cjGaussianGrid β n j.castSucc : ℝ) =
      Real.exp (B (cjGaussianGrid β n j.castSucc) - (δ+1/2) * cjGaussianClock β n j.val) := by
    simp only [hyperbolicHeight, extendOneSidedPath, Real.toNNReal_coe]
    rw [coe_cjGaussianGrid hβ]
    rfl
  rw [hG, ← hH j]
  rw [mul_comm (Real.sqrt (cjGaussianDiskClock β j)), mul_assoc,
    sqrt_cjGaussianDiskClock_mul_standardIncrement hβ]
  rfl

end SineBetaMom

end
