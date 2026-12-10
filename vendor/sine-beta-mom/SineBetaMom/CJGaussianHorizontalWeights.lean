module

public import SineBetaMom.CJGaussianHorizontalCoupling
public import SineBetaMom.CJGaussianHorizontalTrim

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The true finite horizontal coefficient after extracting sqrt(2/s). -/
noncomputable def cjGaussianHorizontalTrueWeight (Y step : ℝ) : ℝ := Y * (1 + step) / 2

theorem cjGaussianHorizontal_weight_bounds {Y Z step B q a : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hY : |Y| ≤ B) (hYZ : |Y - Z| ≤ q) (hStep : |step - 1| ≤ a) :
    |cjGaussianHorizontalTrueWeight Y step| ≤ B * (1 + a / 2) ∧
      |cjGaussianHorizontalTrueWeight Y step - Z| ≤ q + B * a / 2 := by
  have hCorr : |Y * (step - 1) / 2| ≤ B * a / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul hY hStep (abs_nonneg _) hB) (by norm_num)
  have hTrue : cjGaussianHorizontalTrueWeight Y step = Y + Y * (step - 1) / 2 := by
    unfold cjGaussianHorizontalTrueWeight
    ring
  constructor
  · rw [hTrue]
    calc
      _ ≤ |Y| + |Y * (step - 1) / 2| := abs_add_le _ _
      _ ≤ B + B * a / 2 := add_le_add hY hCorr
      _ = _ := by ring
  · rw [hTrue, show Y + Y * (step - 1) / 2 - Z = (Y - Z) + Y * (step - 1) / 2 by ring]
    exact (abs_add_le _ _).trans (add_le_add hYZ hCorr)

/-- Exact scaling identity between the original Pearson increment and the
normalized coupled coordinate. -/
theorem cjGaussianHorizontal_true_increment_eq {s : ℝ} (hs : 0 < s) (Y step p : ℝ) :
    Y * (1 + step) * (p / Real.sqrt (2 * s)) =
      Real.sqrt (2 / s) * (cjGaussianHorizontalTrueWeight Y step * p) := by
  have hS : 0 < Real.sqrt (2 * s) := Real.sqrt_pos.2 (by positivity)
  have hRoots : Real.sqrt (2 / s) * Real.sqrt (2 * s) = 2 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / s)]
    have hRad : (2 / s) * (2 * s) = (4 : ℝ) := by field_simp; ring
    rw [hRad]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show Y * (1 + step) * (p / Real.sqrt (2 * s)) = (Y * (1 + step) * p) / Real.sqrt (2 * s) by ring]
  apply (div_eq_iff hS.ne').mpr
  calc
    _ = (Real.sqrt (2 / s) * Real.sqrt (2 * s)) * (Y * (1 + step) * p) / 2 := by rw [hRoots]; ring
    _ = _ := by unfold cjGaussianHorizontalTrueWeight; ring

/-- Concrete local horizontal approximation using the actual Pearson--Gaussian
coupling marginals. Uniform vertical prefix error q and step error a give
coefficient error q+B*a/2 on the good environment set. -/
theorem cjGaussianHorizontal_coupled_weight_maximal {YEnv : Type*} [MeasurableSpace YEnv]
    {η : Measure YEnv} [IsProbabilityMeasure η] {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (s dclock : Fin n → ℝ) (hs : ∀ j, 0 < s j) (hSafe : ∀ j, 1 / 2 < s j + δ)
    (hClock : ∀ j, 0 ≤ dclock j) {B q a e R : ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (ha : 0 ≤ a) (hR : 0 < R)
    (Y Z step : YEnv → Fin n → ℝ)
    (hY : ∀ j, Measurable (fun y => Y y j)) (hZ : ∀ j, Measurable (fun y => Z y j))
    (hStep : ∀ j, Measurable (fun y => step y j))
    {A : Set YEnv} (hA : MeasurableSet A)
    (hYBound : ∀ y ∈ A, ∀ j, |Y y j| ≤ B)
    (hPrefix : ∀ y ∈ A, ∀ j, |Y y j - Z y j| ≤ q)
    (hStepBound : ∀ y ∈ A, ∀ j, |step y j - 1| ≤ a)
    (hError : ∀ j, cjGaussianHorizontalCouplingError δ (s j) ≤ e) :
    η.prod (Measure.pi fun j => cjGaussianPearsonCoupling δ (s j))
      {v | ∃ k ≤ n, R ≤ |cjGaussianHorizontalDifference dclock
        (fun j => cjGaussianHorizontalTrueWeight (Y v.1 j) (step v.1 j)) (Z v.1) k v.2|} ≤
      η Aᶜ + ENNReal.ofReal
        (2 * ((B * (1 + a / 2)) ^ (2 : ℕ) * e + (q + B * a / 2) ^ (2 : ℕ)) *
          (∑ j, dclock j) / R ^ (2 : ℕ)) := by
  let _ (j : Fin n) := cjGaussianPearsonCoupling_isProbabilityMeasure hδ (hs j)
  apply cjGaussianHorizontal_conditional_difference_maximal_uniform
    (fun j => cjGaussianPearsonCoupling δ (s j))
    (fun j => memLp_cjGaussianHorizontalCoupling_fst hδ (hs j) (hSafe j))
    (fun j => memLp_cjGaussianHorizontalCoupling_snd hδ (hs j))
    (fun j => integral_cjGaussianHorizontalCoupling_fst hδ (hs j))
    (fun j => integral_cjGaussianHorizontalCoupling_snd hδ (hs j))
    dclock hClock (by positivity) (by positivity)
    (fun y j => cjGaussianHorizontalTrueWeight (Y y j) (step y j)) Z
    (fun j => by unfold cjGaussianHorizontalTrueWeight; fun_prop) hZ hA
    (fun y hy j => (cjGaussianHorizontal_weight_bounds hB hq ha
      (hYBound y hy j) (hPrefix y hy j) (hStepBound y hy j)).1)
    (fun y hy j => (cjGaussianHorizontal_weight_bounds hB hq ha
      (hYBound y hy j) (hPrefix y hy j) (hStepBound y hy j)).2)
    hError (fun j => (integral_cjGaussianHorizontalCoupling_snd_sq hδ (hs j)).le) hR

end SineBetaMom

end
