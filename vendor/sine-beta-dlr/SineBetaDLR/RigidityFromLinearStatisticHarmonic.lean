module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology ENNReal

namespace SineBetaDLR.RigidityLinearStatistic

noncomputable section

/-- Unnormalized harmonic weight of the (i)-th test. -/
def harmonicWeight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem harmonicWeight_pos (i : ℕ) : 0 < harmonicWeight i := by
  unfold harmonicWeight
  positivity

theorem harmonicWeight_mul_succ (i : ℕ) : harmonicWeight i * ((i : ℝ) + 1) = 1 := by
  rw [harmonicWeight, div_mul_cancel₀ _ (by positivity)]

def harmonicWeightSum (m : ℕ) : ℝ := ∑ i ∈ range m, harmonicWeight i

theorem harmonicWeightSum_succ (m : ℕ) :
    harmonicWeightSum (m + 1) = harmonicWeightSum m + harmonicWeight m := by
  unfold harmonicWeightSum
  exact sum_range_succ _ _

theorem harmonicWeightSum_pos {m : ℕ} (hm : 0 < m) : 0 < harmonicWeightSum m :=
  sum_pos (fun i _ => harmonicWeight_pos i) ⟨0, mem_range.mpr hm⟩

theorem tendsto_harmonicWeightSum : Tendsto harmonicWeightSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

private def geometricHistory (j : ℕ) : ℝ :=
  ∑ i ∈ range j, harmonicWeight i * ((2 : ℝ) ^ i / (2 : ℝ) ^ j)

private theorem geometricHistory_succ (j : ℕ) :
    geometricHistory (j + 1) = (geometricHistory j + harmonicWeight j) / 2 := by
  have h (i : ℕ) : harmonicWeight i * ((2 : ℝ) ^ i / (2 : ℝ) ^ (j + 1)) =
      (harmonicWeight i * ((2 : ℝ) ^ i / (2 : ℝ) ^ j)) / 2 := by
    rw [pow_succ, div_mul_eq_div_div, mul_div_assoc]
  unfold geometricHistory
  rw [sum_range_succ]
  simp_rw [h]
  rw [← sum_div, div_self (by positivity : (2 : ℝ) ^ j ≠ 0), mul_one, add_div]

private theorem geometricHistory_le (j : ℕ) :
    geometricHistory j ≤ 3 * harmonicWeight j := by
  induction j with
  | zero => simp [geometricHistory, harmonicWeight]
  | succ j ih =>
    rw [geometricHistory_succ]
    cases j with
    | zero => norm_num [geometricHistory, harmonicWeight]
    | succ j =>
      calc
        _ ≤ (3 * harmonicWeight (j + 1) + harmonicWeight (j + 1)) / 2 :=
          div_le_div_of_nonneg_right (add_le_add ih le_rfl) (by norm_num)
        _ = 2 * harmonicWeight (j + 1) := by ring
        _ ≤ _ := by
          unfold harmonicWeight
          have h₁ : 0 < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
          have h₂ : 0 < ((j + 1 + 1 : ℕ) : ℝ) + 1 := by positivity
          simp only [mul_one_div]
          apply (div_le_div_iff₀ h₁ h₂).mpr
          push_cast
          linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]

variable {Ω : Type*}

/-- The weighted sum before division by the harmonic normalization. -/
def harmonicWeightedSum (Y : ℕ → Ω → ℝ) (m : ℕ) (x : Ω) : ℝ :=
  ∑ i ∈ range m, harmonicWeight i * Y i x

theorem harmonicWeightedSum_succ (Y : ℕ → Ω → ℝ) (m : ℕ) (x : Ω) :
    harmonicWeightedSum Y (m + 1) x = harmonicWeightedSum Y m x + harmonicWeight m * Y m x := by
  unfold harmonicWeightedSum
  exact sum_range_succ _ _

variable [MeasurableSpace Ω]

theorem memLp_harmonicWeightedSum {μ : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hLp : ∀ m, MemLp (Y m) 2 μ) (m : ℕ) :
    MemLp (harmonicWeightedSum Y m) 2 μ :=
  memLp_finsetSum (range m) (fun i _ => (hLp i).const_mul (harmonicWeight i))

/-- A quadratic bound for harmonic weights and geometric cross-covariance
decay. The recurrence adds one scale at a time. -/
theorem integral_harmonicWeightedSum_sq_le {μ : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hLp : ∀ m, MemLp (Y m) 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ m : ℕ, (∫ x, Y m x ^ 2 ∂μ) ≤ C * ((m : ℝ) + 1))
    (hCross : ∀ i m : ℕ, i < m →
      (∫ x, Y i x * Y m x ∂μ) ≤ C * ((m : ℝ) + 1) * ((2 : ℝ) ^ i / (2 : ℝ) ^ m))
    (m : ℕ) :
    (∫ x, harmonicWeightedSum Y m x ^ 2 ∂μ) ≤ (7 * C) * harmonicWeightSum m := by
  let S := harmonicWeightedSum Y
  let W := harmonicWeight
  have hW (i : ℕ) : 0 ≤ W i := (harmonicWeight_pos i).le
  have hWeight (i : ℕ) : W i * ((i : ℝ) + 1) = 1 := harmonicWeight_mul_succ i
  induction m with
  | zero => simp [harmonicWeightedSum, harmonicWeightSum]
  | succ m ih =>
    have hSm := memLp_harmonicWeightedSum hLp m
    have hS2 : Integrable (fun x => S m x ^ 2) μ :=
      (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).mp hSm
    have hY2 : Integrable (fun x => Y m x ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hLp m).aestronglyMeasurable).mp (hLp m)
    have hSY : Integrable (fun x => S m x * Y m x) μ := hSm.integrable_mul (hLp m)
    have hCrossTerm :
        W m * (∫ x, S m x * Y m x ∂μ) ≤ C * geometricHistory m := by
      have hProd (i : ℕ) : Integrable (fun x => Y i x * Y m x) μ :=
        (hLp i).integrable_mul (hLp m)
      have hIntegrate : (∫ x, S m x * Y m x ∂μ) =
          ∑ i ∈ range m, W i * ∫ x, Y i x * Y m x ∂μ := by
        have hEq (x : Ω) : S m x * Y m x =
            ∑ i ∈ range m, W i * (Y i x * Y m x) := by
          dsimp [S, harmonicWeightedSum, W]
          rw [sum_mul]
          simp only [mul_assoc]
        simp_rw [hEq]
        rw [integral_finsetSum _ (fun i _ => (hProd i).const_mul (W i))]
        simp_rw [integral_const_mul]
      rw [hIntegrate, mul_sum, geometricHistory, mul_sum]
      apply sum_le_sum
      intro i hi
      have hm := hCross i m (mem_range.mp hi)
      calc
        _ ≤ W m * (W i * (C * ((m : ℝ) + 1) * ((2 : ℝ) ^ i / (2 : ℝ) ^ m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (hW i)) (hW m)
        _ = _ := by
          rw [show W m * (W i * (C * ((m : ℝ) + 1) * ((2 : ℝ) ^ i / (2 : ℝ) ^ m))) =
              (W m * ((m : ℝ) + 1)) * (C * (W i * ((2 : ℝ) ^ i / (2 : ℝ) ^ m))) by ring,
            hWeight m, one_mul]
    have hDiagTerm : W m ^ 2 * (∫ x, Y m x ^ 2 ∂μ) ≤ C * W m := by
      calc
        _ ≤ W m ^ 2 * (C * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hDiag m) (sq_nonneg _)
        _ = (W m * ((m : ℝ) + 1)) * (C * W m) := by ring
        _ = _ := by rw [hWeight m, one_mul]
    have hHistory : C * geometricHistory m ≤ C * (3 * W m) :=
      mul_le_mul_of_nonneg_left (geometricHistory_le m) hC
    have hStep :
        (∫ x, S (m + 1) x ^ 2 ∂μ) =
          (∫ x, S m x ^ 2 ∂μ) +
            2 * W m * (∫ x, S m x * Y m x ∂μ) +
            W m ^ 2 * (∫ x, Y m x ^ 2 ∂μ) := by
      have hPoint (x : Ω) : S (m + 1) x ^ 2 =
          S m x ^ 2 + (2 * W m) * (S m x * Y m x) + (W m ^ 2) * (Y m x ^ 2) := by
        rw [show S (m + 1) x = S m x + W m * Y m x from harmonicWeightedSum_succ Y m x]
        ring
      have h₁ := integral_add hS2 (hSY.const_mul (2 * W m))
      have h₂ := integral_add (hS2.add (hSY.const_mul (2 * W m))) (hY2.const_mul (W m ^ 2))
      simp only [Pi.add_apply] at h₁ h₂
      simp_rw [hPoint, h₂, h₁, integral_const_mul]
    change (∫ x, S (m + 1) x ^ 2 ∂μ) ≤ _
    rw [hStep, harmonicWeightSum_succ]
    change (∫ x, S m x ^ 2 ∂μ) +
        2 * W m * (∫ x, S m x * Y m x ∂μ) + W m ^ 2 * (∫ x, Y m x ^ 2 ∂μ) ≤
      (7 * C) * (harmonicWeightSum m + W m)
    have hCrossBound := hCrossTerm.trans hHistory
    linarith only [ih, hCrossBound, hDiagTerm]

end

end SineBetaDLR.RigidityLinearStatistic

end
