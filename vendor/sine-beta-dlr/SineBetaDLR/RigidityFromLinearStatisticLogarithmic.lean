module

public import SineBetaDLR.RigidityFromLinearStatisticHarmonic
public import SineBetaDLR.RigidityFromLinearStatisticPlateauBounds

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

open RigidityLinearStatistic

private def dyadicRadius (R : ℝ) (i : ℕ) : ℝ := R * (2 : ℝ) ^ i

private theorem dyadicRadius_pos {R : ℝ} (hR : 0 < R) (i : ℕ) : 0 < dyadicRadius R i := by
  unfold dyadicRadius
  positivity

private theorem dyadicRadius_mono {R : ℝ} (hR : 0 ≤ R) : Monotone (dyadicRadius R) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hR

private theorem dyadicRadius_separated {R : ℝ} (hR : 0 ≤ R) {i j : ℕ} (hij : i < j) :
    2 * dyadicRadius R i ≤ dyadicRadius R j := by
  have h := dyadicRadius_mono hR (Nat.succ_le_of_lt hij)
  rw [show dyadicRadius R i.succ = 2 * dyadicRadius R i by
    unfold dyadicRadius
    rw [pow_succ]
    ring] at h
  exact h

private theorem log_dyadicRadius_le {R : ℝ} (hR : 0 < R) (i : ℕ) :
    Real.log (2 + 4 * dyadicRadius R i) ≤
      (Real.log (2 + 4 * R) + Real.log 2) * ((i : ℝ) + 1) := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hlog₁ : 0 ≤ Real.log (2 + 4 * R) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ Real.log ((2 + 4 * R) * (2 : ℝ) ^ i) := by
      apply Real.log_le_log
      · positivity [dyadicRadius_pos hR i]
      · unfold dyadicRadius
        nlinarith
    _ = Real.log (2 + 4 * R) + (i : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ _ := by
      nlinarith [mul_nonneg hi hlog₁]

/-- Logarithmic interval variance implies rigidity for a stationary
unit-intensity process. Radius averaging gives geometric decay between
distinct dyadic scales, and harmonic weights suppress the remaining
logarithmic growth. -/
theorem numberRigid_of_logarithmicCountDiscrepancy {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (hV₀ : LogarithmicCountDiscrepancy P) :
    NumberRigid P := by
  obtain ⟨C, hC, hV⟩ := hV₀
  apply numberRigid_of_centeredLinearStatistics
  intro R hR
  let μ := (P : Measure Configuration)
  let r := dyadicRadius R
  let L := Real.log (2 + 4 * R) + Real.log 2
  let K := 4 * C * L
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : ∀ i, 0 < r i := dyadicRadius_pos hR
  let Y := fun i => rigidityPlateauDiscrepancy (r i)
  have hMem (i : ℕ) : MemLp (Y i) 2 μ := by
    apply memLp_rigidityPlateauDiscrepancy (hr i)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV _ _ (by linarith [hr i]))
  have hDiag (m : ℕ) : (∫ γ, Y m γ ^ 2 ∂μ) ≤ K * ((m : ℝ) + 1) := by
    calc
      _ ≤ C * Real.log (2 + 4 * r m) :=
        integral_rigidityPlateauDiscrepancy_sq_le hS hI hC hV (hr m)
      _ ≤ C * (L * ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (log_dyadicRadius_le hR m) hC
      _ ≤ _ := by
        have h₀ : 0 ≤ C * (L * ((m : ℝ) + 1)) := by positivity
        dsimp only [K]
        nlinarith
  have hCross (i m : ℕ) (him : i < m) :
      (∫ γ, Y i γ * Y m γ ∂μ) ≤ K * ((m : ℝ) + 1) * ((2 : ℝ) ^ i / (2 : ℝ) ^ m) := by
    have hLog : Real.log (2 + 3 * r m) ≤ L * ((m : ℝ) + 1) :=
      (Real.log_le_log (by linarith [hr m]) (by linarith [hr m])).trans
        (log_dyadicRadius_le hR m)
    have hRatio : 4 * r i / r m = 4 * ((2 : ℝ) ^ i / (2 : ℝ) ^ m) := by
      dsimp [r, dyadicRadius]
      field_simp [hR.ne']
    calc
      _ ≤ (4 * r i / r m) * (C * Real.log (2 + 3 * r m)) :=
        integral_rigidityPlateauDiscrepancy_mul_le hS hI hC hV (hr i) (hr m)
          (dyadicRadius_separated hR.le him)
      _ ≤ (4 * r i / r m) * (C * (L * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog hC) (by positivity [hr i, hr m])
      _ = _ := by
        rw [hRatio]
        dsimp only [K]
        ring
  let test := fun (n : ℕ) x =>
    harmonicWeightedSum (fun i => rigidityPlateau (r i)) (n + 1) x / harmonicWeightSum (n + 1)
  let center := fun n : ℕ => (∑ i ∈ range (n + 1), harmonicWeight i * rigidityPlateauCenter (r i)) /
    harmonicWeightSum (n + 1)
  have hH (n : ℕ) : 0 < harmonicWeightSum (n + 1) := harmonicWeightSum_pos (Nat.succ_pos _)
  have hTestContinuous (n : ℕ) : Continuous (test n) := by
    unfold test harmonicWeightedSum
    exact (continuous_finsetSum _ (fun i _ => continuous_const.mul
      (continuous_rigidityPlateau (r i)))).div_const _
  have hTestCompact (n : ℕ) : HasCompactSupport (test n) := by
    apply HasCompactSupport.intro
      (isCompact_Icc (a := -(2 * r (n + 1))) (b := 2 * r (n + 1)))
    intro x hx
    have hxNorm : 2 * r (n + 1) ≤ |x| := by
      by_contra! hh
      exact hx (abs_le.mp hh.le)
    unfold test harmonicWeightedSum
    rw [sum_eq_zero (fun i hi => by
      have hri := dyadicRadius_mono hR.le (Nat.le_of_lt (mem_range.mp hi))
      change harmonicWeight i * rigidityPlateau (r i) x = 0
      rw [rigidityPlateau_eq_zero ((by linarith : 2 * r i ≤ 2 * r (n + 1)).trans hxNorm), mul_zero]),
      zero_div]
  have hTestOne (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-R) R) : test n x = 1 := by
    have hxNorm : |x| ≤ R := abs_le.mpr hx
    have hRle (i : ℕ) : R ≤ r i := by
      unfold r dyadicRadius
      nth_rw 1 [← mul_one R]
      exact mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hR.le
    unfold test harmonicWeightedSum
    simp_rw [show ∀ i, rigidityPlateau (r i) x = 1 from
      fun i => rigidityPlateau_eq_one (hr i) (hxNorm.trans (hRle i)), mul_one]
    exact div_self (hH n).ne'
  have hStatistic (n : ℕ) (γ : Configuration) :
      (∫ x, test n x ∂γ.measure) - center n =
        harmonicWeightedSum Y (n + 1) γ / harmonicWeightSum (n + 1) := by
    have hInt (i : ℕ) : Integrable (rigidityPlateau (r i)) γ.measure :=
      (continuous_rigidityPlateau _).integrable_of_hasCompactSupport (hasCompactSupport_rigidityPlateau _)
    unfold test center harmonicWeightedSum
    rw [integral_div, integral_finsetSum _ (fun i _ => (hInt i).const_mul (harmonicWeight i))]
    simp_rw [integral_const_mul, ← sub_div, ← sum_sub_distrib, ← mul_sub,
      integral_rigidityPlateau_sub_center]
    rfl
  refine ⟨test, center, hTestContinuous, hTestCompact, hTestOne, ?_⟩
  have hScaled (n : ℕ) :
      (∫⁻ γ, ENNReal.ofReal (((∫ x, test n x ∂γ.measure) - center n) ^ 2) ∂μ) ≤
        ENNReal.ofReal ((7 * K) / harmonicWeightSum (n + 1)) := by
    let S := harmonicWeightedSum Y (n + 1)
    have hSMem : MemLp S 2 μ := memLp_harmonicWeightedSum hMem _
    have hSInt : Integrable (fun γ => S γ ^ 2) μ :=
      (memLp_two_iff_integrable_sq hSMem.aestronglyMeasurable).mp hSMem
    have hNDiv : Integrable (fun γ => S γ ^ 2 / harmonicWeightSum (n + 1) ^ 2) μ :=
      hSInt.div_const _
    simp_rw [hStatistic, div_pow]
    rw [← ofReal_integral_eq_lintegral_ofReal hNDiv
      (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)), integral_div]
    apply ENNReal.ofReal_le_ofReal
    have hSq : (∫ γ, S γ ^ 2 ∂μ) ≤ (7 * K) * harmonicWeightSum (n + 1) :=
      integral_harmonicWeightedSum_sq_le hMem hK hDiag hCross _
    apply (div_le_div_of_nonneg_right hSq (sq_nonneg _)).trans_eq
    field_simp [(hH n).ne']
  have hHlim : Tendsto (fun n : ℕ => harmonicWeightSum (n + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_harmonicWeightSum
  have hSmall : Tendsto (fun n : ℕ => ENNReal.ofReal ((7 * K) / harmonicWeightSum (n + 1)))
      atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp (hHlim.const_div_atTop (7 * K))
    change Tendsto (fun n : ℕ => ENNReal.ofReal ((7 * K) / harmonicWeightSum (n + 1)))
      atTop (𝓝 (ENNReal.ofReal (0 : ℝ))) at ht
    rwa [ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
    (Eventually.of_forall (fun _ => zero_le)) (Eventually.of_forall hScaled)

end

end SineBetaDLR

end
