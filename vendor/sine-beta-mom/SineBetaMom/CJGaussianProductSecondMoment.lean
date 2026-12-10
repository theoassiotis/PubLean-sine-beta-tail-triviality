module

public import SineBetaMom.CJGaussianProductMartingale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

private theorem abs_integral_mul_le_sqrt_secondMoment {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {a b : E → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, (a x)^2 ∂μ) * Real.sqrt (∫ x, (b x)^2 ∂μ) := by
  have hTwo : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    _ ≤ ∫ x, ‖a x‖ * ‖b x‖ ∂μ := by
      simpa only [Real.norm_eq_abs, norm_mul] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => a x * b x))
    _ ≤ _ := by
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hTwo
        (by simpa using ha) (by simpa using hb)
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

private theorem integral_sq_eq_one_add_centered {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {a : E → ℝ}
    (ha : MemLp a 2 μ) (hMean : (∫ x, a x ∂μ) = 1) :
    (∫ x, (a x)^2 ∂μ) = 1 + ∫ x, (a x - 1)^2 ∂μ := by
  have hI := ha.integrable (by norm_num)
  have hEq : (fun x => (a x - 1)^2) = (fun x => (a x)^2 - 2 * a x + 1) := by
    funext x
    ring
  have hC : Integrable (fun x => (a x)^2 - 2 * a x) μ := ha.integrable_sq.sub (hI.const_mul 2)
  rw [hEq, integral_add hC (integrable_const 1),
    integral_sub ha.integrable_sq (hI.const_mul 2), integral_const_mul, hMean, integral_const]
  simp
  ring

private theorem integral_sq_sub_cross_eq_centered {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {a b : E → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (haMean : (∫ x, a x ∂μ) = 1) (hbMean : (∫ x, b x ∂μ) = 1) :
    (∫ x, (a x)^2 ∂μ) - (∫ x, a x * b x ∂μ) =
      ∫ x, (a x - 1) * (a x - b x) ∂μ := by
  have haI := ha.integrable (by norm_num)
  have hbI := hb.integrable (by norm_num)
  have hCentered := ha.sub (memLp_const (μ := μ) (1 : ℝ))
  have hDiff := ha.sub hb
  have hAB : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have hCd : Integrable (fun x => (a x - 1) * (a x - b x)) μ := hCentered.integrable_mul hDiff
  have hDi : Integrable (fun x => a x - b x) μ := haI.sub hbI
  have hEq : (fun x => (a x)^2 - a x * b x) =
      (fun x => (a x - 1) * (a x - b x) + (a x - b x)) := by
    funext x
    ring
  rw [← integral_sub ha.integrable_sq hAB, hEq, integral_add hCd hDi,
    integral_sub haI hbI, haMean, hbMean, sub_self, add_zero]

private theorem abs_integral_sq_sub_cross_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {a b : E → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (haMean : (∫ x, a x ∂μ) = 1) (hbMean : (∫ x, b x ∂μ) = 1)
    {A e d : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hVar : (∫ x, (a x - 1)^2 ∂μ) ≤ A*d)
    (hErr : (∫ x, (a x - b x)^2 ∂μ) ≤ e*d) :
    |(∫ x, (a x)^2 ∂μ) - (∫ x, a x * b x ∂μ)| ≤ Real.sqrt (A*e)*d := by
  rw [integral_sq_sub_cross_eq_centered ha hb haMean hbMean]
  let v : E → ℝ := fun x => a x - 1
  let q : E → ℝ := fun x => a x - b x
  have hv : MemLp v 2 μ := ha.sub (memLp_const 1)
  have hq : MemLp q 2 μ := ha.sub hb
  refine (abs_integral_mul_le_sqrt_secondMoment hv hq).trans ?_
  calc
    _ ≤ Real.sqrt (A*d) * Real.sqrt (e*d) :=
      mul_le_mul (Real.sqrt_le_sqrt hVar) (Real.sqrt_le_sqrt hErr)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hA d, Real.sqrt_mul he d, Real.sqrt_mul hA e]
      calc
        _ = (Real.sqrt A * Real.sqrt e) * (Real.sqrt d * Real.sqrt d) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hd]

/-- A product bound for finitely many coordinate perturbations. -/
theorem cjGaussian_abs_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (hc : ∀ i ∈ s, 1 ≤ c i)
    (ha : ∀ i ∈ s, |a i| ≤ c i) (hb : ∀ i ∈ s, |b i| ≤ c i) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ (∏ i ∈ s, c i) * ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U := ∏ j ∈ s, a j
    let V := ∏ j ∈ s, b j
    let C := ∏ j ∈ s, c j
    let D := ∑ j ∈ s, |a j - b j|
    have hC : 0 ≤ C := Finset.prod_nonneg fun j hj =>
      zero_le_one.trans (hc j (Finset.mem_insert_of_mem hj))
    have hVa : |V| ≤ C := by
      rw [show V = ∏ j ∈ s, b j from rfl, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcI : 1 ≤ c i := hc i (Finset.mem_insert_self _ _)
    have haI : |a i| ≤ c i := ha i (Finset.mem_insert_self _ _)
    have hUV : |U - V| ≤ C * D := ih
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    change |a i * U - b i * V| ≤ (c i * C) * (|a i - b i| + D)
    rw [show a i * U - b i * V = a i * (U - V) + (a i - b i) * V by ring]
    calc
      _ ≤ |a i * (U - V)| + |(a i - b i) * V| := abs_add_le ..
      _ ≤ c i * (C * D) + |a i - b i| * C := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul haI hUV (abs_nonneg _) (zero_le_one.trans hcI))
          (mul_le_mul_of_nonneg_left hVa (abs_nonneg _))
      _ ≤ c i * (C * D) + (|a i - b i| * C) * c i := by
        exact add_le_add_right (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hC) hcI) _
      _ = _ := by ring

/-- Exact finite-row second moment of the difference of the two products.
The mixed factor is integrated over the shared coordinate law. -/
theorem integral_cjGaussianPairedProduct_sub_sq_eq {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a b : Fin n → E → ℝ} (haM : ∀ j, Measurable (a j)) (hbM : ∀ j, Measurable (b j))
    (ha : ∀ j, MemLp (a j) 2 (μ j)) (hb : ∀ j, MemLp (b j) 2 (μ j)) :
    (∫ x, (cjGaussianPairedProduct a n x - cjGaussianPairedProduct b n x)^2 ∂Measure.pi μ) =
      (∏ j, ∫ v, (a j v)^2 ∂μ j) + (∏ j, ∫ v, (b j v)^2 ∂μ j) -
        2 * (∏ j, ∫ v, a j v * b j v ∂μ j) := by
  let A := cjGaussianPairedProduct a n
  let B := cjGaussianPairedProduct b n
  have hAL := memLp_cjGaussianPairedProduct haM ha n
  have hBL := memLp_cjGaussianPairedProduct hbM hb n
  have hAI : Integrable (fun x => (A x)^2) (Measure.pi μ) := hAL.integrable_sq
  have hBI : Integrable (fun x => (B x)^2) (Measure.pi μ) := hBL.integrable_sq
  have hAB : Integrable (fun x => A x * B x) (Measure.pi μ) := hAL.integrable_mul hBL
  have hSum : Integrable (fun x => (A x)^2 + (B x)^2) (Measure.pi μ) := hAI.add hBI
  have hSpl : (fun x => (A x - B x)^2) =
      (fun x => (A x)^2 + (B x)^2 - 2 * (A x * B x)) := by
    funext x
    ring
  change (∫ x, (A x - B x)^2 ∂Measure.pi μ) = _
  rw [hSpl, integral_sub hSum (hAB.const_mul 2), integral_add hAI hBI, integral_const_mul]
  have hF (g : Fin n → E → ℝ) (x : Fin n → E) : cjGaussianPairedProduct g n x =
      ∏ j : Fin n, g j (x j) := by simp [cjGaussianPairedProduct_eq_full]
  rw [show (fun x => (A x)^2) = (fun x => ∏ j : Fin n, (fun y => (a j y)^2) (x j)) by
    funext x
    change (cjGaussianPairedProduct a n x)^2 = _
    rw [hF, Finset.prod_pow],
    show (fun x => (B x)^2) = (fun x => ∏ j : Fin n, (fun y => (b j y)^2) (x j)) by
      funext x
      change (cjGaussianPairedProduct b n x)^2 = _
      rw [hF, Finset.prod_pow],
    show (fun x => A x * B x) = (fun x => ∏ j : Fin n, (fun y => a j y * b j y) (x j)) by
      funext x
      change cjGaussianPairedProduct a n x * cjGaussianPairedProduct b n x = _
      rw [hF, hF, Finset.prod_mul_distrib]]
  rw [integral_fintype_prod_eq_prod (fun j v => (a j v)^2),
    integral_fintype_prod_eq_prod (fun j v => (b j v)^2),
    integral_fintype_prod_eq_prod (fun j v => a j v * b j v)]

/-- Quantitative terminal L² stability for two coupled rows of independent
mean-one factors. The coordinate pairs may be dependent within each
coordinate, and no sign restriction on the factors is needed. -/
theorem integral_cjGaussianPairedProduct_sub_sq_le {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a b : Fin n → E → ℝ} (haM : ∀ j, Measurable (a j)) (hbM : ∀ j, Measurable (b j))
    (ha : ∀ j, MemLp (a j) 2 (μ j)) (hb : ∀ j, MemLp (b j) 2 (μ j))
    (haMean : ∀ j, (∫ v, a j v ∂μ j) = 1) (hbMean : ∀ j, (∫ v, b j v ∂μ j) = 1)
    (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hVa : ∀ j, (∫ v, (a j v - 1)^2 ∂μ j) ≤ A * d j)
    (hVb : ∀ j, (∫ v, (b j v - 1)^2 ∂μ j) ≤ A * d j)
    (hErr : ∀ j, (∫ v, (a j v - b j v)^2 ∂μ j) ≤ e * d j) :
    (∫ x, (cjGaussianPairedProduct a n x - cjGaussianPairedProduct b n x)^2 ∂Measure.pi μ) ≤
      2 * Real.exp (A * ∑ j, d j) * Real.sqrt (A*e) * ∑ j, d j := by
  let S (j : Fin n) := ∫ v, (a j v)^2 ∂μ j
  let T (j : Fin n) := ∫ v, (b j v)^2 ∂μ j
  let U (j : Fin n) := ∫ v, a j v * b j v ∂μ j
  let c (j : Fin n) := 1 + A*d j
  let D : ℝ := ∑ j, d j
  have hc (j : Fin n) : 1 ≤ c j := le_add_of_nonneg_right (mul_nonneg hA (hd j))
  have hS (j : Fin n) : |S j| ≤ c j := by
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    change (∫ v, (a j v)^2 ∂μ j) ≤ _
    rw [integral_sq_eq_one_add_centered (ha j) (haMean j)]
    exact add_le_add_right (hVa j) _
  have hT (j : Fin n) : |T j| ≤ c j := by
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    change (∫ v, (b j v)^2 ∂μ j) ≤ _
    rw [integral_sq_eq_one_add_centered (hb j) (hbMean j)]
    exact add_le_add_right (hVb j) _
  have hU (j : Fin n) : |U j| ≤ c j := by
    refine (abs_integral_mul_le_sqrt_secondMoment (ha j) (hb j)).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt ((le_abs_self _).trans (hS j)))
      (Real.sqrt_le_sqrt ((le_abs_self _).trans (hT j))) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (zero_le_one.trans (hc j))
  have hDiffS (j : Fin n) : |S j - U j| ≤ Real.sqrt (A*e)*d j :=
    abs_integral_sq_sub_cross_le (ha j) (hb j) (haMean j) (hbMean j) hA he (hd j) (hVa j) (hErr j)
  have hDiffT (j : Fin n) : |T j - U j| ≤ Real.sqrt (A*e)*d j := by
    have hE : (∫ v, (b j v - a j v)^2 ∂μ j) = ∫ v, (a j v - b j v)^2 ∂μ j := by
      congr 1
      funext v
      ring
    have hU' : (∫ v, b j v * a j v ∂μ j) = U j := by simp only [U, mul_comm]
    have h := abs_integral_sq_sub_cross_le (hb j) (ha j) (hbMean j) (haMean j)
      hA he (hd j) (hVb j) (hE ▸ hErr j)
    rwa [hU'] at h
  have hProd : (∏ j, c j) ≤ Real.exp (A*D) := by
    calc
      _ ≤ ∏ j, Real.exp (A*d j) :=
        Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (hc j))
          (fun j _ => by
            change 1 + A*d j ≤ Real.exp (A*d j)
            rw [add_comm]
            exact Real.add_one_le_exp _)
      _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]
  have hBounds (J : Fin n → ℝ) (hJ : ∀ j, |J j| ≤ c j)
      (hDiff : ∀ j, |J j - U j| ≤ Real.sqrt (A*e)*d j) :
      |(∏ j, J j) - (∏ j, U j)| ≤ Real.exp (A*D) * (Real.sqrt (A*e)*D) := by
    refine (cjGaussian_abs_finset_prod_sub_prod_le Finset.univ J U c (fun j _ => hc j)
      (fun j _ => hJ j) (fun j _ => hU j)).trans ?_
    have hSum : (∑ j, |J j - U j|) ≤ Real.sqrt (A*e)*D := by
      change (∑ j, |J j - U j|) ≤ Real.sqrt (A*e) * (∑ j, d j)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hDiff j)
    exact mul_le_mul hProd hSum (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Real.exp_pos _).le
  rw [integral_cjGaussianPairedProduct_sub_sq_eq haM hbM ha hb]
  change (∏ j, S j) + (∏ j, T j) - 2*(∏ j, U j) ≤ 2*Real.exp (A*D)*Real.sqrt (A*e)*D
  have hBS := (le_abs_self _).trans (hBounds S hS hDiffS)
  have hBT := (le_abs_self _).trans (hBounds T hT hDiffT)
  linarith

/-- An upper bound for the terminal second moment of one mean-one row. -/
theorem integral_cjGaussianPairedProduct_sq_le {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a : Fin n → E → ℝ} (ha : ∀ j, MemLp (a j) 2 (μ j))
    (haMean : ∀ j, (∫ v, a j v ∂μ j) = 1)
    (d : Fin n → ℝ) {A : ℝ}
    (hVar : ∀ j, (∫ v, (a j v - 1)^2 ∂μ j) ≤ A * d j) :
    (∫ x, (cjGaussianPairedProduct a n x)^2 ∂Measure.pi μ) ≤
      Real.exp (A * ∑ j, d j) := by
  have hSq : (fun x => (cjGaussianPairedProduct a n x)^2) =
      (fun x => ∏ j : Fin n, (fun v => (a j v)^2) (x j)) := by
    funext x
    simp [cjGaussianPairedProduct_eq_full, Finset.prod_pow]
  rw [hSq, integral_fintype_prod_eq_prod (fun j v => (a j v)^2)]
  calc
    _ ≤ ∏ j, Real.exp (A*d j) := by
      apply Finset.prod_le_prod₀
      · exact fun _ _ => integral_nonneg fun _ => sq_nonneg _
      · intro j _
        rw [integral_sq_eq_one_add_centered (ha j) (haMean j)]
        have h := add_le_add_right (hVar j) (1 : ℝ)
        exact h.trans (by simpa only [add_comm] using Real.add_one_le_exp (A*d j))
    _ = _ := by rw [Finset.mul_sum, Real.exp_sum]


end SineBetaMom

end
