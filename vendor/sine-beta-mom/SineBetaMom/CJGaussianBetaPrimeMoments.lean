module

public import SineBetaMom.CJGaussianBetaPrimeDensity
public import SineBetaMom.CJDiffusionStepMoments
import SineBetaMom.CJHyperbolicCoefficientTerminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaMom

theorem integrable_cjGaussianBetaPrime_pow {s δ : ℝ} (hs : 4 < s) (hδ : 0 ≤ δ)
    {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun z : ℝ => z^k) (cjGaussianBetaPrimeLaw s δ) := by
  have hs₀ : 0 < s := by linarith
  rw [← map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale hs₀ δ]
  apply (integrable_map_measure (by fun_prop) (measurable_cjGaussianBetaPrimeScale s).aemeasurable).2
  change Integrable (fun y => (Real.sqrt (s/2) * (y-1))^k) _
  simp_rw [mul_pow]
  apply Integrable.const_mul
  rw [show (fun y : ℝ => (y - 1)^k) =
    fun y => ∑ j ∈ Finset.range (k+1), ((-1:ℝ) ^ (k-j) * (k.choose j : ℝ)) * y^j by
      funext y
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring]
  apply integrable_finsetSum
  intro j hj
  have hj₄ : (j:ℝ) ≤ 4 := by exact_mod_cast (show j≤4 by
    have := Finset.mem_range.mp hj
    omega)
  exact (integrable_cjBetaPrime_pow hs₀ (by linarith) j (by linarith)).const_mul _

private theorem integral_cjGaussianBetaPrime_pow_eq_vertical
    {s δ : ℝ} (hs : 4 < s) (hδ : 0 ≤ δ) (k : ℕ) :
    ∫ z : ℝ, z^k ∂cjGaussianBetaPrimeLaw s δ =
      (Real.sqrt (s/2))^k * ∫ p, (p.1-1)^k ∂cjDiffusionStepLaw s (2*δ) := by
  have hs₀ : 0<s := by linarith
  have hP : IsProbabilityMeasure (cjPearsonLaw (s+(2*δ)/2+1)) :=
    cjPearsonLaw_isProbabilityMeasure (by linarith)
  rw [← map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale hs₀ δ,
    integral_map (measurable_cjGaussianBetaPrimeScale s).aemeasurable (by fun_prop)]
  simp only [cjGaussianBetaPrimeScale, mul_pow, integral_const_mul]
  have h := integral_prod_mul (μ := cjBetaPrimeLaw s (s+2*δ+1))
    (ν := cjPearsonLaw (s+(2*δ)/2+1)) (fun y : ℝ => (y-1)^k) (fun _ => (1:ℝ))
  simpa only [cjDiffusionStepLaw, mul_one, integral_const, probReal_univ, smul_eq_mul] using
    congrArg ((Real.sqrt (s/2))^k * ·) h.symm

theorem integral_cjGaussianBetaPrime_id {s δ : ℝ} (hs : 4 < s) (hδ : 0 ≤ δ) :
    ∫ z, z ∂cjGaussianBetaPrimeLaw s δ =
      Real.sqrt (s/2) * (-(2*δ)/(s+2*δ)) := by
  simpa only [pow_one, integral_cjDiffusionStep_vertical hs (by positivity : 0 ≤ 2*δ)]
    using integral_cjGaussianBetaPrime_pow_eq_vertical hs hδ 1

theorem integral_cjGaussianBetaPrime_sq {s δ : ℝ} (hs : 4 < s) (hδ : 0 ≤ δ) :
    let d := 2*δ
    ∫ z, z^(2:ℕ) ∂cjGaussianBetaPrimeLaw s δ =
      (s/2) * ((d^2-d+2*s)/((s+d)*(s+d-1))) := by
  intro d
  rw [integral_cjGaussianBetaPrime_pow_eq_vertical hs hδ 2, Real.sq_sqrt (by linarith),
    integral_cjDiffusionStep_vertical_sq hs (by positivity)]

theorem integral_cjGaussianBetaPrime_four {s δ : ℝ} (hs : 4 < s) (hδ : 0 ≤ δ) :
    let d := 2*δ
    ∫ z, z^(4:ℕ) ∂cjGaussianBetaPrimeLaw s δ =
      (s/2)^2 * ((12*s^2+(12*d^2-60*d+84)*s+d^4-6*d^3+11*d^2-6*d)/
        ((s+d)*(s+d-1)*(s+d-2)*(s+d-3))) := by
  intro d
  have ha : (Real.sqrt (s/2))^(4:ℕ) = (s/2)^2 := by
    change (Real.sqrt (s/2))^(2*2:ℕ) = _
    rw [pow_mul, Real.sq_sqrt (by linarith)]
  rw [integral_cjGaussianBetaPrime_pow_eq_vertical hs hδ 4, ha,
    integral_cjDiffusionStep_vertical_four hs (by positivity)]

theorem tendsto_integral_cjGaussianBetaPrime_id {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => ∫ z, z ∂cjGaussianBetaPrimeLaw s δ) atTop (𝓝 0) := by
  let d := 2*δ
  have hAs : Tendsto (fun s : ℝ => Real.sqrt (s/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).2 tendsto_id)
  have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hAs
  have hT : Tendsto (fun s : ℝ => 2*(1+d*s⁻¹)) atTop (𝓝 2) := by
    simpa only [mul_zero, add_zero, mul_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul d)).const_mul 2
  have h := (hInv.const_mul (-d)).div hT (by norm_num)
  rw [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (4:ℝ)] with s hs
  rw [integral_cjGaussianBetaPrime_id hs hδ]
  have ha : 0 < Real.sqrt (s/2) := Real.sqrt_pos_of_pos (by linarith)
  have hs₀ : 0<s := by linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hD : 2*(1+d*s⁻¹) ≠ 0 := by positivity
  simp only [Function.comp_apply, Pi.div_apply]
  change -d * (Real.sqrt (s/2))⁻¹ / (2*(1+d*s⁻¹)) =
    Real.sqrt (s/2) * (-d/(s+d))
  field_simp [ha.ne', hs₀.ne', hD, show s+d ≠ 0 by positivity]
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ s/2)]

theorem tendsto_integral_cjGaussianBetaPrime_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => ∫ z, z^(2:ℕ) ∂cjGaussianBetaPrimeLaw s δ) atTop (𝓝 1) := by
  let d := 2*δ
  let J (t : ℝ) := ((d^2-d)*t+2)/(2*(1+d*t)*(1+(d-1)*t))
  have hJ : ContinuousAt J 0 := by dsimp only [J]; fun_prop (disch := norm_num)
  have hT := hJ.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [show J 0 = 1 by norm_num [J]] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (4:ℝ)] with s hs
  rw [integral_cjGaussianBetaPrime_sq hs hδ]
  have hs₀ : s ≠ 0 := by linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have h₁ : s + d ≠ 0 := by linarith
  have h₂ : s + d - 1 ≠ 0 := by linarith
  have h₁' : 1+d*s⁻¹ ≠ 0 := by
    rw [show 1+d*s⁻¹ = (s+d)/s by field_simp]
    exact div_ne_zero h₁ hs₀
  have h₂' : 1+(d-1)*s⁻¹ ≠ 0 := by
    rw [show 1+(d-1)*s⁻¹ = (s+d-1)/s by field_simp; ring]
    exact div_ne_zero h₂ hs₀
  dsimp only [Function.comp_apply, J]
  field_simp [hs₀, h₁, h₂, h₁', h₂']
  ring

theorem tendsto_integral_cjGaussianBetaPrime_four {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => ∫ z, z^(4:ℕ) ∂cjGaussianBetaPrimeLaw s δ) atTop (𝓝 3) := by
  let d := 2*δ
  let J (t : ℝ) :=
    (12+(12*d^2-60*d+84)*t+(d^4-6*d^3+11*d^2-6*d)*t^2)/
      (4*(1+d*t)*(1+(d-1)*t)*(1+(d-2)*t)*(1+(d-3)*t))
  have hJ : ContinuousAt J 0 := by dsimp only [J]; fun_prop (disch := norm_num)
  have hT := hJ.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [show J 0 = 3 by norm_num [J]] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (4:ℝ)] with s hs
  rw [integral_cjGaussianBetaPrime_four hs hδ]
  have hs₀ : s ≠ 0 := by linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hden (j : ℝ) (hj : j ≤ 3) : s + d - j ≠ 0 := by linarith
  have hadd (j : ℝ) (hj : j ≤ 3) : 1+(d-j)*s⁻¹ ≠ 0 := by
    rw [show 1+(d-j)*s⁻¹ = (s+d-j)/s by field_simp; ring]
    exact div_ne_zero (hden j hj) hs₀
  have h₀ : s+d ≠ 0 := by linarith
  have h₀' : 1+d*s⁻¹ ≠ 0 := by simpa only [sub_zero] using hadd 0 (by norm_num)
  dsimp only [Function.comp_apply, J]
  field_simp [hs₀, h₀, h₀', hden 1 (by norm_num), hden 2 (by norm_num), hden 3 (by norm_num),
    hadd 1 (by norm_num), hadd 2 (by norm_num), hadd 3 (by norm_num)]
  ring

end SineBetaMom

end
