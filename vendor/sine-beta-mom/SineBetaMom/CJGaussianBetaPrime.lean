module

public import SineBetaMom.CJGaussianBetaPrimeNormalizer
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

private noncomputable def cjGaussianBetaPrimeOffset (z s : ℝ) : ℝ :=
  z / Real.sqrt (s/2)

private theorem tendsto_cjGaussianBetaPrimeOffset (z : ℝ) :
    Tendsto (cjGaussianBetaPrimeOffset z) atTop (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 2)).2 tendsto_id
  have ha := Real.tendsto_sqrt_atTop.comp hs
  have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ha
  have hT := hInv.const_mul z
  rw [mul_zero] at hT
  refine hT.congr fun s => ?_
  change z * (Real.sqrt (s/2))⁻¹ = z / Real.sqrt (s/2)
  exact (div_eq_mul_inv _ _).symm

private theorem tendsto_cjGaussianBetaPrimePower (z : ℝ) :
    let h := cjGaussianBetaPrimeOffset z
    Tendsto (fun s : ℝ => (1 - (h s / (2 + h s))^2)^s) atTop
      (𝓝 (Real.exp (-(z^2)/2))) := by
  intro h
  by_cases hz : z = 0
  · subst z
    simp [h, cjGaussianBetaPrimeOffset]
  let q (s : ℝ) := (h s / (2+h s))^2
  have hh : Tendsto h atTop (𝓝 0) := tendsto_cjGaussianBetaPrimeOffset z
  have hhGt : ∀ᶠ s in atTop, -1 < h s := hh.eventually_const_lt (by norm_num)
  have hDen : Tendsto (fun s => 2 + h s) atTop (𝓝 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2:ℝ))).add hh
  have hq : Tendsto q atTop (𝓝 0) := by
    have hT := (hh.div hDen (by norm_num)).pow 2
    rw [zero_div, zero_pow two_ne_zero] at hT
    exact hT.congr fun _ => rfl
  have hqPos : ∀ᶠ s in atTop, 0 < q s := by
    filter_upwards [eventually_gt_atTop (0:ℝ), hhGt] with s hs hs'
    have ha : 0 < Real.sqrt (s/2) := Real.sqrt_pos_of_pos (by positivity)
    have hNZ : h s ≠ 0 := div_ne_zero hz ha.ne'
    exact sq_pos_of_ne_zero (div_ne_zero hNZ (by linarith : (2 + h s) ≠ 0))
  have hqLt : ∀ᶠ s in atTop, q s < 1 := hq.eventually_lt_const zero_lt_one
  have hqRight : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hq, hqPos⟩
  have hSq : Tendsto (fun s => s * q s) atTop (𝓝 (z^2/2)) := by
    have hT := (tendsto_const_nhds (x := 2*z^2)).div (hDen.pow 2) (by norm_num)
    have hRe : (2 * z^2) / (2:ℝ)^2 = z^2/2 := by ring
    rw [hRe] at hT
    refine hT.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), hhGt] with s hs hs'
    have hSq' : (h s)^2 = 2*z^2/s := by
      dsimp only [h, cjGaussianBetaPrimeOffset]
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ s/2)]
      ring
    have hDen' : 2 + h s ≠ 0 := by linarith
    change (2*z^2)/(2+h s)^2 = s * q s
    dsimp only [q]
    rw [div_pow, hSq']
    field_simp [hs.ne', hDen']
  have hLin : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := (hasDerivAt_id (0:ℝ)).const_sub 1
  have hDer : HasDerivAt (fun t : ℝ => Real.log (1-t)) (-1) 0 := by
    change HasDerivAt (Real.log ∘ (fun t : ℝ => 1-t)) (-1) 0
    simpa only [sub_zero, inv_one, one_mul] using
      (Real.hasDerivAt_log (show (1-(0:ℝ)) ≠ 0 by norm_num)).comp (0:ℝ) hLin
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ * Real.log (1-t)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa only [zero_add, sub_zero, Real.log_one, smul_eq_mul] using hDer.tendsto_slope_zero_right
  have hLog := hSq.mul (hSlope.comp hqRight)
  rw [show z^2/2 * (-1) = -(z^2)/2 by ring] at hLog
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hLog
  refine hExp.congr' ?_
  filter_upwards [hqPos, hqLt] with s hs hsm
  rw [show (h s/(2+h s))^2 = q s from rfl, Real.rpow_def_of_pos (sub_pos.mpr hsm)]
  simp only [Function.comp_apply]
  congr 1
  field_simp [hs.ne']

private theorem cjGaussianBetaPrimeDensity_eq_zero_mul
    (s δ z : ℝ) (hh : -1 < cjGaussianBetaPrimeOffset z s) :
    let h := cjGaussianBetaPrimeOffset z s
    cjGaussianBetaPrimeDensity s δ z = cjGaussianBetaPrimeDensity s δ 0 *
      (1 - (h/(2+h))^2)^s * (1+h)⁻¹ * (1+h/2)^(-(2*δ+1)) := by
  intro h
  let b := 1+h/2
  have hy : 0 < 1+h := by linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  have h₂ : 2+h ≠ 0 := by linarith
  have hγ : 1 - (h/(2+h))^2 = (1+h)/b^2 := by
    dsimp only [b]
    have hden : 1 + h/2 ≠ 0 := hb.ne'
    field_simp [h₂, hden]
    ring
  have hp : (1 - (h/(2+h))^2)^s = (1+h)^s * b^(-2*s) := by
    rw [hγ, Real.div_rpow hy.le (sq_nonneg b), ← Real.rpow_natCast b 2,
      ← Real.rpow_mul hb.le, div_eq_mul_inv, show -2*s = -(2*s) by ring, Real.rpow_neg hb.le]
    norm_num
  have hd : cjGaussianBetaPrimeDensity s δ z =
      (Real.sqrt (s/2))⁻¹ * cjBetaPrimeDensity s (s+2*δ+1) (1+h) := ite_eq_left hy
  have hd0 : cjGaussianBetaPrimeDensity s δ 0 =
      (Real.sqrt (s/2))⁻¹ * cjBetaPrimeDensity s (s+2*δ+1) 1 := by
    simp [cjGaussianBetaPrimeDensity]
  rw [hd, hd0, hp]
  unfold cjBetaPrimeDensity
  rw [Real.one_rpow, (show (1:ℝ)+1=2 by norm_num), mul_one,
    show 1+(1+h) = 2*b by dsimp only [b]; ring,
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb.le,
    sub_eq_add_neg s 1, Real.rpow_add hy, Real.rpow_neg_one,
    show -(s+(s+2*δ+1)) = -2*s + (-(2*δ+1)) by ring, Real.rpow_add hb]
  ring

/-- The centered and scaled real-tilt Beta-prime densities converge at
every real point to the standard Gaussian density. -/
theorem tendsto_cjGaussianBetaPrimeDensity {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    Tendsto (fun s : ℝ => cjGaussianBetaPrimeDensity s δ z) atTop
      (𝓝 (gaussianPDFReal 0 1 z)) := by
  let h := cjGaussianBetaPrimeOffset z
  have hh : Tendsto h atTop (𝓝 0) := tendsto_cjGaussianBetaPrimeOffset z
  have hA : Tendsto (fun s => (1+h s)⁻¹) atTop (𝓝 1) := by
    have hA' := ((tendsto_const_nhds (x := (1:ℝ))).add hh).inv₀ (by norm_num)
    simpa only [add_zero, inv_one] using hA'
  have hB₀ : Tendsto (fun s => 1+h s/2) atTop (𝓝 1) := by
    simpa only [zero_div, add_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).add (hh.div_const 2))
  have hB : Tendsto (fun s => (1+h s/2)^(-(2*δ+1))) atTop (𝓝 1) := by
    have hb := (Real.continuousAt_rpow_const 1 (-(2*δ+1)) (.inl one_ne_zero)).tendsto.comp hB₀
    rw [Real.one_rpow] at hb
    exact hb.congr fun _ => rfl
  have hPower := tendsto_cjGaussianBetaPrimePower z
  have hT := (((tendsto_cjGaussianBetaPrimeDensity_zero hδ).mul hPower).mul hA).mul hB
  have hGauss : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z^2)/2) * 1 * 1 =
      gaussianPDFReal 0 1 z := by simp [gaussianPDFReal]
  rw [hGauss] at hT
  refine hT.congr' ?_
  filter_upwards [hh.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with s hs
  exact (cjGaussianBetaPrimeDensity_eq_zero_mul s δ z hs).symm

end SineBetaMom

end
