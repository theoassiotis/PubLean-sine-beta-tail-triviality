module

public import SineBetaMom.CJGaussianPearson

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SineBetaMom

/-- All admissible rescaled integer moments are transported exactly. -/
theorem integral_cjGaussianPearson_pow {s : ℝ} (hs : 0 < s) (δ : ℝ) (k : ℕ) :
    (∫ x, x ^ k ∂cjGaussianPearsonLaw δ s) =
      (Real.sqrt (2 * s)) ^ k * (∫ u, u ^ k ∂cjPearsonLaw (s + δ + 1)) := by
  rw [← map_cjPearsonLaw_gaussianScale hs δ,
    integral_map (by fun_prop : AEMeasurable (fun u : ℝ => Real.sqrt (2 * s) * u) (cjPearsonLaw (s + δ + 1)))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ k)
        ((cjPearsonLaw (s + δ + 1)).map (fun u => Real.sqrt (2 * s) * u)))]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem integrable_cjGaussianPearson_pow {δ s : ℝ} (hs : 0 < s)
    (k : ℕ) (hm : ((k : ℝ) + 1) / 2 < s + δ + 1) :
    Integrable (fun x => x ^ k) (cjGaussianPearsonLaw δ s) := by
  have hm' : 1 / 2 < s + δ + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hU := (integrable_cjPearson_pow hm' k hm).const_mul (Real.sqrt (2 * s) ^ k)
  have hMP := measurePreserving_cjGaussianPearsonScale hs δ
  apply (hMP.integrable_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ k) (cjGaussianPearsonLaw δ s))).mp
  change Integrable (fun u : ℝ => (Real.sqrt (2 * s) * u) ^ k) (cjPearsonLaw (s + δ + 1))
  simpa only [mul_pow] using hU

/-- Exact variance of `sqrt(2*s) U`. -/
theorem integral_cjGaussianPearson_sq {δ s : ℝ} (hs : 0 < s)
    (hm : 1 / 2 < s + δ) :
    (∫ x, x ^ (2 : ℕ) ∂cjGaussianPearsonLaw δ s) = 2 * s / (2 * s + 2 * δ - 1) := by
  rw [integral_cjGaussianPearson_pow hs δ, Real.sq_sqrt (by positivity),
    integral_cjPearson_sq (by linarith)]
  congr 1
  ring

/-- Exact fourth moment of the normalized Pearson coordinate. -/
theorem integral_cjGaussianPearson_four {δ s : ℝ} (hs : 0 < s)
    (hm : 3 / 2 < s + δ) :
    (∫ x, x ^ (4 : ℕ) ∂cjGaussianPearsonLaw δ s) =
      12 * s ^ (2 : ℕ) / ((2 * s + 2 * δ - 1) * (2 * s + 2 * δ - 3)) := by
  rw [integral_cjGaussianPearson_pow hs δ,
    show Real.sqrt (2 * s) ^ (4 : ℕ) = (2 * s) ^ (2 : ℕ) by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)],
    integral_cjPearson_four (by linarith)]
  have hD : 2 * (s + δ + 1) - 3 = 2 * s + 2 * δ - 1 := by ring
  have hD' : 2 * (s + δ + 1) - 5 = 2 * s + 2 * δ - 3 := by ring
  rw [hD, hD']
  ring

/-- Uniform fourth-moment control needs only `s≥3`; δ=0 is included. -/
theorem integral_cjGaussianPearson_four_le {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 3 ≤ s) :
    Integrable (fun x => x ^ (4 : ℕ)) (cjGaussianPearsonLaw δ s) ∧
      (∫ x, x ^ (4 : ℕ) ∂cjGaussianPearsonLaw δ s) ≤ 12 := by
  have hs' : 0 < s := by linarith
  refine ⟨integrable_cjGaussianPearson_pow hs' 4 (by norm_num; linarith), ?_⟩
  rw [integral_cjGaussianPearson_four hs' (by linarith)]
  have hD : 0 < (2 * s + 2 * δ - 1) * (2 * s + 2 * δ - 3) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hD).mpr
  have h₁ : s ≤ 2 * s + 2 * δ - 1 := by linarith
  have h₂ : s ≤ 2 * s + 2 * δ - 3 := by linarith
  have hProd := mul_le_mul h₁ h₂ hs'.le (by linarith : 0 ≤ 2 * s + 2 * δ - 1)
  nlinarith

/-- Second moments converge to the standard Gaussian variance one. -/
theorem tendsto_integral_cjGaussianPearson_sq (δ : ℝ) :
    Tendsto (fun s : ℝ => ∫ x, x ^ (2 : ℕ) ∂cjGaussianPearsonLaw δ s) atTop (𝓝 1) := by
  have hDen : Tendsto (fun s : ℝ => 2 + (2 * δ - 1) / s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_div_atTop (2 * δ - 1))
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div hDen (by norm_num : (2 : ℝ) ≠ 0)
  change Tendsto (fun s : ℝ => 2 / (2 + (2 * δ - 1) / s)) atTop (𝓝 (2 / 2)) at h
  have h' : Tendsto (fun s : ℝ => 2 / (2 + (2 * δ - 1) / s)) atTop (𝓝 1) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (1 / 2 - δ)] with s hs hm
  rw [integral_cjGaussianPearson_sq hs (by linarith)]
  field_simp
  ring

/-- Fourth moments converge to the standard Gaussian fourth moment three. -/
theorem tendsto_integral_cjGaussianPearson_four (δ : ℝ) :
    Tendsto (fun s : ℝ => ∫ x, x ^ (4 : ℕ) ∂cjGaussianPearsonLaw δ s) atTop (𝓝 3) := by
  have hDen (c : ℝ) : Tendsto (fun s : ℝ => 2 + c / s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_div_atTop c)
  have h := (tendsto_const_nhds (x := (12 : ℝ))).div ((hDen (2 * δ - 1)).mul (hDen (2 * δ - 3)))
    (by norm_num : (2 : ℝ) * 2 ≠ 0)
  change Tendsto (fun s : ℝ => 12 / ((2 + (2 * δ - 1) / s) * (2 + (2 * δ - 3) / s)))
    atTop (𝓝 (12 / (2 * 2))) at h
  have h' : Tendsto (fun s : ℝ => 12 / ((2 + (2 * δ - 1) / s) * (2 + (2 * δ - 3) / s)))
      atTop (𝓝 3) := by convert h using 1 <;> norm_num
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (3 / 2 - δ)] with s hs hm
  rw [integral_cjGaussianPearson_four hs (by linarith)]
  field_simp
  ring

end SineBetaMom

end
