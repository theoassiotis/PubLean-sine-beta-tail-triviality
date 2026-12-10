module

public import SineBetaMom.CJGaussianHorizontalUniform
public import SineBetaMom.CJGaussianCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem measurePreserving_cjGaussianHorizontalCoupling_fst {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (cjGaussianPearsonCoupling δ s) (cjGaussianPearsonLaw δ s) :=
  ⟨measurable_fst, (cjGaussianPearsonCoupling_marginals hδ hs).1⟩

theorem measurePreserving_cjGaussianHorizontalCoupling_snd {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (cjGaussianPearsonCoupling δ s) (gaussianReal 0 1) :=
  ⟨measurable_snd, (cjGaussianPearsonCoupling_marginals hδ hs).2⟩

/-- The sharp second-moment domain is explicit: the normalized Pearson
coordinate is L² only when s+δ>1/2. -/
theorem memLp_cjGaussianHorizontalCoupling_fst {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) (hSafe : 1 / 2 < s + δ) :
    MemLp Prod.fst 2 (cjGaussianPearsonCoupling δ s) := by
  have hL2 : MemLp id 2 (cjGaussianPearsonLaw δ s) := by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_cjGaussianPearson_pow hs 2 (by norm_num; linarith))
  exact (measurePreserving_cjGaussianHorizontalCoupling_fst hδ hs).hasLaw.memLp hL2

theorem memLp_cjGaussianHorizontalCoupling_snd {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    MemLp Prod.snd 2 (cjGaussianPearsonCoupling δ s) :=
  (measurePreserving_cjGaussianHorizontalCoupling_snd hδ hs).hasLaw.memLp (memLp_id_gaussianReal 2)

theorem integral_cjGaussianHorizontalCoupling_fst {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ a : ℝ × ℝ, a.1 ∂cjGaussianPearsonCoupling δ s) = 0 := by
  have hMean : (∫ x, x ∂cjGaussianPearsonLaw δ s) = 0 := by
    have h := integral_cjGaussianPearson_pow hs δ 1
    simpa only [pow_one, integral_cjPearson_id, mul_zero] using h
  exact (measurePreserving_cjGaussianHorizontalCoupling_fst hδ hs).hasLaw.integral_eq.trans hMean

theorem integral_cjGaussianHorizontalCoupling_snd {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ a : ℝ × ℝ, a.2 ∂cjGaussianPearsonCoupling δ s) = 0 :=
  (measurePreserving_cjGaussianHorizontalCoupling_snd hδ hs).hasLaw.integral_eq.trans integral_id_gaussianReal

theorem integral_cjGaussianHorizontalCoupling_snd_sq {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂cjGaussianPearsonCoupling δ s) = 1 := by
  have h := integral_map (μ := cjGaussianPearsonCoupling δ s) (φ := Prod.snd)
    (f := fun x : ℝ => x ^ (2 : ℕ)) measurable_snd.aemeasurable (by fun_prop)
  rw [(cjGaussianPearsonCoupling_marginals hδ hs).2] at h
  apply h.symm.trans
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [← variance_of_integral_eq_zero hL.aemeasurable integral_id_gaussianReal,
    variance_fun_id_gaussianReal]
  rfl

/-- The real mean-square coupling error consumed by the finite Doob bound. -/
noncomputable def cjGaussianHorizontalCouplingError (δ s : ℝ) : ℝ :=
  ∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂cjGaussianPearsonCoupling δ s

theorem cjGaussianHorizontalCouplingError_nonneg (δ s : ℝ) :
    0 ≤ cjGaussianHorizontalCouplingError δ s := integral_nonneg fun _ => sq_nonneg _

theorem tendsto_cjGaussianHorizontalCouplingError {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (cjGaussianHorizontalCouplingError δ) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_cjGaussianPearsonCoupling_sq_sub hδ)
  simp only [ENNReal.toReal_zero] at h
  apply h.congr
  intro s
  have hInt := integral_toReal
    (μ := cjGaussianPearsonCoupling δ s)
    (f := fun a : ℝ × ℝ => ENNReal.ofReal ((a.1 - a.2) ^ (2 : ℕ)))
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simpa only [Function.comp_apply, cjGaussianHorizontalCouplingError, ENNReal.toReal_ofReal (sq_nonneg _)] using hInt.symm

/-- A single real-shape cutoff controls all sufficiently high-rank paired
Pearson errors, independently of the finite row length. -/
theorem exists_cjGaussianHorizontalCouplingError_cutoff {δ e : ℝ}
    (hδ : 0 ≤ δ) (he : 0 < e) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → cjGaussianHorizontalCouplingError δ s ≤ e := by
  have h := (tendsto_cjGaussianHorizontalCouplingError hδ).eventually (eventually_lt_nhds he)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 h
  exact ⟨max 1 S₀, le_max_left _ _, fun s hs =>
    (hS₀ s ((le_max_right _ _).trans hs)).le⟩

end SineBetaMom

end
