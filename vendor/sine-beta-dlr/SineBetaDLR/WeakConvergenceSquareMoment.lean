module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Symmetric continuous clipping, including its two endpoints. -/
def continuousClip (K t : ℝ) : ℝ := max (-K) (min t K)

theorem continuous_continuousClip (K : ℝ) : Continuous (continuousClip K) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem norm_continuousClip_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : ‖continuousClip K t‖ ≤ K := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

/-- A square moment controls the clipping error, with no tail measurability
or hidden integrability convention. -/
theorem continuousClip_error_le {K : ℝ} (hK : 0 < K) (t : ℝ) :
    ‖t - continuousClip K t‖ ≤ t ^ 2 / K := by
  by_cases hlo : -K ≤ t
  · by_cases hhi : t ≤ K
    · rw [continuousClip, min_eq_left hhi, max_eq_right hlo, sub_self, norm_zero]
      exact div_nonneg (sq_nonneg _) hK.le
    · have hhi' : K ≤ t := (not_le.mp hhi).le
      rw [continuousClip, min_eq_right hhi', max_eq_right (by linarith : -K ≤ K),
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhi')]
      apply (le_div_iff₀ hK).mpr
      nlinarith [sq_nonneg (t - K)]
  · have hlo' : t ≤ -K := (not_le.mp hlo).le
    rw [continuousClip, min_eq_left (by linarith : t ≤ K), max_eq_left hlo',
      Real.norm_eq_abs, abs_of_nonpos (by linarith : t - -K ≤ 0)]
    apply (le_div_iff₀ hK).mpr
    nlinarith [sq_nonneg (t + K)]

theorem integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  apply (hsq.add (integrable_const (1 : ℝ))).mono' hf
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  change |f x| ≤ f x ^ 2 + 1
  have hsqabs : |f x| ^ 2 = f x ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|f x| - 1 / 2)]

theorem integrable_continuousClip {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun x => continuousClip K (f x)) μ :=
  Integrable.of_bound ((continuous_continuousClip K).comp_aestronglyMeasurable hf) K
    (ae_of_all _ (fun x => norm_continuousClip_le hK (f x)))

theorem norm_integral_sub_clipped_le_square_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun x => f x ^ 2) μ)
    {K : ℝ} (hK : 0 < K) :
    ‖(∫ x, f x ∂μ) - ∫ x, continuousClip K (f x) ∂μ‖ ≤ (∫ x, f x ^ 2 ∂μ) / K := by
  have hfi := integrable_of_integrable_sq hf hsq
  have hci := integrable_continuousClip hf hK.le
  rw [← integral_sub hfi hci]
  calc
    _ ≤ ∫ x, f x ^ 2 / K ∂μ :=
      norm_integral_le_of_norm_le (hsq.div_const K)
        (ae_of_all _ (fun x => continuousClip_error_le hK (f x)))
    _ = _ := by simp_rw [div_eq_mul_inv]; rw [integral_mul_const]

/-- Weak convergence on the exact bounded continuous real-test interface,
extended to a continuous test with a uniform square-moment bound. All square
integrability premises are explicit. -/
theorem tendsto_integral_of_bounded_continuous_measurable_tests_square_moment
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Measurable g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) (hfmeas : Measurable f) {C : ℝ}
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (hlimit : Integrable (fun x => f x ^ 2) μ) :
    Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hC : 0 ≤ C := (integral_nonneg (fun x => sq_nonneg (f x))).trans (hbound 0)
  let M : ℝ := ∫ x, f x ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun x => sq_nonneg (f x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : ℝ := 4 * (C + M + 1) / ε
  have hK : 0 < K := div_pos (by positivity) hε
  have hsmall : C / K + M / K < ε / 2 := by
    rw [← add_div]
    apply (div_lt_iff₀ hK).mpr
    have heq : K * ε = 4 * (C + M + 1) := div_mul_cancel₀ _ hε.ne'
    nlinarith
  have hclipCont : Continuous (fun x => continuousClip K (f x)) :=
    (continuous_continuousClip K).comp hf
  have hclipBound : Bornology.IsBounded (range (fun x => continuousClip K (f x))) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨K, ?_⟩
    rintro y ⟨x, rfl⟩
    exact norm_continuousClip_le hK.le (f x)
  have hclip := Metric.tendsto_nhds.mp (hweak _ hclipCont ((continuous_continuousClip K).measurable.comp hfmeas) hclipBound) (ε / 2) (by positivity)
  filter_upwards [hclip] with n hn
  have hfirst : dist (∫ x, f x ∂μn n) (∫ x, continuousClip K (f x) ∂μn n) ≤ C / K := by
    exact (norm_integral_sub_clipped_le_square_moment hfmeas.aestronglyMeasurable (hsq n) hK).trans
      (div_le_div_of_nonneg_right (hbound n) hK.le)
  have hlast : dist (∫ x, continuousClip K (f x) ∂μ) (∫ x, f x ∂μ) ≤ M / K := by
    simpa only [dist_comm, dist_eq_norm] using
      norm_integral_sub_clipped_le_square_moment hfmeas.aestronglyMeasurable hlimit hK
  have htri1 := dist_triangle (∫ x, f x ∂μn n) (∫ x, continuousClip K (f x) ∂μn n) (∫ x, f x ∂μ)
  have htri2 := dist_triangle (∫ x, continuousClip K (f x) ∂μn n)
    (∫ x, continuousClip K (f x) ∂μ) (∫ x, f x ∂μ)
  nlinarith

/-- Borel-space specialization with measurability supplied by continuity. -/
theorem tendsto_integral_of_weak_convergence_square_moment
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) {C : ℝ}
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (hlimit : Integrable (fun x => f x ^ 2) μ) :
    Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_bounded_continuous_measurable_tests_square_moment μn μ
    (fun g hg _ hb => hweak g hg hb) f hf hf.measurable hsq hbound hlimit

/-- Bounded continuous truncations of `f²` transfer the moment bound to the
limit law. No integrability assumption on the limit is required. -/
theorem integrable_sq_and_moment_le_of_weak_square_moment
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Measurable g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) (hfmeas : Measurable f) {C : ℝ}
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg (fun x => sq_nonneg (f x))).trans (hbound 0)
  have htrunc (K : ℕ) :
      (∫⁻ x, ENNReal.ofReal (min (f x ^ 2) (K : ℝ)) ∂μ) ≤ ENNReal.ofReal C := by
    let g : Ω → ℝ := fun x => min (f x ^ 2) (K : ℝ)
    have hgCont : Continuous g := (hf.pow 2).min continuous_const
    have hgMeas : Measurable g := (hfmeas.pow_const 2).min measurable_const
    have hgNonneg (x : Ω) : 0 ≤ g x := le_min (sq_nonneg _) (Nat.cast_nonneg _)
    have hgNorm (x : Ω) : ‖g x‖ ≤ K := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgNonneg x)]
      exact min_le_right _ _
    have hgBound : Bornology.IsBounded (range g) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨K, ?_⟩
      rintro y ⟨x, rfl⟩
      exact hgNorm x
    have hgi (ν : Measure Ω) [IsProbabilityMeasure ν] : Integrable g ν :=
      Integrable.of_bound hgMeas.aestronglyMeasurable K (ae_of_all _ hgNorm)
    have hgn (n : ℕ) : (∫ x, g x ∂μn n) ≤ C :=
      (integral_mono (hgi (μn n)) (hsq n) (fun x => min_le_left _ _)).trans (hbound n)
    have hglim : (∫ x, g x ∂μ) ≤ C :=
      le_of_tendsto (hweak g hgCont hgMeas hgBound) (Eventually.of_forall hgn)
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi μ) (ae_of_all _ hgNonneg)]
    exact ENNReal.ofReal_le_ofReal hglim
  have hpoint (x : Ω) : (⨆ K : ℕ, ENNReal.ofReal (min (f x ^ 2) (K : ℝ))) = ENNReal.ofReal (f x ^ 2) := by
    apply le_antisymm
    · exact iSup_le (fun K => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    · obtain ⟨K, hK⟩ := exists_nat_ge (f x ^ 2)
      apply le_iSup_of_le K
      rw [min_eq_left hK]
  have hlintegral : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, ⨆ K : ℕ, ENNReal.ofReal (min (f x ^ 2) (K : ℝ)) ∂μ :=
        lintegral_congr (fun x => (hpoint x).symm)
      _ = ⨆ K : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x ^ 2) (K : ℝ)) ∂μ := by
        apply lintegral_iSup (fun K => ((hfmeas.pow_const 2).min measurable_const).ennreal_ofReal)
        intro i j hij x
        exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hij))
      _ ≤ _ := iSup_le htrunc
  have hi : Integrable (fun x => f x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hfmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun x => sq_nonneg (f x)))).mp (hlintegral.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  have hreal : ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) ≤ ENNReal.ofReal C := by
    rwa [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => sq_nonneg (f x)))]
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hreal

/-- The exact continuous/measurable/bounded test interface is enough: a uniform
square moment on the approximating laws supplies all missing limit integrability. -/
theorem integrable_and_tendsto_integral_of_bounded_continuous_measurable_tests
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Measurable g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) (hfmeas : Measurable f) {C : ℝ}
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C) :
    (∀ n, Integrable f (μn n)) ∧ Integrable f μ ∧
      Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C ∧
      Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨hlimit, hlimitBound⟩ := integrable_sq_and_moment_le_of_weak_square_moment μn μ hweak f hf hfmeas hsq hbound
  exact ⟨fun n => integrable_of_integrable_sq hfmeas.aestronglyMeasurable (hsq n),
    integrable_of_integrable_sq hfmeas.aestronglyMeasurable hlimit, hlimit, hlimitBound,
    tendsto_integral_of_bounded_continuous_measurable_tests_square_moment μn μ hweak f hf hfmeas hsq hbound hlimit⟩

/-- A uniform nonnegative square-lintegral bound verifies every real
integrability premise automatically, on the approximants and on the limit. -/
theorem integrable_and_tendsto_integral_of_weak_lintegral_square_bound
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Measurable g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) (hfmeas : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μn n) ≤ ENNReal.ofReal C) :
    (∀ n, Integrable f (μn n)) ∧ Integrable f μ ∧
      Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C ∧
      Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hsq (n : ℕ) : Integrable (fun x => f x ^ 2) (μn n) :=
    (lintegral_ofReal_ne_top_iff_integrable (hfmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun x => sq_nonneg (f x)))).mp ((hbound n).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal (n : ℕ) : (∫ x, f x ^ 2 ∂μn n) ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hsq n) (ae_of_all _ (fun x => sq_nonneg (f x)))]
    exact hbound n
  exact integrable_and_tendsto_integral_of_bounded_continuous_measurable_tests
    μn μ hweak f hf hfmeas hsq hreal

/-- The same result exposes the real integrability conclusions for callers. -/
theorem integrable_and_tendsto_integral_of_weak_square_moment
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μn : ℕ → Measure Ω) (μ : Measure Ω) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ g : Ω → ℝ, Continuous g → Bornology.IsBounded (range g) →
      Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : Ω → ℝ) (hf : Continuous f) {C : ℝ}
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (hlimit : Integrable (fun x => f x ^ 2) μ) :
    (∀ n, Integrable f (μn n)) ∧ Integrable f μ ∧
      Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨fun n => integrable_of_integrable_sq hf.aestronglyMeasurable (hsq n),
    integrable_of_integrable_sq hf.aestronglyMeasurable hlimit,
    tendsto_integral_of_weak_convergence_square_moment μn μ hweak f hf hsq hbound hlimit⟩

end
end SineBetaDLR

end
