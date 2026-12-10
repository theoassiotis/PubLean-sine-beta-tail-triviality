module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace SineBetaTailTriviality

/-- The three-distance approximation principle allows a different approximation
for every tolerance; its approximation errors need only be eventually bounded. -/
theorem tendsto_of_tolerance_approximants
    {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι} {F : ι → E} {F₀ : E}
    (hApprox : ∀ δ : ℝ, 0 < δ → ∃ (G : ι → E) (G₀ : E),
      Tendsto G l (𝓝 G₀) ∧ (∀ᶠ r in l, dist (F r) (G r) ≤ δ) ∧ dist F₀ G₀ ≤ δ) :
    Tendsto F l (𝓝 F₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G,G₀,hG,hErr,hErr₀⟩ := hApprox (ε/3) (by positivity)
  have hNear := (Metric.tendsto_nhds.mp hG) (ε/3) (by positivity)
  filter_upwards [hErr,hNear] with r hr hNear
  have h₁ := dist_triangle (F r) (G r) F₀
  have h₂ := dist_triangle (G r) G₀ F₀
  rw [dist_comm G₀ F₀] at h₂
  linarith

/-- The bounded Lipschitz test integral changes by at most its Lipschitz
constant times the expected distance of an integrable coupling. -/
theorem boundedLipschitz_integral_map_dist_le
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hDist : Integrable (fun ω => dist (X ω) (Y ω)) μ)
    (f : BoundedContinuousFunction E ℝ) {L : ℝ≥0} (hLip : LipschitzWith L f) :
    dist (∫ x, f x ∂μ.map X) (∫ x, f x ∂μ.map Y) ≤
      (L : ℝ) * ∫ ω, dist (X ω) (Y ω) ∂μ := by
  have hIntX : Integrable (fun ω => f (X ω)) μ := Integrable.of_bound
    ((f.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable)
    ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm (X ω))
  have hIntY : Integrable (fun ω => f (Y ω)) μ := Integrable.of_bound
    ((f.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable)
    ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm (Y ω))
  rw [integral_map hX f.continuous.aestronglyMeasurable,
    integral_map hY f.continuous.aestronglyMeasurable, Real.dist_eq,
    ← integral_sub hIntX hIntY]
  calc
    _ ≤ ∫ ω, ‖f (X ω)-f (Y ω)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => f (X ω)-f (Y ω))
    _ ≤ ∫ ω, (L : ℝ)*dist (X ω) (Y ω) ∂μ :=
      integral_mono (hIntX.sub hIntY).norm (hDist.const_mul _)
        (fun ω => by simpa only [← dist_eq_norm] using hLip.dist_le_mul (X ω) (Y ω))
    _ = _ := integral_const_mul _ _

/-- Weak convergence follows from arbitrarily accurate expected-distance
couplings to weakly convergent approximants. Source sample spaces may vary
with r, and the target sample space is independent of them. -/
theorem tendstoInDistribution_of_expected_distance_approximants
    {ι E Ω₀ : Type*} {Ω : ι → Type*}
    [m : ∀ r, MeasurableSpace (Ω r)] [MeasurableSpace Ω₀]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μ : (r : ι) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (μ r)]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {F : (r : ι) → Ω r → E} {F₀ : Ω₀ → E}
    (hF : ∀ r, AEMeasurable (F r) (μ r)) (hF₀ : AEMeasurable F₀ μ₀)
    (hApprox : ∀ δ : ℝ, 0 < δ →
      ∃ (G : (r : ι) → Ω r → E) (G₀ : Ω₀ → E),
        TendstoInDistribution G l G₀ μ μ₀ ∧
        (∀ r, Integrable (fun ω => dist (F r ω) (G r ω)) (μ r)) ∧
        Integrable (fun ω => dist (F₀ ω) (G₀ ω)) μ₀ ∧
        (∀ᶠ r in l, (∫ ω, dist (F r ω) (G r ω) ∂μ r) ≤ δ) ∧
        (∫ ω, dist (F₀ ω) (G₀ ω) ∂μ₀) ≤ δ) :
    TendstoInDistribution F l F₀ μ μ₀ := by
  let (r : ι) : IsProbabilityMeasure ((μ r).map (F r)) :=
    (Measure.isProbabilityMeasure_map_iff (hF r)).2 inferInstance
  let : IsProbabilityMeasure (μ₀.map F₀) := (Measure.isProbabilityMeasure_map_iff hF₀).2 inferInstance
  refine ⟨hF,hF₀,?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto).mpr
  intro f hBound hLipschitz
  obtain ⟨L,hLip⟩ := hLipschitz
  let fB : BoundedContinuousFunction E ℝ := ⟨⟨f,hLip.continuous⟩,hBound⟩
  apply tendsto_of_tolerance_approximants
  intro η hη
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hDen : 0 < (L : ℝ)+1 := by positivity
  obtain ⟨G,G₀,hG,hDist,hDist₀,hErr,hErr₀⟩ := hApprox (η/((L : ℝ)+1)) (by positivity)
  have hWeak := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hG.tendsto) f hBound ⟨L,hLip⟩
  refine ⟨(fun r => ∫ x, f x ∂(μ r).map (G r)), (∫ x, f x ∂μ₀.map G₀), hWeak, ?_, ?_⟩
  · filter_upwards [hErr] with r hr
    have h := boundedLipschitz_integral_map_dist_le (hF r) (hG.forall_aemeasurable r) (hDist r) fB hLip
    have hScale : (L : ℝ)*(η/((L : ℝ)+1)) ≤ η := by
      have hFrac : (L : ℝ)/((L : ℝ)+1) ≤ 1 := (div_le_one hDen).mpr (by linarith)
      calc
        (L : ℝ)*(η/((L : ℝ)+1)) = ((L : ℝ)/((L : ℝ)+1))*η := by ring
        _ ≤ 1*η := mul_le_mul_of_nonneg_right hFrac hη.le
        _ = η := one_mul η
    exact h.trans ((mul_le_mul_of_nonneg_left hr hL).trans hScale)
  · have h := boundedLipschitz_integral_map_dist_le hF₀ hG.aemeasurable_limit hDist₀ fB hLip
    have hScale : (L : ℝ)*(η/((L : ℝ)+1)) ≤ η := by
      have hFrac : (L : ℝ)/((L : ℝ)+1) ≤ 1 := (div_le_one hDen).mpr (by linarith)
      calc
        (L : ℝ)*(η/((L : ℝ)+1)) = ((L : ℝ)/((L : ℝ)+1))*η := by ring
        _ ≤ 1*η := mul_le_mul_of_nonneg_right hFrac hη.le
        _ = η := one_mul η
    exact h.trans ((mul_le_mul_of_nonneg_left hErr₀ hL).trans hScale)

/-- Sequence-error form of the coupling approximation principle. Each fixed
approximation level has weakly convergent laws; its coupling errors vanish
uniformly along the outer parameter as the approximation level grows. -/
theorem tendstoInDistribution_of_expected_distance_sequence
    {ι E Ω₀ : Type*} {Ω : ι → Type*}
    [m : ∀ r, MeasurableSpace (Ω r)] [MeasurableSpace Ω₀]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μ : (r : ι) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (μ r)]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {F : (r : ι) → Ω r → E} {F₀ : Ω₀ → E}
    (hF : ∀ r, AEMeasurable (F r) (μ r)) (hF₀ : AEMeasurable F₀ μ₀)
    (G : ℕ → (r : ι) → Ω r → E) (G₀ : ℕ → Ω₀ → E)
    (hG : ∀ n, TendstoInDistribution (G n) l (G₀ n) μ μ₀)
    (hDist : ∀ n r, Integrable (fun ω => dist (F r ω) (G n r ω)) (μ r))
    (hDist₀ : ∀ n, Integrable (fun ω => dist (F₀ ω) (G₀ n ω)) μ₀)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hErr : ∀ n, ∀ᶠ r in l, (∫ ω, dist (F r ω) (G n r ω) ∂μ r) ≤ ε n)
    (hErr₀ : ∀ n, (∫ ω, dist (F₀ ω) (G₀ n ω) ∂μ₀) ≤ ε n) :
    TendstoInDistribution F l F₀ μ μ₀ := by
  apply tendstoInDistribution_of_expected_distance_approximants hF hF₀
  intro δ hδ
  obtain ⟨n,hn⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
  exact ⟨G n,G₀ n,hG n,hDist n,hDist₀ n,
    (hErr n).mono (fun r hr => hr.trans hn.le), (hErr₀ n).trans hn.le⟩

end SineBetaTailTriviality

end
