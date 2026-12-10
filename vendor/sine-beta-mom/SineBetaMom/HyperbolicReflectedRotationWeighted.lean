module

public import SineBetaMom.HyperbolicReflectedRotationPrimitive
import Mathlib.Topology.Order.Lattice

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

noncomputable def hyperbolicReflectedSourceClippedHeight (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ : ℝ) (M : ℕ) (t : ℝ) (ω : P.Sample) : ℝ :=
  if 0 ≤ t then min (M : ℝ) (hyperbolicReflectedSourceHeight P X q δ t ω) else 0

theorem measurable_hyperbolicReflectedSourceClippedHeight_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} (q δ : ℝ) (M : ℕ) (t : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : ∀ a ≥ 0, @Measurable P.Sample ℝ (noisePast P a) _ (X a)) :
    @Measurable P.Sample ℝ (noisePast P t) _
      (hyperbolicReflectedSourceClippedHeight P X q δ M t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  by_cases ht : 0 ≤ t
  · have hEq : hyperbolicReflectedSourceClippedHeight P X q δ M t =
        (fun ω => min (M : ℝ) (hyperbolicReflectedSourceHeight P X q δ t ω)) := by
      funext ω
      simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_left ht]
    rw [hEq]
    exact measurable_const.min (measurable_hyperbolicReflectedSourceHeight_past ht q δ h0 (hX t ht))
  · have hEq : hyperbolicReflectedSourceClippedHeight P X q δ M t = fun _ => 0 := by
      funext ω
      simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_right ht]
    rw [hEq]
    exact measurable_const

theorem abs_hyperbolicReflectedSourceClippedHeight_le (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ : ℝ) (M : ℕ) (t : ℝ) (ω : P.Sample) :
    |hyperbolicReflectedSourceClippedHeight P X q δ M t ω| ≤ M := by
  by_cases ht : 0 ≤ t
  · simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_left ht]
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (hyperbolicReflectedSourceHeight_pos P X q δ t ω).le)]
    exact min_le_left _ _
  · simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_right ht,abs_zero,Nat.cast_nonneg]

theorem continuousOn_hyperbolicReflectedSourceClippedHeight {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {ω : P.Sample} {T : ℝ} (q δ : ℝ) (M : ℕ)
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T)) (hB : Continuous (fun t => P.noise t ω)) :
    ContinuousOn (fun t => hyperbolicReflectedSourceClippedHeight P X q δ M t ω) (Icc 0 T) := by
  have hConst : ContinuousOn (fun _ : ℝ => (M:ℝ)) (Icc 0 T) := continuousOn_const
  apply (hConst.inf (continuousOn_hyperbolicReflectedSourceHeight q δ hX hB)).congr
  intro u hu
  simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_left hu.1]

theorem hyperbolicReflectedSourceClippedHeight_eq {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} (q δ : ℝ) {M : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : P.Sample}
    (hH : hyperbolicReflectedSourceHeight P X q δ t ω ≤ M) :
    hyperbolicReflectedSourceClippedHeight P X q δ M t ω =
      hyperbolicReflectedSourceHeight P X q δ t ω := by
  simp only [hyperbolicReflectedSourceClippedHeight,ite_eq_left ht,min_eq_right hH]

/-- A bounded predictable real weight can be put inside the reflected
horizontal stochastic integral and its recentering drift. -/
theorem tendstoInMeasure_hyperbolicReflectedSourceWeightedGaussian
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {s : ℝ} (hs : 0 ≤ s) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 s))
    (q δ : ℝ) (H : ℝ → P.Sample → ℝ)
    (hH : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (H t))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => H t ω) (Icc 0 s)) {I : P.Sample → ℝ}
    (hI : TendstoInMeasure P.law (brownianAdaptedUniformSum P
      (fun t ω => H t ω • hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω) 0 s) atTop I) :
    let τ := phaseEulerUniformGrid 0 s
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      H (τ n j) ω * (hyperbolicReflectedSourceGaussianStep P X q δ (τ n j) (τ n (j+1)) ω).1)
      atTop (fun ω => I ω - ∫ t in 0..s, H t ω*hyperbolicReflectedSourceDrift P X q δ t ω) := by
  intro τ
  let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
  let G := hyperbolicReflectedSourceDrift P X q δ
  let W (t : ℝ) (ω : P.Sample) := H t ω • F t ω
  let D (t : ℝ) (ω : P.Sample) := H t ω*G t ω
  let S := brownianAdaptedUniformSum P W 0 s
  let B (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (τ n (j+1)-τ n j)*D (τ n j) ω
  have hFM (t : ℝ) : Measurable (F t) :=
    (measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX).mono
      (noisePast_le_space hP t) le_rfl
  have hHM (t : ℝ) : Measurable (H t) := (hH t).mono (noisePast_le_space hP t) le_rfl
  have hD (t : ℝ) : AEMeasurable (D t) P.law :=
    ((hHM t).mul (measurable_const.mul (hFM t).snd)).aemeasurable
  have hDC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => D t ω) (Icc 0 s) := by
    filter_upwards [hCont,hP.2.1,hHC] with ω hXω hBω hHω
    exact hHω.mul (continuousOn_const.mul (continuousOn_hyperbolicReflectedSourceHorizontalCoeff q δ hXω hBω.1).snd)
  have hBM (n : ℕ) : AEMeasurable (B n) P.law :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_const.mul (hD _)
  have hSM (n : ℕ) : AEMeasurable (S n) P.law := by
    have hW (t : ℝ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (W t) :=
      (hH t).smul (measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX)
    exact ((measurable_brownianAdaptedUniformSum_past hW hs n).mono
      (noisePast_le_space hP s) le_rfl).aemeasurable
  have hB : TendstoInMeasure P.law B atTop (fun ω => ∫ t in 0..s, D t ω) := by
    rcases hs.eq_or_lt with hEq | hPos
    · have hBzero : B = fun _ _ => 0 := by
        funext n ω
        simp [B,τ,← hEq,phaseEulerUniformGrid]
      rw [hBzero,← hEq]
      simp only [intervalIntegral.integral_same]
      exact fun _ hε => by simp [hε.not_ge]
    · simpa only [brownianUniformTiltPrefix_self hPos] using
        (tendstoInMeasure_brownianUniformTiltPrefix_riemann_real hs ⟨hs,le_rfl⟩
          (fun t _ => hD t) hDC)
  have hSB := tendstoInMeasure_map_continuous_real_pair hSM hBM hI hB
    (φ := fun p => p.1-p.2) (by fun_prop)
  refine hSB.congr ?_ EventuallyEq.rfl
  intro n
  apply Eventually.of_forall
  intro ω
  change S n ω - B n ω = _
  unfold S brownianAdaptedUniformSum B
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hyperbolicReflectedSourceGaussianStep_fst_eq_drift q δ
    (phaseEulerUniformGrid_mem_Icc_zero hs (Finset.mem_range.mp hj).le).1
    (monotone_phaseEulerUniformGrid hs n (Nat.le_succ j)) ω]
  change (H (τ n j) ω * (F (τ n j) ω).1) * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
    (H (τ n j) ω * (F (τ n j) ω).2) * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2 -
    (τ n (j+1)-τ n j)*(H (τ n j) ω*G (τ n j) ω) = _
  ring

end SineBetaMom

end
