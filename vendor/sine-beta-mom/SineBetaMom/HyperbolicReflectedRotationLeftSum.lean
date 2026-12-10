module

public import SineBetaMom.HyperbolicReflectedRotationWeighted
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem tendstoInMeasure_hyperbolicReflectedSourceWeightedPosition
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {s : ℝ} (hs : 0 ≤ s) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 s))
    (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    (H : ℝ → P.Sample → ℝ)
    (hH : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (H t))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => H t ω) (Icc 0 s))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ t ω, |H t ω| ≤ M) {I : P.Sample → ℝ}
    (hI : TendstoInMeasure P.law (brownianAdaptedUniformSum P
      (fun t ω => H t ω • hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω) 0 s) atTop I) :
    let τ := phaseEulerUniformGrid 0 s
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      H (τ n j) ω * hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω)
      atTop (fun ω => I ω - ∫ t in 0..s, H t ω*hyperbolicReflectedSourceDrift P X q δ t ω) := by
  intro τ
  let Hm (n j : ℕ) := H (τ n j)
  let A (n j : ℕ) := hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1))
  let B (n j : ℕ) := fun ω => (hyperbolicReflectedSourceGaussianStep P X q δ (τ n j) (τ n (j+1)) ω).1
  let G (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, Hm n j ω * B n j ω
  let E (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, Hm n j ω * (A n j ω-B n j ω)
  have hG := tendstoInMeasure_hyperbolicReflectedSourceWeightedGaussian hP h0 hs hX hCont q δ H hH hHC hI
  have hE : TendstoInMeasure P.law E atTop (fun _ => 0) :=
    tendstoInMeasure_hyperbolicReflectedSourceHorizontal_meshError hP h0 hs hX q δ hLeft Hm
      (fun n j => hH (τ n j)) hM (fun n j ω => hBound (τ n j) ω)
  have hτ (n j : ℕ) : 0 ≤ τ n j := by dsimp [τ,phaseEulerUniformGrid]; positivity
  have hθ (n j : ℕ) : Measurable (hyperbolicEndpointSourceShift P X q δ (τ n j)) :=
    (measurable_hyperbolicEndpointSourceShift_past (hτ n j) q δ h0 (hX _ (hτ n j))).mono
      (noisePast_le_space hP _) le_rfl
  have hu (n j : ℕ) : Measurable (hyperbolicReflectedSourceDisplacement P X q δ (τ n j)) :=
    (measurable_hyperbolicReflectedSourceDisplacement_past (hτ n j) q δ h0 (hX _ (hτ n j))).mono
      (noisePast_le_space hP _) le_rfl
  have hA (n j : ℕ) : Measurable (A n j) := by
    have hXm (i : ℕ) : Measurable (hyperbolicReflectedSourceHorizontal P X q δ (τ n i)) :=
      (measurable_hyperbolicReflectedSourceHorizontal_past (hτ n i) q δ h0 (hX _ (hτ n i))).mono
        (noisePast_le_space hP _) le_rfl
    have hYm : Measurable (hyperbolicReflectedSourceHeight P X q δ (τ n j)) :=
      (measurable_hyperbolicReflectedSourceHeight_past (hτ n j) q δ h0 (hX _ (hτ n j))).mono
        (noisePast_le_space hP _) le_rfl
    exact ((hXm (j+1)).sub (hXm j)).div hYm
  have hB (n j : ℕ) : Measurable (B n j) :=
    (measurable_brownianPlanarOrthogonal true
      (continuous_hyperbolicRotationCos.measurable.comp (hu n j))
      (continuous_hyperbolicRotationSin.measurable.comp (hu n j))
      (measurable_gaussianRecenter _ (hθ n j) ((hP.1 _).sub (hP.1 _)))).fst
  have hHm (n j : ℕ) : Measurable (Hm n j) := (hH _).mono (noisePast_le_space hP _) le_rfl
  have hGM (n : ℕ) : AEMeasurable (G n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => (hHm n j).mul (hB n j)).aemeasurable
  have hEM (n : ℕ) : AEMeasurable (E n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => (hHm n j).mul ((hA n j).sub (hB n j))).aemeasurable
  have hSum := tendstoInMeasure_map_continuous_real_pair hGM hEM hG hE
    (φ := fun p => p.1+p.2) (by fun_prop)
  refine hSum.congr ?_ (Eventually.of_forall fun _ => add_zero _)
  intro n
  apply Eventually.of_forall
  intro ω
  change G n ω+E n ω = _
  unfold G E
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Recover the unbounded-height left sums from compatible clipped sums
by restricting to the sets on which every active grid height is bounded. -/
theorem tendstoInMeasure_hyperbolicReflectedSourceLeftSum_of_clipped
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {s : ℝ} (hs : 0 ≤ s) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 s))
    (q δ : ℝ) (W : ℝ → P.Sample → ℝ)
    (hClipped : let τ := phaseEulerUniformGrid 0 s
      ∀ M : ℕ, ∃ L : P.Sample → ℝ,
        TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
          hyperbolicReflectedSourceClippedHeight P X q δ M (τ n j) ω *
            (W (τ n (j+1)) ω-W (τ n j) ω)) atTop L ∧
        TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
          hyperbolicReflectedSourceClippedHeight P X q δ M (τ n j) ω *
            hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω)
          atTop L) :
    let τ := phaseEulerUniformGrid 0 s
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      hyperbolicReflectedSourceHeight P X q δ (τ n j) ω *
        (W (τ n (j+1)) ω-W (τ n j) ω))
      atTop (fun ω => hyperbolicReflectedSourceHorizontal P X q δ s ω -
        hyperbolicReflectedSourceHorizontal P X q δ 0 ω) := by
  intro τ
  let Y := hyperbolicReflectedSourceHeight P X q δ
  let U := hyperbolicReflectedSourceHorizontal P X q δ
  let A (M : ℕ) : Set P.Sample := ⋂ n : ℕ, ⋂ j : Fin n, {ω | Y (τ n j.val) ω ≤ M}
  have hGrid (n : ℕ) (j : Fin n) : τ n j.val ∈ Icc 0 s :=
    phaseEulerUniformGrid_mem_Icc_zero hs j.isLt.le
  have hA (M : ℕ) : MeasurableSet (A M) := by
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_le _ measurable_const
    exact (measurable_hyperbolicReflectedSourceHeight_past (hGrid n j).1 q δ h0
      (hX _ (hGrid n j).1)).mono (noisePast_le_space hP _) le_rfl
  have hMono : Monotone A := by
    intro a b hab ω hω
    simp only [A,mem_iInter,mem_ofPred_eq] at hω ⊢
    exact fun n j => (hω n j).trans (Nat.cast_le.mpr hab)
  have hFull : ∀ᵐ ω ∂P.law, ω ∈ ⋃ m, A m := by
    filter_upwards [hCont,hP.2.1] with ω hXω hBω
    have hY := continuousOn_hyperbolicReflectedSourceHeight q δ hXω hBω.1
    obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hY).bddAbove
    obtain ⟨M,hM⟩ := exists_nat_ge R
    refine mem_iUnion.mpr ⟨M,?_⟩
    simp only [A,mem_iInter,mem_ofPred_eq]
    exact fun n j => (hR ⟨τ n j.val,hGrid n j,rfl⟩).trans hM
  apply tendstoInMeasure_of_restrict_exhaustion A hA hMono hFull
  intro M
  let μ := P.law.restrict (A M)
  obtain ⟨L,hW,hU⟩ := hClipped M
  have restrictProb {F : ℕ → P.Sample → ℝ} {G : P.Sample → ℝ}
      (h : TendstoInMeasure P.law F atTop G) : TendstoInMeasure μ F atTop G := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) (fun _ => Measure.restrict_le_self _)
  have hEq (ω : P.Sample) (hω : ω ∈ A M) (n j : ℕ) (hj : j < n) :
      hyperbolicReflectedSourceClippedHeight P X q δ M (τ n j) ω = Y (τ n j) ω := by
    have ht : 0 ≤ τ n j := (hGrid n ⟨j,hj⟩).1
    have hY : Y (τ n j) ω ≤ M := mem_iInter.mp (mem_iInter.mp hω n) ⟨j,hj⟩
    exact hyperbolicReflectedSourceClippedHeight_eq q δ ht hY
  have hUM := restrictProb hU
  have hTel : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n,
      hyperbolicReflectedSourceClippedHeight P X q δ M (τ n j) ω *
        hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω)
      atTop (fun ω => U s ω-U 0 ω) := by
    have hConst : TendstoInMeasure μ (fun (_ : ℕ) ω => U s ω-U 0 ω) atTop (fun ω => U s ω-U 0 ω) := by
      intro ε hε
      simp [hε.not_ge]
    refine hConst.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards [ae_restrict_mem (μ := P.law) (hA M)] with ω hω
    have hCell (j : ℕ) (hj : j ∈ Finset.range n) :
        hyperbolicReflectedSourceClippedHeight P X q δ M (τ n j) ω *
          hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω =
          U (τ n (j+1)) ω-U (τ n j) ω := by
      rw [hEq ω hω n j (Finset.mem_range.mp hj)]
      change Y (τ n j) ω * ((U (τ n (j+1)) ω-U (τ n j) ω)/(Y (τ n j) ω)) = _
      exact mul_div_cancel₀ _ (hyperbolicReflectedSourceHeight_pos P X q δ (τ n j) ω).ne'
    rw [Finset.sum_congr rfl hCell,Finset.sum_range_sub (fun j => U (τ n j) ω) n]
    simp only [τ,phaseEulerUniformGrid_zero,phaseEulerUniformGrid_last _ _ hn]
  have hLimit : L =ᵐ[μ] fun ω => U s ω-U 0 ω := tendstoInMeasure_ae_unique hUM hTel
  refine (restrictProb hW).congr ?_ hLimit
  intro n
  filter_upwards [ae_restrict_mem (μ := P.law) (hA M)] with ω hω
  exact Finset.sum_congr rfl fun j hj => by
    rw [hEq ω hω n j (Finset.mem_range.mp hj)]

end SineBetaMom

end
