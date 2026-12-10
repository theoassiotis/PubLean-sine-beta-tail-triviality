module

public import SineBetaMom.BrownianTiltPathLaw
public import SineBetaMom.BrownianTiltPathRotationMesh

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Cumulative recentered and predictably rotated increments up to the last
uniform mesh points at or before the prescribed times. -/
noncomputable def predictablyRotatedBrownianUniformTiltEvaluations (P : PhaseModel) (T : ℝ)
    (θ : ℝ → P.Sample → ℝ × ℝ) (reflected : Bool)
    (c r : ℕ → ℕ → P.Sample → ℝ) {m : ℕ} (s : Fin m → ℝ)
    (n : ℕ) (ω : P.Sample) (j : Fin m) : ℝ × ℝ :=
  brownianMeshPrefixSum (predictablyRotatedRecenteredNoiseOnMesh P reflected
    (phaseEulerUniformGrid 0 T n) (brownianUniformPredictableTiltCoeff P T θ n) (c n) (r n) n ω)
    (brownianUniformTiltPrefix T (s j) n)

theorem predictablyRotatedBrownianUniformTiltEvaluations_eq_sum
    (P : PhaseModel) {T : ℝ} (hT : 0 ≤ T)
    (θ : ℝ → P.Sample → ℝ × ℝ) (reflected : Bool)
    (c r : ℕ → ℕ → P.Sample → ℝ) {m : ℕ} (s : Fin m → ℝ)
    (n : ℕ) (ω : P.Sample) (j : Fin m) :
    predictablyRotatedBrownianUniformTiltEvaluations P T θ reflected c r s n ω j =
      ∑ i ∈ Finset.range (brownianUniformTiltPrefix T (s j) n),
        brownianPlanarOrthogonal reflected (c n i ω) (r n i ω)
          (noiseIncrement P (phaseEulerUniformGrid 0 T n i) (phaseEulerUniformGrid 0 T n (i+1)) ω -
            (T/(n : ℝ)) • θ (phaseEulerUniformGrid 0 T n i) ω) := by
  unfold predictablyRotatedBrownianUniformTiltEvaluations brownianMeshPrefixSum
  apply Finset.sum_congr rfl
  intro i hi
  have hin := (Finset.mem_range.mp hi).trans_le (brownianUniformTiltPrefix_le T (s j) n)
  rw [dite_eq_left hin]
  simp only [predictablyRotatedRecenteredNoiseOnMesh, predictablyRecenteredNoiseOnMesh,
    brownianUniformPredictableTiltCoeff, ite_eq_left hin, phaseEulerUniformGrid_step, sub_zero,
    gaussianRecenter, Real.coe_toNNReal _ (div_nonneg hT (Nat.cast_nonneg _))]
  rfl

/-- The limit in probability of uniformly sampled predictably rotated
recentered increments has the original Brownian finite-dimensional law
under the limiting likelihood. -/
theorem hasLaw_predictablyRotatedBrownianUniformTilt_finite {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    {D : P.Sample → ℝ} (hD : Measurable D) (hDPos : 0 ≤ᵐ[P.law] D)
    (hDen : TendstoInMeasure P.law (brownianUniformPredictableTiltRealDensity P T θ) atTop D)
    (reflected : Bool) {c r : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n i)) _ (c n i))
    (hr : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n i)) _ (r n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω ^ 2 + r n i ω ^ 2 = 1)
    {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, s j ∈ Icc 0 T)
    {X : P.Sample → Fin m → ℝ × ℝ}
    (hObs : TendstoInMeasure P.law
      (predictablyRotatedBrownianUniformTiltEvaluations P T θ reflected c r s) atTop X) :
    HasLaw X (P.law.map (fun ω j => P.noise (s j) ω))
      (P.law.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let τ (n : ℕ) := phaseEulerUniformGrid 0 T n
  let Θ (n : ℕ) := brownianUniformPredictableTiltCoeff P T θ n
  let k (n : ℕ) (j : Fin m) := brownianUniformTiltPrefix T (s j) n
  let F (n : ℕ) (v : Fin n → ℝ × ℝ) (j : Fin m) := brownianMeshPrefixSum v (k n j)
  let x := predictablyRotatedBrownianUniformTiltEvaluations P T θ reflected c r s
  let y (n : ℕ) := F n ∘ predictablyRecenteredNoiseOnMesh P (τ n) 0 n
  have hΘ (n i : ℕ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P (τ n i)) _ (Θ n i) :=
    measurable_brownianUniformPredictableTiltCoeff_past hT hθ n i
  have hZero (n i : ℕ) :
      @Measurable P.Sample (ℝ × ℝ) (noisePast P (τ n i)) _ ((0 : ℕ → P.Sample → ℝ × ℝ) i) :=
    measurable_const
  have hτ (n : ℕ) : Monotone (τ n) := monotone_phaseEulerUniformGrid hT n
  have hF (n : ℕ) : Measurable (F n) :=
    Measurable.of_eval fun j => measurable_brownianMeshPrefixSum n (k n j)
  have hTilt (n : ℕ) := measurePreserving_predictablyRotatedRecenteredNoiseOnMesh
    hP reflected (hτ n) (hΘ n) (hc n) (hr n) (hUnit n) n
  have hRef (n : ℕ) := measurePreserving_predictablyRecenteredNoiseOnMesh hP (hτ n) (hZero n) n
  have hx (n : ℕ) : Measurable (x n) := (hF n).comp (hTilt n).measurable
  have hy (n : ℕ) : Measurable (y n) := (hF n).comp (hRef n).measurable
  have hLaw (n : ℕ) : HasLaw (x n) (P.law.map (y n))
      (P.law.withDensity (fun ω => ENNReal.ofReal
        (brownianUniformPredictableTiltRealDensity P T θ n ω))) := by
    refine ⟨(hx n).aemeasurable, ?_⟩
    have hL := hTilt n
    have hR := hRef n
    rw [withDensity_zeroPredictableTilt] at hR
    rw [ofReal_brownianUniformPredictableTiltRealDensity]
    change (P.law.withDensity _).map
        (F n ∘ predictablyRotatedRecenteredNoiseOnMesh P reflected (τ n) (Θ n) (c n) (r n) n) =
      P.law.map (F n ∘ predictablyRecenteredNoiseOnMesh P (τ n) 0 n)
    rw [← Measure.map_map (hF n) hL.measurable, hL.map_eq,
      ← Measure.map_map (hF n) hR.measurable, hR.map_eq]
  have hApproxY (n : ℕ) (ω : P.Sample) (j : Fin m) : y n ω j =
      P.noise (τ n (k n j)) ω - P.noise 0 ω := by
    change brownianMeshPrefixSum (predictablyRecenteredNoiseOnMesh P (τ n) 0 n ω) (k n j) = _
    rw [brownianMeshPrefixSum_recentered P (hτ n) 0 ω (brownianUniformTiltPrefix_le T (s j) n)]
    simp [τ, k]
  have hRefLim : ∀ᵐ ω ∂P.law, Tendsto (fun n => y n ω) atTop (𝓝 (fun j => P.noise (s j) ω)) := by
    filter_upwards [hP.2.1] with ω hω
    refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [hApproxY, hω.2, sub_zero]
    exact (hω.1.tendsto _).comp (tendsto_brownianUniformTiltPrefix_grid hT (hs j))
  apply hasLaw_withRealDensity_eq_limit_reference_of_L2_tendstoInMeasure
    (measurable_brownianUniformPredictableTiltRealDensity hP hT hθ) hD
    (fun _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hDPos
    (C := (ENNReal.ofReal (Real.exp (T*C))) ^ (1/2 : ℝ))
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · exact eLpNorm_brownianUniformPredictableTiltRealDensity_le hP hT hC hθ hBound
  · exact hDen
  · exact hx
  · exact hy
  · exact hLaw
  · exact hObs
  · exact hRefLim

/-- If the limiting rotated evaluations are realized by a continuous path,
that path has the original Brownian law under the limiting likelihood. -/
theorem hasLaw_predictablyRotatedBrownianUniformTilt_path {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    {D : P.Sample → ℝ} (hD : Measurable D) (hDPos : 0 ≤ᵐ[P.law] D)
    (hDen : TendstoInMeasure P.law (brownianUniformPredictableTiltRealDensity P T θ) atTop D)
    (reflected : Bool) {c r : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n i)) _ (c n i))
    (hr : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n i)) _ (r n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω ^ 2 + r n i ω ^ 2 = 1)
    {X : P.Sample → BrownianTiltPath T}
    (hObs : ∀ m (s : Fin m → Icc (0 : ℝ) T), TendstoInMeasure P.law
      (predictablyRotatedBrownianUniformTiltEvaluations P T θ reflected c r (fun j => s j))
      atTop (fun ω j => X ω (s j))) :
    HasLaw X (P.law.map (continuousBrownianTiltPathVersion (T := T) (fun ω t => P.noise t ω)))
      (P.law.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let μ := P.law.withDensity (fun ω => ENNReal.ofReal (D ω))
  let Y (ω : P.Sample) (t : Icc (0 : ℝ) T) := P.noise t ω
  let Yc := continuousBrownianTiltPathVersion Y
  have hYCont : ∀ᵐ ω ∂P.law, Continuous (Y ω) := by
    filter_upwards [hP.2.1] with ω hω using hω.1.comp continuous_subtype_val
  have hYce : ∀ᵐ ω ∂P.law, ⇑(Yc ω) = Y ω := by
    filter_upwards [hYCont] with ω hω using coe_continuousBrownianTiltPathVersion hω
  have hFin (m : ℕ) (s : Fin m → Icc (0 : ℝ) T) :
      HasLaw (fun ω j => X ω (s j)) (P.law.map (fun ω j => Y ω (s j))) μ :=
    hasLaw_predictablyRotatedBrownianUniformTilt_finite hP hT hC hθ hBound hD hDPos hDen
      reflected hc hr hUnit (fun j => (s j).property) (hObs m s)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_brownianUniformPredictableTilt_limit hP hT hC hθ hBound hD hDPos hDen
  have hXMeas (t : Icc (0 : ℝ) T) : AEMeasurable (fun ω => X ω t) μ :=
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hFin 1 (fun _ => t)).aemeasurable
  have hF := aemeasurable_brownianTiltPath_of_eval hXMeas
  have hG : AEMeasurable Yc P.law := aemeasurable_brownianTiltPath_of_eval fun t =>
    ((hP.1 t).aemeasurable).congr (hYce.mono fun ω hω => congrFun hω.symm t)
  refine ⟨hF, map_brownianTiltPath_eq_of_finite hF hG ?_⟩
  intro m s
  have hGY : (fun ω j => Yc ω (s j)) =ᵐ[P.law] (fun ω j => Y ω (s j)) := by
    filter_upwards [hYce] with ω hω
    exact funext fun j => congrFun hω (s j)
  rw [Measure.map_congr hGY]
  exact (hFin m s).map_eq

end SineBetaMom

end
