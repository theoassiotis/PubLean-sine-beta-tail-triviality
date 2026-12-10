module

public import SineBetaMom.BrownianTiltPathGrid
public import SineBetaMom.BrownianTiltPathLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem measurable_brownianUniformPredictableTiltCoeff_past {P : PhaseModel} {T : ℝ}
    (hT : 0 ≤ T) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (n i : ℕ) :
    @Measurable P.Sample (ℝ × ℝ) (noisePast P (phaseEulerUniformGrid 0 T n i)) _
      (brownianUniformPredictableTiltCoeff P T θ n i) := by
  by_cases hi : i < n
  · simpa only [brownianUniformPredictableTiltCoeff, ite_eq_left hi] using
      hθ _ (phaseEulerUniformGrid_mem_Icc_zero hT hi.le)
  · simp [brownianUniformPredictableTiltCoeff, hi, Pi.zero_def, measurable_const]

theorem ofReal_brownianUniformPredictableTiltRealDensity (P : PhaseModel) (T : ℝ)
    (θ : ℝ → P.Sample → ℝ × ℝ) (n : ℕ) :
    (fun ω => ENNReal.ofReal (brownianUniformPredictableTiltRealDensity P T θ n ω)) =
      brownianPredictableTiltDensity P (phaseEulerUniformGrid 0 T n)
        (brownianUniformPredictableTiltCoeff P T θ n) n := by
  funext ω
  apply ENNReal.ofReal_toReal
  unfold brownianPredictableTiltDensity
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem measurable_brownianUniformPredictableTiltRealDensity {P : PhaseModel}
    (hP : IsBrownianNoise P) {T : ℝ} (hT : 0 ≤ T) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (n : ℕ) :
    Measurable (brownianUniformPredictableTiltRealDensity P T θ n) :=
  ((measurable_brownianPredictableTiltDensity_past (monotone_phaseEulerUniformGrid hT n)
      (measurable_brownianUniformPredictableTiltCoeff_past hT hθ n) n).mono
        (noisePast_le_space hP _) le_rfl).ennreal_toReal

theorem eLpNorm_brownianUniformPredictableTiltRealDensity_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    (n : ℕ) :
    eLpNorm (brownianUniformPredictableTiltRealDensity P T θ n) 2 P.law ≤
      (ENNReal.ofReal (Real.exp (T*C))) ^ (1/2 : ℝ) := by
  have hd := measurable_brownianUniformPredictableTiltRealDensity hP hT hθ n
  rw [eLpNorm_two_eq_lintegral_real_sq_rpow hd.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have hSq : (fun ω => ENNReal.ofReal ((brownianUniformPredictableTiltRealDensity P T θ n ω)^2)) =
      fun ω => (brownianPredictableTiltDensity P (phaseEulerUniformGrid 0 T n)
        (brownianUniformPredictableTiltCoeff P T θ n) n ω)^2 := by
    funext ω
    rw [ENNReal.ofReal_pow (show 0 ≤ brownianUniformPredictableTiltRealDensity P T θ n ω from
      ENNReal.toReal_nonneg), congrFun (ofReal_brownianUniformPredictableTiltRealDensity P T θ n) ω]
  rw [hSq]
  have hBd (i : ℕ) (hi : i < n) :
      ∀ᵐ ω ∂P.law, (brownianUniformPredictableTiltCoeff P T θ n i ω).1^2 +
        (brownianUniformPredictableTiltCoeff P T θ n i ω).2^2 ≤ C := by
    simpa only [brownianUniformPredictableTiltCoeff, ite_eq_left hi] using
      hBound _ (phaseEulerUniformGrid_mem_Icc_zero hT hi.le)
  refine (lintegral_brownianPredictableTiltDensity_sq_le hP
    (monotone_phaseEulerUniformGrid hT n)
    (measurable_brownianUniformPredictableTiltCoeff_past hT hθ n) hBd).trans ?_
  rw [phaseEulerUniformGrid_zero, sub_zero]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (phaseEulerUniformGrid_mem_Icc_zero hT (le_refl n)).2 hC))

/-- A probability limit of the bounded predictable likelihoods is again
a probability density over the original driver. -/
theorem isProbabilityMeasure_brownianUniformPredictableTilt_limit {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    {D : P.Sample → ℝ} (hD : Measurable D) (hDPos : 0 ≤ᵐ[P.law] D)
    (hDen : TendstoInMeasure P.law (brownianUniformPredictableTiltRealDensity P T θ) atTop D) :
    IsProbabilityMeasure (P.law.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let X : P.Sample → ℝ := fun _ => 0
  have hX : Measurable X := measurable_const
  have hLaw (n : ℕ) : HasLaw X (P.law.map X)
      (P.law.withDensity (fun ω => ENNReal.ofReal
        (brownianUniformPredictableTiltRealDensity P T θ n ω))) := by
    refine ⟨hX.aemeasurable, ?_⟩
    rw [ofReal_brownianUniformPredictableTiltRealDensity]
    let : IsProbabilityMeasure (P.law.withDensity (brownianPredictableTiltDensity P
        (phaseEulerUniformGrid 0 T n) (brownianUniformPredictableTiltCoeff P T θ n) n)) :=
      isProbabilityMeasure_brownianPredictableTilt hP (monotone_phaseEulerUniformGrid hT n)
        (measurable_brownianUniformPredictableTiltCoeff_past hT hθ n) n
    dsimp only [X]
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  have h := hasLaw_withRealDensity_eq_limit_reference_of_L2
    (measurable_brownianUniformPredictableTiltRealDensity hP hT hθ) hD
    (fun _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hDPos
    (C := (ENNReal.ofReal (Real.exp (T*C))) ^ (1/2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (eLpNorm_brownianUniformPredictableTiltRealDensity_le hP hT hC hθ hBound)
    hDen (fun _ => hX) (fun _ => hX) hLaw
    (Eventually.of_forall fun ω => tendsto_const_nhds (x := X ω))
    (Eventually.of_forall fun ω => tendsto_const_nhds (x := X ω))
  apply (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mp
  rw [h.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance

/-- Sum the first `k` entries of a finite vector, using zero past its end. -/
def brownianMeshPrefixSum {n : ℕ} (v : Fin n → ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  ∑ i ∈ Finset.range k, if h : i < n then v ⟨i, h⟩ else 0

theorem measurable_brownianMeshPrefixSum (n k : ℕ) :
    Measurable (fun v : Fin n → ℝ × ℝ => brownianMeshPrefixSum v k) := by
  apply Finset.measurable_sum
  intro i _
  by_cases h : i < n
  · simpa only [dite_eq_left h] using
      (measurable_pi_apply (⟨i, h⟩ : Fin n) : Measurable (fun v : Fin n → ℝ × ℝ => v ⟨i, h⟩))
  · simpa only [dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ × ℝ => (0 : ℝ × ℝ)))

theorem brownianMeshPrefixSum_recentered (P : PhaseModel)
    {τ : ℕ → ℝ} (hτ : Monotone τ) (θ : ℕ → P.Sample → ℝ × ℝ) (ω : P.Sample)
    {n k : ℕ} (hk : k ≤ n) :
    brownianMeshPrefixSum (predictablyRecenteredNoiseOnMesh P τ θ n ω) k =
      P.noise (τ k) ω - P.noise (τ 0) ω -
        ∑ i ∈ Finset.range k, (τ (i+1) - τ i) • θ i ω := by
  rw [← Finset.sum_range_sub (fun i => P.noise (τ i) ω) k, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hk)]
  simp only [predictablyRecenteredNoiseOnMesh, gaussianRecenter,
    Real.coe_toNNReal _ (sub_nonneg.mpr (hτ (Nat.le_succ i))), noiseIncrement]
  ext <;> rfl

private theorem measurable_predictablyRecenteredNoiseOnMesh {P : PhaseModel}
    (hP : IsBrownianNoise P) {τ : ℕ → ℝ} {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (τ i)) _ (θ i)) (n : ℕ) :
    Measurable (predictablyRecenteredNoiseOnMesh P τ θ n) := by
  apply Measurable.of_eval
  intro i
  exact measurable_gaussianRecenter _
    ((hθ i).mono (noisePast_le_space hP _) le_rfl) ((hP.1 _).sub (hP.1 _))

theorem withDensity_zeroPredictableTilt (P : PhaseModel) (τ : ℕ → ℝ) (n : ℕ) :
    P.law.withDensity (brownianPredictableTiltDensity P τ 0 n) = P.law := by
  have h : brownianPredictableTiltDensity P τ 0 n = 1 := by
    funext ω
    simp [brownianPredictableTiltDensity, gaussianPlanarTilt]
  rw [h, withDensity_one]

/-- Under the limit likelihood, subtracting the integrated tilt coefficient
gives the same finite-dimensional laws as the original Brownian driver
on the closed time horizon. -/
theorem hasLaw_recenteredBrownianUniformTilt_finite {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => θ t ω) (Icc 0 T))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    {D : P.Sample → ℝ} (hD : Measurable D) (hDPos : 0 ≤ᵐ[P.law] D)
    (hDen : TendstoInMeasure P.law (brownianUniformPredictableTiltRealDensity P T θ) atTop D)
    {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, s i ∈ Icc 0 T) :
    HasLaw (fun ω i => P.noise (s i) ω - ∫ u in 0..s i, θ u ω)
      (P.law.map (fun ω i => P.noise (s i) ω))
      (P.law.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let τ (n : ℕ) := phaseEulerUniformGrid 0 T n
  let Θ (n : ℕ) := brownianUniformPredictableTiltCoeff P T θ n
  let k (n : ℕ) (i : Fin m) := brownianUniformTiltPrefix T (s i) n
  let F (n : ℕ) (v : Fin n → ℝ × ℝ) (i : Fin m) := brownianMeshPrefixSum v (k n i)
  let x (n : ℕ) := F n ∘ predictablyRecenteredNoiseOnMesh P (τ n) (Θ n) n
  let y (n : ℕ) := F n ∘ predictablyRecenteredNoiseOnMesh P (τ n) 0 n
  have hΘ (n i : ℕ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P (τ n i)) _ (Θ n i) :=
    measurable_brownianUniformPredictableTiltCoeff_past hT hθ n i
  have hZero (n i : ℕ) :
      @Measurable P.Sample (ℝ × ℝ) (noisePast P (τ n i)) _ ((0 : ℕ → P.Sample → ℝ × ℝ) i) :=
    measurable_const
  have hτ (n : ℕ) : Monotone (τ n) := monotone_phaseEulerUniformGrid hT n
  have hF (n : ℕ) : Measurable (F n) :=
    Measurable.of_eval (fun i => measurable_brownianMeshPrefixSum n (k n i))
  have hx (n : ℕ) : Measurable (x n) :=
    (hF n).comp (measurable_predictablyRecenteredNoiseOnMesh hP (hΘ n) n)
  have hy (n : ℕ) : Measurable (y n) :=
    (hF n).comp (measurable_predictablyRecenteredNoiseOnMesh hP (hZero n) n)
  have hLaw (n : ℕ) : HasLaw (x n) (P.law.map (y n))
      (P.law.withDensity (fun ω => ENNReal.ofReal
        (brownianUniformPredictableTiltRealDensity P T θ n ω))) := by
    refine ⟨(hx n).aemeasurable, ?_⟩
    have hTilt := measurePreserving_predictablyRecenteredNoiseOnMesh hP (hτ n) (hΘ n) n
    have hRef := measurePreserving_predictablyRecenteredNoiseOnMesh hP (hτ n) (hZero n) n
    rw [withDensity_zeroPredictableTilt] at hRef
    rw [ofReal_brownianUniformPredictableTiltRealDensity]
    dsimp only [x, y]
    rw [← Measure.map_map (hF n) hTilt.measurable, hTilt.map_eq,
      ← Measure.map_map (hF n) hRef.measurable, hRef.map_eq]
  have hk (n : ℕ) (i : Fin m) : k n i ≤ n := brownianUniformTiltPrefix_le T (s i) n
  have h0 (n : ℕ) : τ n 0 = 0 := phaseEulerUniformGrid_zero 0 T n
  have hApproxX (n : ℕ) (ω : P.Sample) (i : Fin m) : x n ω i =
      P.noise (τ n (k n i)) ω - P.noise 0 ω -
        ∑ j ∈ Finset.range (k n i), (τ n (j+1) - τ n j) • θ (τ n j) ω := by
    change brownianMeshPrefixSum (predictablyRecenteredNoiseOnMesh P (τ n) (Θ n) n ω) (k n i) = _
    rw [brownianMeshPrefixSum_recentered P (hτ n) (Θ n) ω (hk n i), h0]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_range.mp hj).trans_le (hk n i)
    simp only [Θ, brownianUniformPredictableTiltCoeff, ite_eq_left hji, τ]
  have hApproxY (n : ℕ) (ω : P.Sample) (i : Fin m) : y n ω i =
      P.noise (τ n (k n i)) ω - P.noise 0 ω := by
    change brownianMeshPrefixSum (predictablyRecenteredNoiseOnMesh P (τ n) 0 n ω) (k n i) = _
    rw [brownianMeshPrefixSum_recentered P (hτ n) 0 ω (hk n i), h0]
    simp
  have hGrid (i : Fin m) : Tendsto (fun n => τ n (k n i)) atTop (𝓝 (s i)) :=
    tendsto_brownianUniformTiltPrefix_grid hT (hs i)
  have hObs : ∀ᵐ ω ∂P.law, Tendsto (fun n => x n ω) atTop
      (𝓝 (fun i => P.noise (s i) ω - ∫ u in 0..s i, θ u ω)) := by
    filter_upwards [hP.2.1, hCont] with ω hω hθω
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [hApproxX, hω.2, sub_zero]
    exact ((hω.1.tendsto _).comp (hGrid i)).sub (tendsto_brownianUniformTiltPrefix_riemann hT (hs i) hθω)
  have hRef : ∀ᵐ ω ∂P.law, Tendsto (fun n => y n ω) atTop (𝓝 (fun i => P.noise (s i) ω)) := by
    filter_upwards [hP.2.1] with ω hω
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [hApproxY, hω.2, sub_zero]
    exact (hω.1.tendsto _).comp (hGrid i)
  apply hasLaw_withRealDensity_eq_limit_reference_of_L2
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
  · exact hRef

end SineBetaMom

end
