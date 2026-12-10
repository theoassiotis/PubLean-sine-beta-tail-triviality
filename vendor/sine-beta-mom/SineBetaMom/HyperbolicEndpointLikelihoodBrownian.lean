module

public import SineBetaMom.HyperbolicEndpointLikelihoodUniform
public import SineBetaMom.HyperbolicWeightedStepExistence
public import SineBetaMom.HyperbolicWeightedStepMesh
public import SineBetaMom.BrownianTiltPathLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

/-- The actual normalized increments of a horizontal weighted process agree
with the generic raw Brownian integral on all deterministic nonnegative intervals. -/
theorem ae_eq_hyperbolicEndpointHorizontalFreezeError
    {P : PhaseModel} {δ : ℝ} {X : ℝ → P.Sample → ℝ}
    {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P (δ+1/2) J)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    hyperbolicEndpointHorizontalFreezeError P X δ a b =ᵐ[P.law]
      hyperbolicWeightedStepError P J a b := by
  filter_upwards [tendstoInMeasure_ae_unique (hLeft a b ha hab) (hJ a b hab)] with ω hω
  exact congrArg (fun z => z-(noiseIncrement P a b ω).1) hω

/-- Uniform-grid errors of the actual weighted horizontal path, including
predictable tests which can depend on both Brownian coordinates. -/
theorem hyperbolicEndpointHorizontalFreezeError_limits
    {P : PhaseModel} (hP : IsBrownianNoise P) {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → P.Sample → ℝ} {δ : ℝ}
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω))) :
    let τ := phaseEulerUniformGrid 0 T
    let e (n j : ℕ) := hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1))
    (TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (e n j ω)^2)
      atTop (fun _ => 0)) ∧
    (∀ (F : ℕ → ℕ → P.Sample → ℝ),
      (∀ n j, @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (F n j)) →
      ∀ {R : ℝ}, 0 ≤ R → (∀ n j ω, |F n j ω| ≤ R) →
        TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, F n j ω * e n j ω)
          atTop (fun _ => 0)) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  intro τ e
  obtain ⟨J,hJ,_⟩ := exists_hyperbolicNormalizedLeftLimit hP (δ+1/2)
  have hτ (n j : ℕ) : 0 ≤ τ n j := by
    dsimp [τ,phaseEulerUniformGrid]
    positivity
  have hEq (n j : ℕ) : hyperbolicWeightedStepError P J (τ n j) (τ n (j+1)) =ᵐ[P.law]
      e n j :=
    (ae_eq_hyperbolicEndpointHorizontalFreezeError hJ hLeft (hτ n j)
      (monotone_phaseEulerUniformGrid hT n (Nat.le_succ j))).symm
  constructor
  · refine (tendstoInMeasure_hyperbolicWeightedStepError_sum_sq hP hT hJ).congr ?_ EventuallyEq.rfl
    intro n
    filter_upwards [ae_all_iff.mpr (hEq n)] with ω hω
    exact Finset.sum_congr rfl fun j _ => congrArg (fun e => e^2) (hω j)
  · intro F hF R hR hFb
    refine (tendstoInMeasure_hyperbolicWeightedStepError_weighted hP hT hJ F hF hR hFb).congr ?_
      EventuallyEq.rfl
    intro n
    filter_upwards [ae_all_iff.mpr (hEq n)] with ω hω
    exact Finset.sum_congr rfl fun j _ => congrArg (fun e => F n j ω * e) (hω j)

/-- The genuine weighted Brownian horizontal process supplies the two
error limits needed to approximate the stopped endpoint density. -/
theorem tendstoInMeasure_hyperbolicEndpointSourceLikelihood_of_horizontal
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0) (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω))) :
    TendstoInMeasure P.law
      (brownianUniformPredictableTiltRealDensity P T (hyperbolicEndpointSourceShift P X q δ))
      atTop (hyperbolicEndpointSourceLikelihood P X q δ T) := by
  let τ := phaseEulerUniformGrid 0 T
  let F (n j : ℕ) (ω : P.Sample) := (hyperbolicEndpointSourceShift P X q δ (τ n j) ω).1
  have hτ (n j : ℕ) : 0 ≤ τ n j := by
    dsimp [τ,phaseEulerUniformGrid]
    positivity
  have hF (n j : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (F n j) :=
    (measurable_hyperbolicEndpointSourceShift_past (hτ n j) q δ h0 (hX _ (hτ n j))).fst
  obtain ⟨hSquare,hLinear⟩ := hyperbolicEndpointHorizontalFreezeError_limits hP hT hLeft
  exact tendstoInMeasure_hyperbolicEndpointSourceLikelihood hP h0 hT hX hX0 q δ hSquare
    (hLinear F hF (add_nonneg (abs_nonneg δ) (abs_nonneg (δ+1)))
      (fun n j ω => abs_hyperbolicEndpointSourceShift_fst_le P X q δ (τ n j) ω))

theorem continuousOn_hyperbolicEndpointSourceShift
    {P : PhaseModel} {X : ℝ → P.Sample → ℝ} {T : ℝ} {ω : P.Sample}
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hB : Continuous (fun t => P.noise t ω)) (q δ : ℝ) :
    ContinuousOn (fun t => hyperbolicEndpointSourceShift P X q δ t ω) (Icc 0 T) := by
  let Y (t : ℝ) := hyperbolicEndpointSourceHeight P δ t ω
  let u (t : ℝ) := (q-X t ω)/Y t
  have hY : Continuous Y := by
    unfold Y hyperbolicEndpointSourceHeight
    exact Real.continuous_exp.comp (hB.snd.sub (continuous_const.mul continuous_id))
  have hu : ContinuousOn u (Icc 0 T) := (continuousOn_const.sub hX).div hY.continuousOn
    (fun t _ => (Real.exp_pos _).ne')
  have hDen : ∀ t ∈ Icc (0:ℝ) T, 1+(u t)^2 ≠ 0 := fun t _ => (by positivity : 0 < 1+(u t)^2).ne'
  have hD : ContinuousOn (fun t => 1+(u t)^2) (Icc 0 T) := continuousOn_const.add (hu.pow 2)
  have hXc : ContinuousOn (fun t => 2*(δ+1)*u t/(1+(u t)^2)) (Icc 0 T) :=
    (continuousOn_const.mul hu).div hD hDen
  have hYc : ContinuousOn (fun t => 2*δ+1-2*(δ+1)/(1+(u t)^2)) (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.div hD hDen)
  apply (hXc.prodMk hYc).congr
  intro t _
  exact Prod.ext (hyperbolicEndpointTheta_eq_normalized (q := q) (δ := δ) (x := X t ω)
    (hyperbolicEndpointSourceHeight_pos P δ t ω)).1
    (hyperbolicEndpointTheta_eq_normalized (q := q) (δ := δ) (x := X t ω)
      (hyperbolicEndpointSourceHeight_pos P δ t ω)).2

/-- The continuous recentered driver has the exact same finite laws under
the full stopped endpoint likelihood. -/
theorem hasLaw_hyperbolicEndpointSource_recentered_finite
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0) (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, s i ∈ Icc 0 T) :
    HasLaw (fun ω i => P.noise (s i) ω -
        ∫ u in 0..s i, hyperbolicEndpointSourceShift P X q δ u ω)
      (P.law.map (fun ω i => P.noise (s i) ω))
      (P.law.withDensity (fun ω => ENNReal.ofReal (hyperbolicEndpointSourceLikelihood P X q δ T ω))) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  apply hasLaw_recenteredBrownianUniformTilt_finite hP hT (sq_nonneg (|δ|+|δ+1|))
  · exact fun t ht => measurable_hyperbolicEndpointSourceShift_past ht.1 q δ h0 (hX t ht.1)
  · filter_upwards [hCont,hP.2.1] with ω hXω hBω
    exact continuousOn_hyperbolicEndpointSourceShift hXω hBω.1 q δ
  · exact fun _ _ => Eventually.of_forall fun ω =>
      hyperbolicEndpointTheta_sq_sum_le (hyperbolicEndpointSourceHeight_pos P δ _ ω)
  · exact measurable_hyperbolicEndpointSourceLikelihood hP
      ((hX T hT).mono (noisePast_le_space hP T) le_rfl) q δ
  · exact Eventually.of_forall fun ω => (hyperbolicEndpointSourceLikelihood_pos P X q δ T ω).le
  · exact tendstoInMeasure_hyperbolicEndpointSourceLikelihood_of_horizontal hP h0 hT hX hX0 q δ hLeft
  · exact hs

end SineBetaMom

end
