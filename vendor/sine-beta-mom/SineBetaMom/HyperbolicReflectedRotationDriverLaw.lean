module

public import SineBetaMom.HyperbolicReflectedRotationHorizontalDriver
public import SineBetaMom.HyperbolicReflectedVertical
public import SineBetaMom.BrownianAdaptedIntegralExistence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

noncomputable def hyperbolicReflectedSourceDrift (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  δ * (hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).2

noncomputable def hyperbolicReflectedSourceHorizontalDriver (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ : ℝ) (I : ℝ → P.Sample → ℝ) (s : ℝ) (ω : P.Sample) : ℝ :=
  I s ω - ∫ t in 0..s, hyperbolicReflectedSourceDrift P X q δ t ω

theorem hyperbolicReflectedSourceGaussianStep_fst_eq_drift {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} (q δ : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (ω : P.Sample) :
    (hyperbolicReflectedSourceGaussianStep P X q δ t s ω).1 =
      (hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).1 * (noiseIncrement P t s ω).1 +
      (hyperbolicReflectedSourceHorizontalCoeff P X q δ t ω).2 * (noiseIncrement P t s ω).2 -
        (s-t)*hyperbolicReflectedSourceDrift P X q δ t ω :=
  hyperbolicReflectedSourceGaussianStep_fst q δ ht hts ω

theorem tendstoInMeasure_hyperbolicReflectedSourceHorizontalDriver_of_prefix
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (q δ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) {I : ℝ → P.Sample → ℝ}
    (hI : let τ := phaseEulerUniformGrid 0 T
      let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
      TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
        ((F (τ n j) ω).1 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
          (F (τ n j) ω).2 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2))
        atTop (I s)) :
    let τ := phaseEulerUniformGrid 0 T
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
      (hyperbolicReflectedSourceGaussianStep P X q δ (τ n j) (τ n (j+1)) ω).1)
      atTop (hyperbolicReflectedSourceHorizontalDriver P X q δ I s) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  intro τ
  let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
  let G := hyperbolicReflectedSourceDrift P X q δ
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let k := brownianUniformTiltPrefix T s
  let U (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range (k n),
    ((F (τ n j) ω).1*(Z n j ω).1+(F (τ n j) ω).2*(Z n j ω).2)
  let V (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range (k n),
    (τ n (j+1)-τ n j) * G (τ n j) ω
  have hF (t : ℝ) : Measurable (F t) :=
    (measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX).mono
      (noisePast_le_space hP t) le_rfl
  have hZ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have hU (n : ℕ) : AEMeasurable (U n) P.law := (Finset.measurable_fun_sum _ fun j _ =>
    (((hF _).fst).mul (hZ n j).fst).add (((hF _).snd).mul (hZ n j).snd)).aemeasurable
  have hV (n : ℕ) : AEMeasurable (V n) P.law := (Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (measurable_const.mul (hF _).snd)).aemeasurable
  have hLimV : TendstoInMeasure P.law V atTop (fun ω => ∫ t in 0..s, G t ω) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hV n).aestronglyMeasurable)
    filter_upwards [hCont,hP.2.1] with ω hω hn
    have hG : ContinuousOn (fun t => G t ω) (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_hyperbolicReflectedSourceHorizontalCoeff q δ hω hn.1).snd
    simpa only [V,smul_eq_mul] using tendsto_brownianUniformTiltPrefix_riemann hT hs hG
  have hUV := tendstoInMeasure_map_continuous_real_pair hU hV hI hLimV
    (φ := fun p => p.1-p.2) (by fun_prop)
  refine hUV.congr ?_ EventuallyEq.rfl
  intro n
  apply Eventually.of_forall
  intro ω
  change U n ω - V n ω = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact (hyperbolicReflectedSourceGaussianStep_fst_eq_drift q δ
    (phaseEulerUniformGrid_mem_Icc_zero hT
      ((Finset.mem_range.mp hj).le.trans (brownianUniformTiltPrefix_le T s n))).1
    (monotone_phaseEulerUniformGrid hT n (Nat.le_succ j)) ω).symm

/-- The two actual limiting reflected drivers have the original Brownian
finite-dimensional laws under the actual stopped likelihood. -/
theorem hasLaw_hyperbolicReflectedSourceDrivers_finite_of_prefix
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (q δ : ℝ) (hδ : δ+1 ≠ 0)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    {I : ℝ → P.Sample → ℝ}
    (hI : let τ := phaseEulerUniformGrid 0 T
      let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
      ∀ s ∈ Icc 0 T, TendstoInMeasure P.law (fun n ω =>
        ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
          ((F (τ n j) ω).1 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
            (F (τ n j) ω).2 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2))
        atTop (I s))
    {m : ℕ} {s : Fin m → ℝ} (hs : ∀ j, s j ∈ Icc 0 T) :
    HasLaw (fun ω j => (hyperbolicReflectedSourceHorizontalDriver P X q δ I (s j) ω,
      hyperbolicReflectedSourceVerticalDriver P X q δ (s j) ω))
        (P.law.map (fun ω j => P.noise (s j) ω))
        (P.law.withDensity (fun ω => ENNReal.ofReal (hyperbolicEndpointSourceLikelihood P X q δ T ω))) := by
  let : IsProbabilityMeasure P.law := (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let θ := hyperbolicEndpointSourceShift P X q δ
  let c := hyperbolicReflectedSourceRotationCos P X q δ T
  let r := hyperbolicReflectedSourceRotationSin P X q δ T
  let Z := predictablyRotatedBrownianUniformTiltEvaluations P T θ true c r s
  have hθ (t : ℝ) (ht : t ∈ Icc 0 T) :
      @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t) :=
    measurable_hyperbolicEndpointSourceShift_past ht.1 q δ h0 (hX t ht.1)
  have hBound (t : ℝ) (_ : t ∈ Icc 0 T) : ∀ᵐ ω ∂P.law,
      (θ t ω).1^2+(θ t ω).2^2 ≤ (|δ|+|δ+1|)^2 :=
    Eventually.of_forall fun ω => hyperbolicEndpointTheta_sq_sum_le
      (hyperbolicEndpointSourceHeight_pos P δ t ω)
  have hc := measurable_hyperbolicReflectedSourceRotationCos_past h0 hT hX q δ
  have hr := measurable_hyperbolicReflectedSourceRotationSin_past h0 hT hX q δ
  have hUnit (n j : ℕ) : ∀ᵐ ω ∂P.law, c n j ω^2+r n j ω^2 = 1 :=
    Eventually.of_forall fun ω => hyperbolicReflectedSourceRotationCos_sq_add_sin_sq P X q δ T n j ω
  have hD := measurable_hyperbolicEndpointSourceLikelihood hP
    ((hX T hT).mono (noisePast_le_space hP T) le_rfl) q δ
  have hDpos : 0 ≤ᵐ[P.law] hyperbolicEndpointSourceLikelihood P X q δ T :=
    Eventually.of_forall fun ω => (hyperbolicEndpointSourceLikelihood_pos P X q δ T ω).le
  have hDen := tendstoInMeasure_hyperbolicEndpointSourceLikelihood_of_horizontal hP h0 hT hX hX0 q δ hLeft
  apply hasLaw_predictablyRotatedBrownianUniformTilt_finite hP hT (sq_nonneg _)
    hθ hBound hD hDpos hDen true hc hr hUnit hs
  apply tendstoInMeasure_pi_fintype
  intro j
  apply tendstoInMeasure_prodMk
  · have hL := tendstoInMeasure_hyperbolicReflectedSourceHorizontalDriver_of_prefix
      hP h0 hT hX hCont q δ (hs j) (hI _ (hs j))
    refine hL.congr ?_ EventuallyEq.rfl
    intro n
    apply Eventually.of_forall
    intro ω
    let τ := phaseEulerUniformGrid 0 T n
    let k := brownianUniformTiltPrefix T (s j) n
    let U (i : ℕ) := hyperbolicReflectedSourceGaussianStep P X q δ (τ i) (τ (i+1)) ω
    let V (i : ℕ) := brownianPlanarOrthogonal true (c n i ω) (r n i ω)
      (noiseIncrement P (τ i) (τ (i+1)) ω - (T/(n:ℝ)) • θ (τ i) ω)
    change (∑ i ∈ Finset.range k, (U i).1) = (Z n ω j).1
    have hZ : Z n ω j = ∑ i ∈ Finset.range k, V i :=
      predictablyRotatedBrownianUniformTiltEvaluations_eq_sum P hT θ true c r s n ω j
    have hCell (i : ℕ) : U i = V i := by
      have ht : τ (i+1)-τ i = T/(n:ℝ) := by simp [τ,phaseEulerUniformGrid_step]
      unfold U V hyperbolicReflectedSourceGaussianStep
      rw [ht]
      simp only [gaussianRecenter,Real.coe_toNNReal _ (div_nonneg hT (Nat.cast_nonneg _))]
      rfl
    rw [hZ,show (∑ i ∈ Finset.range k, V i).1 = ∑ i ∈ Finset.range k, (V i).1 from
      map_sum (AddMonoidHom.fst ℝ ℝ) _ _]
    exact Finset.sum_congr rfl fun i _ => congrArg Prod.fst (hCell i)
  · exact tendstoInMeasure_hyperbolicReflectedSourceVerticalDriver hP h0 hT hX hX0 hCont q δ hδ hLeft j (hs j)

end SineBetaMom

end
