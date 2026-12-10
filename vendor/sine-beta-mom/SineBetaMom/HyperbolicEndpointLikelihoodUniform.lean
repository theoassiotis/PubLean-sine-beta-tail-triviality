module

public import SineBetaMom.HyperbolicEndpointLikelihoodMeshError
public import SineBetaMom.BrownianTiltPathGrid
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace SineBetaMom

noncomputable def hyperbolicEndpointSourceHeight (P : PhaseModel) (δ t : ℝ) (ω : P.Sample) : ℝ :=
  Real.exp ((P.noise t ω).2-(δ+1/2)*t)

theorem hyperbolicEndpointSourceHeight_pos (P : PhaseModel) (δ t : ℝ) (ω : P.Sample) :
    0 < hyperbolicEndpointSourceHeight P δ t ω := Real.exp_pos _

theorem hyperbolicEndpointSourceHeight_step (P : PhaseModel) (δ t s : ℝ) (ω : P.Sample) :
    hyperbolicEndpointSourceHeight P δ s ω =
      hyperbolicEndpointSourceHeight P δ t ω *
        Real.exp ((noiseIncrement P t s ω).2-(δ+1/2)*(s-t)) := by
  unfold hyperbolicEndpointSourceHeight
  rw [← Real.exp_add]
  congr 1
  change _ = (P.noise t ω).2-(δ+1/2)*t +
    ((P.noise s ω).2-(P.noise t ω).2-(δ+1/2)*(s-t))
  ring

noncomputable def hyperbolicEndpointHorizontalFreezeError (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (δ t s : ℝ) (ω : P.Sample) : ℝ :=
  (X s ω-X t ω)/(hyperbolicEndpointSourceHeight P δ t ω) -
    (noiseIncrement P t s ω).1

noncomputable def hyperbolicEndpointSourceShift (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  hyperbolicEndpointShift q δ (X t ω) (hyperbolicEndpointSourceHeight P δ t ω)

noncomputable def hyperbolicEndpointSourceLikelihood (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  hyperbolicEndpointWeight q δ (X t ω) (hyperbolicEndpointSourceHeight P δ t ω) /
    hyperbolicEndpointWeight q δ 0 1

theorem measurable_hyperbolicEndpointSourceHeight_past {P : PhaseModel}
    (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (h0 : ∀ ω, P.noise 0 ω = (0,0)) :
    @Measurable P.Sample ℝ (noisePast P t) _ (hyperbolicEndpointSourceHeight P δ t) := by
  have hInc := (measurable_noiseIncrement_past P ht (le_refl t)).snd
  have hEq : (fun ω => (noiseIncrement P 0 t ω).2) = fun ω => (P.noise t ω).2 := by
    funext ω
    change (P.noise t ω).2-(P.noise 0 ω).2 = _
    rw [h0]
    simp
  rw [hEq] at hInc
  exact Real.continuous_exp.measurable.comp (hInc.sub measurable_const)

theorem measurable_hyperbolicEndpointSourceShift_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (ht : 0 ≤ t) (q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : @Measurable P.Sample ℝ (noisePast P t) _ (X t)) :
    @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _
      (hyperbolicEndpointSourceShift P X q δ t) := by
  let _ : MeasurableSpace P.Sample := noisePast P t
  have hY := measurable_hyperbolicEndpointSourceHeight_past δ ht h0
  unfold hyperbolicEndpointSourceShift hyperbolicEndpointShift hyperbolicEndpointThetaX
    hyperbolicEndpointThetaY hyperbolicEndpointLogSlopeX hyperbolicEndpointLogSlopeY
    hyperbolicEndpointRadiusSq
  fun_prop

theorem measurable_hyperbolicEndpointSourceLikelihood {P : PhaseModel} (hP : IsBrownianNoise P)
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (hX : Measurable (X t)) (q δ : ℝ) :
    Measurable (hyperbolicEndpointSourceLikelihood P X q δ t) := by
  have hY : Measurable (hyperbolicEndpointSourceHeight P δ t) :=
    Real.continuous_exp.measurable.comp ((hP.1 t).snd.sub measurable_const)
  unfold hyperbolicEndpointSourceLikelihood hyperbolicEndpointWeight hyperbolicEndpointRadiusSq
  fun_prop

theorem hyperbolicEndpointSourceLikelihood_pos (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) :
    0 < hyperbolicEndpointSourceLikelihood P X q δ t ω :=
  div_pos (hyperbolicEndpointWeight_pos q δ _
    (hyperbolicEndpointSourceHeight_pos P δ t ω))
    (hyperbolicEndpointWeight_pos q δ 0 (by norm_num))

theorem abs_hyperbolicEndpointSourceShift_fst_le (P : PhaseModel) (X : ℝ → P.Sample → ℝ)
    (q δ t : ℝ) (ω : P.Sample) :
    |(hyperbolicEndpointSourceShift P X q δ t ω).1| ≤ |δ|+|δ+1| :=
  (abs_hyperbolicEndpointTheta_le (hyperbolicEndpointSourceHeight_pos P δ t ω)).1

/-- On every fixed initial interval, the normalized predictable Gaussian
product converges to the exact stopped endpoint likelihood. The only
stochastic integral estimates used here are the square-sum and bounded
predictable linear sum estimates for the frozen horizontal error. -/
theorem tendstoInMeasure_hyperbolicEndpointSourceLikelihood
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0) (q δ : ℝ)
    (hSquare : let τ := phaseEulerUniformGrid 0 T
      TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
        (hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1)) ω)^2)
        atTop (fun _ => 0))
    (hLinear : let τ := phaseEulerUniformGrid 0 T
      TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
        (hyperbolicEndpointSourceShift P X q δ (τ n j) ω).1 *
          hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1)) ω)
        atTop (fun _ => 0)) :
    TendstoInMeasure P.law
      (brownianUniformPredictableTiltRealDensity P T (hyperbolicEndpointSourceShift P X q δ))
      atTop (hyperbolicEndpointSourceLikelihood P X q δ T) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let τ := phaseEulerUniformGrid 0 T
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let w (n : ℕ) : ℝ := T/(n : ℝ)
  let θ := hyperbolicEndpointSourceShift P X q δ
  let Y := hyperbolicEndpointSourceHeight P δ
  let e (n j : ℕ) := hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1))
  let D := hyperbolicEndpointSourceLikelihood P X q δ T
  let Q (n : ℕ) (i : Fin 3) (j : ℕ) (ω : P.Sample) :=
    hyperbolicEndpointLikelihoodQuadraticCoeff q δ (X (τ n j) ω) (Y (τ n j) ω) i
  let Qsum (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, ∑ i : Fin 3,
    Q n i j ω * brownianQuadraticFeature i (w n) (Z n j ω)
  let Esum (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (θ (τ n j) ω).1 * e n j ω
  let score (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n,
    brownianLogTiltScore (w n) (θ (τ n j) ω) (Z n j ω)
  let S (n j : ℕ) (ω : P.Sample) := |(Z n j ω).1|+|(Z n j ω).2|
  let E (n j : ℕ) (ω : P.Sample) := |e n j ω|+|δ+1/2| * w n
  have hτ₀ (n j : ℕ) : 0 ≤ τ n j := by dsimp [τ,phaseEulerUniformGrid]; positivity
  have hXₘ (t : ℝ) (ht : 0 ≤ t) : Measurable (X t) := (hX t ht).mono (noisePast_le_space hP t) le_rfl
  have hYₘ (t : ℝ) : Measurable (Y t) :=
    Real.continuous_exp.measurable.comp ((hP.1 t).snd.sub measurable_const)
  have hZₘ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have heₘ (n j : ℕ) : Measurable (e n j) :=
    ((((hXₘ _ (hτ₀ n (j+1))).sub (hXₘ _ (hτ₀ n j))).div (hYₘ _))).sub (hZₘ n j).fst
  have hθ (t : ℝ) (ht : 0 ≤ t) : @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t) :=
    measurable_hyperbolicEndpointSourceShift_past ht q δ h0 (hX t ht)
  have hQ (n : ℕ) (i : Fin 3) (j : ℕ) :
      @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (Q n i j) := by
    let _ : MeasurableSpace P.Sample := noisePast P (τ n j)
    have hXp := hX (τ n j) (hτ₀ n j)
    have hYp := measurable_hyperbolicEndpointSourceHeight_past δ (hτ₀ n j) h0
    have hθp := (hθ (τ n j) (hτ₀ n j)).snd
    fin_cases i
    · change Measurable (fun ω => hyperbolicEndpointStepQuadraticDiagonal δ
        ((q-X (τ n j) ω)/(Y (τ n j) ω)))
      unfold hyperbolicEndpointStepQuadraticDiagonal
      fun_prop
    · change Measurable (fun ω => hyperbolicEndpointStepQuadraticCross δ
        ((q-X (τ n j) ω)/(Y (τ n j) ω)))
      unfold hyperbolicEndpointStepQuadraticCross
      fun_prop
    · change Measurable (fun ω => ((θ (τ n j) ω).2-(2*δ+1))/2 -
        hyperbolicEndpointStepQuadraticDiagonal δ ((q-X (τ n j) ω)/(Y (τ n j) ω)))
      unfold hyperbolicEndpointStepQuadraticDiagonal
      fun_prop
  have hQL : TendstoInMeasure P.law Qsum atTop (fun _ => 0) := by
    have hBound (n : ℕ) (i : Fin 3) (j : ℕ) : ∀ᵐ ω ∂P.law,
        ‖Q n i j ω‖ ≤ hyperbolicEndpointLikelihoodCoeffBound δ :=
      Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_hyperbolicEndpointLikelihoodQuadraticCoeff_le (Real.exp_pos _) i
    simpa only [Qsum,w,sub_zero] using tendstoInMeasure_brownianQuadraticMesh_uniform hP hT Q hQ hBound
  have hEQL : TendstoInMeasure P.law (fun n ω => Esum n ω+Qsum n ω) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_add_real hLinear hQL
  obtain ⟨C,hC,hRem⟩ := exists_abs_hyperbolicEndpointLogWeight_global_remainder δ
  let M := hyperbolicEndpointLikelihoodCoeffBound δ
  let Cub (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (S n j ω+E n j ω)^3
  let Bil (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (2*S n j ω+E n j ω)*E n j ω
  have hSm (n j : ℕ) : Measurable (S n j) :=
    (continuous_abs.measurable.comp (hZₘ n j).fst).add
      (continuous_abs.measurable.comp (hZₘ n j).snd)
  have hEm (n j : ℕ) : Measurable (E n j) :=
    (continuous_abs.measurable.comp (heₘ n j)).add measurable_const
  have hCm (n : ℕ) : AEMeasurable (Cub n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => ((hSm n j).add (hEm n j)).pow_const 3).aemeasurable
  have hBm (n : ℕ) : AEMeasurable (Bil n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => ((measurable_const.mul (hSm n j)).add (hEm n j)).mul
      (hEm n j)).aemeasurable
  have hApp : TendstoInMeasure P.law Cub atTop (fun _ => 0) ∧
      TendstoInMeasure P.law Bil atTop (fun _ => 0) := by
    simpa only [Cub,Bil,S,E,w,sub_zero] using
      tendstoInMeasure_brownianUniformMesh_perturbation hP hT (δ+1/2) e heₘ hSquare
  have hDom : TendstoInMeasure P.law (fun n ω => C*Cub n ω+(3*M)*Bil n ω)
      atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real_pair hCm hBm hApp.1 hApp.2
      (φ := fun p => C*p.1+(3*M)*p.2) (by fun_prop)
    simpa only [mul_zero,add_zero] using ht
  have hLog : TendstoInMeasure P.law (fun n ω => Real.log (D ω)-(score n ω+Esum n ω+Qsum n ω))
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_eventually_le hDom
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    filter_upwards [hX0] with ω hXω
    let L (j : ℕ) := Real.log (hyperbolicEndpointWeight q δ (X (τ n (j+1)) ω) (Y (τ n (j+1)) ω) /
      hyperbolicEndpointWeight q δ (X (τ n j) ω) (Y (τ n j) ω))
    have hLsum : ∑ j ∈ Finset.range n, L j = Real.log (D ω) := by
      have hTel := sum_log_hyperbolicEndpointWeight_ratio q δ (fun j => X (τ n j) ω)
        (fun j => Y (τ n j) ω) (fun _ => Real.exp_pos _) n
      have h0' : Y 0 ω = 1 := by simp [Y,hyperbolicEndpointSourceHeight,h0]
      simpa only [τ,phaseEulerUniformGrid_zero,phaseEulerUniformGrid_last _ _ hn,hXω,h0',D,
        hyperbolicEndpointSourceLikelihood] using hTel
    have hStep (j : ℕ) : |L j-(brownianLogTiltScore (w n) (θ (τ n j) ω) (Z n j ω) +
        (θ (τ n j) ω).1*e n j ω + ∑ i : Fin 3, Q n i j ω * brownianQuadraticFeature i (w n) (Z n j ω))| ≤
          C*(S n j ω+E n j ω)^3+(3*M)*((2*S n j ω+E n j ω)*E n j ω) := by
      have hDt : 0 ≤ w n := div_nonneg hT (Nat.cast_nonneg _)
      have ht : τ n (j+1)-τ n j = w n := by simp [τ,w,phaseEulerUniformGrid_step]
      have hXstep : X (τ n (j+1)) ω = X (τ n j) ω + Y (τ n j) ω*((Z n j ω).1+e n j ω) := by
        change X (τ n (j+1)) ω = X (τ n j) ω + Y (τ n j) ω*((Z n j ω).1 +
          ((X (τ n (j+1)) ω-X (τ n j) ω)/Y (τ n j) ω-(Z n j ω).1))
        have hYn : Y (τ n j) ω ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hYn]
        ring
      have hYstep : Y (τ n (j+1)) ω =
          Y (τ n j) ω*Real.exp ((Z n j ω).2-(δ+1/2)*w n) := by
        rw [← ht]
        exact hyperbolicEndpointSourceHeight_step _ _ _ _ _
      unfold L
      rw [hXstep,hYstep]
      have hy : 0 < Y (τ n j) ω := Real.exp_pos _
      simpa only [θ,Q,Y,hyperbolicEndpointSourceShift,S,E,M,mul_assoc,Prod.mk.eta] using
        abs_hyperbolicEndpointLikelihoodStep_error_le hC.le hRem hy
          (Z n j ω).1 (Z n j ω).2 (e n j ω) hDt
    rw [← hLsum]
    unfold score Esum Qsum Cub Bil
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (Finset.sum_le_sum fun j _ => hStep j)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact le_abs_self _
  have hResid : TendstoInMeasure P.law (fun n ω => Real.log (D ω)-score n ω) atTop (fun _ => 0) := by
    refine (tendstoInMeasure_zero_add_real hLog hEQL).congr ?_ EventuallyEq.rfl
    intro n
    exact Eventually.of_forall fun ω => by ring
  have hScore : TendstoInMeasure P.law score atTop (fun ω => Real.log (D ω)) := by
    rw [tendstoInMeasure_iff_norm] at hResid ⊢
    intro ε hε
    simpa only [sub_zero,Real.norm_eq_abs,abs_sub_comm] using hResid ε hε
  have hScoreM (n : ℕ) : AEMeasurable (score n) P.law := by
    apply Measurable.aemeasurable
    exact Finset.measurable_fun_sum _ fun j _ => by
      have hΘ := (hθ (τ n j) (hτ₀ n j)).mono (noisePast_le_space hP _) le_rfl
      have hInc := hZₘ n j
      unfold brownianLogTiltScore
      fun_prop
  have hDensity := tendstoInMeasure_map_continuous_real hScoreM hScore Real.continuous_exp
  refine hDensity.congr ?_ (Eventually.of_forall fun ω =>
    Real.exp_log (hyperbolicEndpointSourceLikelihood_pos P X q δ T ω))
  intro n
  apply Eventually.of_forall
  intro ω
  unfold brownianUniformPredictableTiltRealDensity
  rw [toReal_brownianPredictableTiltDensity_eq_exp (monotone_phaseEulerUniformGrid hT n)]
  apply congrArg Real.exp
  apply Finset.sum_congr rfl
  intro j hj
  simp only [brownianUniformPredictableTiltCoeff, Finset.mem_range.mp hj, ite_true,
    τ, phaseEulerUniformGrid_step, w, sub_zero, θ, Z]

end SineBetaMom

end
