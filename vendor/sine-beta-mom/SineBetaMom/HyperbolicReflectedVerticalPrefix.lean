module

public import SineBetaMom.HyperbolicEndpointLikelihoodBrownian
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

/-- The Gaussian log tilt accumulated on the first `k` cells of a uniform mesh. -/
noncomputable def hyperbolicEndpointSourceLogScore (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ T : ℝ) (n k : ℕ) (ω : P.Sample) : ℝ :=
  let τ := phaseEulerUniformGrid 0 T n
  ∑ j ∈ Finset.range k, brownianLogTiltScore (T/(n:ℝ))
    (hyperbolicEndpointSourceShift P X q δ (τ j) ω) (noiseIncrement P (τ j) (τ (j+1)) ω)

private theorem sum_range_mask {E : Type*} [AddCommMonoid E] {k n : ℕ}
    (hk : k ≤ n) (F : ℕ → E) :
    (∑ j ∈ Finset.range n, if j < k then F j else 0) = ∑ j ∈ Finset.range k, F j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hj => ⟨hj.trans_le hk, hj⟩⟩

/-- The Gaussian log score at any deterministic mesh prefix approximates the
exact log likelihood evaluated at the same grid time. -/
theorem tendstoInMeasure_hyperbolicEndpointSourceLogScore_prefix_error
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0) (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) :
    TendstoInMeasure P.law (fun n ω =>
      Real.log (hyperbolicEndpointSourceLikelihood P X q δ (phaseEulerUniformGrid 0 T n (k n)) ω) -
      hyperbolicEndpointSourceLogScore P X q δ T n (k n) ω) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let τ := phaseEulerUniformGrid 0 T
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let w (n : ℕ) : ℝ := T/(n : ℝ)
  let θ := hyperbolicEndpointSourceShift P X q δ
  let Y := hyperbolicEndpointSourceHeight P δ
  let e (n j : ℕ) := hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1))
  let Q (n : ℕ) (i : Fin 3) (j : ℕ) (ω : P.Sample) :=
    hyperbolicEndpointLikelihoodQuadraticCoeff q δ (X (τ n j) ω) (Y (τ n j) ω) i
  let Qsum (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range (k n), ∑ i : Fin 3,
    Q n i j ω * brownianQuadraticFeature i (w n) (Z n j ω)
  let Esum (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range (k n), (θ (τ n j) ω).1 * e n j ω
  let score (n : ℕ) := hyperbolicEndpointSourceLogScore P X q δ T n (k n)
  let D (n : ℕ) := hyperbolicEndpointSourceLikelihood P X q δ (τ n (k n))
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
    let Qmask (n : ℕ) (i : Fin 3) (j : ℕ) (ω : P.Sample) :=
      if j < k n then Q n i j ω else 0
    have hQmask (n : ℕ) (i : Fin 3) (j : ℕ) :
        @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (Qmask n i j) := by
      by_cases h : j < k n
      · simpa only [Qmask, ite_eq_left h] using hQ n i j
      · simpa only [Qmask, ite_eq_right h] using
          (show @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (fun _ => 0) from measurable_const)
    have hQmb (n : ℕ) (i : Fin 3) (j : ℕ) : ∀ᵐ ω ∂P.law,
        ‖Qmask n i j ω‖ ≤ hyperbolicEndpointLikelihoodCoeffBound δ := by
      by_cases h : j < k n
      · simpa only [Qmask, ite_eq_left h] using hBound n i j
      · simp [Qmask, h, (hyperbolicEndpointLikelihoodCoeffBound_pos δ).le]
    refine (tendstoInMeasure_brownianQuadraticMesh_uniform hP hT Qmask hQmask hQmb).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [sub_zero]
    change (∑ j ∈ Finset.range n, ∑ i : Fin 3,
      Qmask n i j ω * brownianQuadraticFeature i (T/(n:ℝ)) (Z n j ω)) = Qsum n ω
    unfold Qsum
    rw [← sum_range_mask (hk n) (fun j => ∑ i : Fin 3,
      Q n i j ω * brownianQuadraticFeature i (w n) (Z n j ω))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < k n <;> simp [Qmask, h, w]
  obtain ⟨hSquare, hWeighted⟩ := hyperbolicEndpointHorizontalFreezeError_limits hP hT hLeft
  let F (n j : ℕ) (ω : P.Sample) :=
    if j < k n then (θ (τ n j) ω).1 else 0
  have hF (n j : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (F n j) := by
    by_cases h : j < k n
    · simpa only [F, ite_eq_left h] using (hθ (τ n j) (hτ₀ n j)).fst
    · simpa only [F, ite_eq_right h] using
        (show @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (fun _ => 0) from measurable_const)
  have hFb (n j : ℕ) (ω : P.Sample) : |F n j ω| ≤ |δ|+|δ+1| := by
    by_cases h : j < k n
    · simpa only [F, ite_eq_left h, θ] using abs_hyperbolicEndpointSourceShift_fst_le P X q δ (τ n j) ω
    · simp [F, h, add_nonneg (abs_nonneg δ) (abs_nonneg (δ+1))]
  have hLinear : TendstoInMeasure P.law Esum atTop (fun _ => 0) := by
    refine (hWeighted F hF (add_nonneg (abs_nonneg δ) (abs_nonneg (δ+1))) hFb).congr
      (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    change (∑ j ∈ Finset.range n, F n j ω * e n j ω) = Esum n ω
    unfold Esum
    rw [← sum_range_mask (hk n)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < k n <;> simp [F, h]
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
  have hLog : TendstoInMeasure P.law (fun n ω => Real.log (D n ω)-(score n ω+Esum n ω+Qsum n ω))
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_eventually_le hDom
    apply Eventually.of_forall
    intro n
    filter_upwards [hX0] with ω hXω
    let L (j : ℕ) := Real.log (hyperbolicEndpointWeight q δ (X (τ n (j+1)) ω) (Y (τ n (j+1)) ω) /
      hyperbolicEndpointWeight q δ (X (τ n j) ω) (Y (τ n j) ω))
    have hLsum : ∑ j ∈ Finset.range (k n), L j = Real.log (D n ω) := by
      have hTel := sum_log_hyperbolicEndpointWeight_ratio q δ (fun j => X (τ n j) ω)
        (fun j => Y (τ n j) ω) (fun _ => Real.exp_pos _) (k n)
      have h0' : Y 0 ω = 1 := by simp [Y,hyperbolicEndpointSourceHeight,h0]
      simpa only [τ,phaseEulerUniformGrid_zero,hXω,h0',D,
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
    unfold score hyperbolicEndpointSourceLogScore Esum Qsum Cub Bil
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hStep j).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hk n)) (fun j _ _ => ?_)).trans ?_
    · have hM0 : 0 ≤ M := (hyperbolicEndpointLikelihoodCoeffBound_pos δ).le
      have hS0 : 0 ≤ S n j ω := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hE0 : 0 ≤ E n j ω :=
        add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg hT (Nat.cast_nonneg n)))
      exact add_nonneg (mul_nonneg hC.le (pow_nonneg (add_nonneg hS0 hE0) _))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hM0)
          (mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hS0) hE0) hE0))
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact le_abs_self _
  refine (tendstoInMeasure_zero_add_real hLog hEQL).congr ?_ EventuallyEq.rfl
  intro n
  exact Eventually.of_forall fun ω => by
    change Real.log (D n ω)-(score n ω+Esum n ω+Qsum n ω)+(Esum n ω+Qsum n ω) =
      Real.log (D n ω)-score n ω
    ring

end SineBetaMom

end
