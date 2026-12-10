module

public import SineBetaMom.HyperbolicReflectedRotationHorizontalStep
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SineBetaMom

noncomputable def hyperbolicReflectedSourceHorizontal (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  hyperbolicReflectedRotationX q (X t ω) (hyperbolicEndpointSourceHeight P δ t ω)

noncomputable def hyperbolicReflectedSourceHeight (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  hyperbolicReflectedRotationY q (X t ω) (hyperbolicEndpointSourceHeight P δ t ω)

noncomputable def hyperbolicReflectedSourceDisplacement (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) : ℝ :=
  (q-X t ω)/(hyperbolicEndpointSourceHeight P δ t ω)

noncomputable def hyperbolicReflectedSourceGaussianStep (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t s : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  let u := hyperbolicReflectedSourceDisplacement P X q δ t ω
  brownianPlanarOrthogonal true (hyperbolicRotationCos u) (hyperbolicRotationSin u)
    (gaussianRecenter (Real.toNNReal (s-t)) (hyperbolicEndpointSourceShift P X q δ t ω)
      (noiseIncrement P t s ω))

noncomputable def hyperbolicReflectedSourceNormalizedHorizontalStep (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t s : ℝ) (ω : P.Sample) : ℝ :=
  (hyperbolicReflectedSourceHorizontal P X q δ s ω -
    hyperbolicReflectedSourceHorizontal P X q δ t ω) /
      hyperbolicReflectedSourceHeight P X q δ t ω

theorem continuous_hyperbolicRotationCos : Continuous hyperbolicRotationCos := by
  unfold hyperbolicRotationCos
  fun_prop (disch := intro u; positivity)

theorem continuous_hyperbolicRotationSin : Continuous hyperbolicRotationSin := by
  unfold hyperbolicRotationSin
  fun_prop (disch := intro u; positivity)

theorem abs_hyperbolicRotationCos_le (u : ℝ) : |hyperbolicRotationCos u| ≤ 1 := by
  apply (abs_le).mpr
  have h := hyperbolicRotationCos_sq_add_sin_sq u
  constructor <;> nlinarith [sq_nonneg (hyperbolicRotationSin u)]

theorem continuous_hyperbolicRotationHorizontalQuadraticCoeff (i : Fin 3) :
    Continuous (fun u => hyperbolicRotationHorizontalQuadraticCoeff u i) := by
  have hD : Continuous hyperbolicRotationDenominator := by
    have hEq : hyperbolicRotationDenominator = fun u : ℝ => (u : ℂ)+Complex.I := by
      funext u
      apply Complex.ext <;> simp [hyperbolicRotationDenominator]
    rw [hEq]
    exact Complex.continuous_ofReal.add continuous_const
  have hT : Continuous hyperbolicRotationComplexMultiplier :=
    (continuous_star.comp hD).div hD hyperbolicRotationDenominator_ne
  have hQ : Continuous hyperbolicRotationComplexQuadratic :=
    hT.neg.div hD hyperbolicRotationDenominator_ne
  have hRe := Complex.continuous_re.comp hQ
  have hIm := Complex.continuous_im.comp hQ
  fin_cases i
  · exact hRe
  · exact continuous_const.mul hIm
  · exact (continuous_hyperbolicRotationSin.div_const 2).sub hRe

theorem measurable_hyperbolicReflectedSourceDisplacement_past {P : PhaseModel}
    {X : ℝ → P.Sample → ℝ} {t : ℝ} (ht : 0 ≤ t) (q δ : ℝ)
    (h0 : ∀ ω, P.noise 0 ω = (0,0))
    (hX : @Measurable P.Sample ℝ (noisePast P t) _ (X t)) :
    @Measurable P.Sample ℝ (noisePast P t) _
      (hyperbolicReflectedSourceDisplacement P X q δ t) :=
  (measurable_const.sub hX).div (measurable_hyperbolicEndpointSourceHeight_past δ ht h0)

/-- Uniform sums of the reflected horizontal displacement can be replaced
by the exact recentered orthogonal Gaussian steps, even against bounded
predictable weights. This includes masked prefixes and truncated heights. -/
theorem tendstoInMeasure_hyperbolicReflectedSourceHorizontal_meshError
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    (F : ℕ → ℕ → P.Sample → ℝ)
    (hF : ∀ n j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid 0 T n j)) _ (F n j))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ n j ω, |F n j ω| ≤ M) :
    let τ := phaseEulerUniformGrid 0 T
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, F n j ω *
      (hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω -
        (hyperbolicReflectedSourceGaussianStep P X q δ (τ n j) (τ n (j+1)) ω).1))
      atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  intro τ
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let Y := hyperbolicEndpointSourceHeight P δ
  let u := hyperbolicReflectedSourceDisplacement P X q δ
  let A (n j : ℕ) (ω : P.Sample) := hyperbolicRotationCos (u (τ n j) ω)
  let dt (n : ℕ) := T/(n:ℝ)
  let e (n j : ℕ) := hyperbolicEndpointHorizontalFreezeError P X δ (τ n j) (τ n (j+1))
  let S (n j : ℕ) (ω : P.Sample) := |(Z n j ω).1|+|(Z n j ω).2|
  let E (n j : ℕ) (ω : P.Sample) := |e n j ω| + |δ+1/2| * dt n
  let R (n j : ℕ) (ω : P.Sample) :=
    hyperbolicReflectedSourceNormalizedHorizontalStep P X q δ (τ n j) (τ n (j+1)) ω -
      (hyperbolicReflectedSourceGaussianStep P X q δ (τ n j) (τ n (j+1)) ω).1
  let K (n : ℕ) (i : Fin 3) (j : ℕ) (ω : P.Sample) :=
    hyperbolicRotationHorizontalQuadraticCoeff (u (τ n j) ω) i
  let Q (n j : ℕ) (ω : P.Sample) := ∑ i : Fin 3, K n i j ω *
    brownianQuadraticFeature i (dt n) (Z n j ω)
  let L (n j : ℕ) (ω : P.Sample) := A n j ω * e n j ω
  have hdt (n : ℕ) : 0 ≤ dt n := div_nonneg hT (Nat.cast_nonneg _)
  have hτ (n j : ℕ) : 0 ≤ τ n j := by
    dsimp [τ,phaseEulerUniformGrid]
    positivity
  have hτstep (n j : ℕ) : τ n (j+1)-τ n j = dt n := by
    simpa only [τ,dt,sub_zero] using phaseEulerUniformGrid_step 0 T n j
  have hU (n j : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (u (τ n j)) :=
    measurable_hyperbolicReflectedSourceDisplacement_past (hτ n j) q δ h0 (hX _ (hτ n j))
  have hA (n j : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (A n j) :=
    continuous_hyperbolicRotationCos.measurable.comp (hU n j)
  obtain ⟨hSquare,hLinear⟩ := hyperbolicEndpointHorizontalFreezeError_limits hP hT hLeft
  have hL : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, F n j ω * L n j ω)
      atTop (fun _ => 0) := by
    have h := hLinear (fun n j ω => F n j ω * A n j ω) (fun n j => (hF n j).mul (hA n j))
      hM (fun n j ω => by
        rw [abs_mul]
        exact (mul_le_mul (hBound n j ω) (abs_hyperbolicRotationCos_le _) (abs_nonneg _) hM).trans_eq
          (mul_one M))
    simpa only [L,mul_assoc] using h
  have hQ : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, F n j ω * Q n j ω)
      atTop (fun _ => 0) := by
    let G (n : ℕ) (i : Fin 3) (j : ℕ) (ω : P.Sample) := F n j ω * K n i j ω
    have hG (n : ℕ) (i : Fin 3) (j : ℕ) :
        @Measurable P.Sample ℝ (noisePast P (τ n j)) _ (G n i j) :=
      (hF n j).mul ((continuous_hyperbolicRotationHorizontalQuadraticCoeff i).measurable.comp (hU n j))
    have hGb (n : ℕ) (i : Fin 3) (j : ℕ) : ∀ᵐ ω ∂P.law, ‖G n i j ω‖ ≤ M*2 :=
      Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,show G n i j ω = F n j ω * K n i j ω from rfl,abs_mul]
        exact mul_le_mul (hBound n j ω) (abs_hyperbolicRotationHorizontalQuadraticCoeff_le _ i)
          (abs_nonneg _) hM
    simpa only [Q,Finset.mul_sum,← mul_assoc,G,dt,sub_zero] using
      tendstoInMeasure_brownianQuadraticMesh_uniform hP hT G hG hGb
  have hYₘ (t : ℝ) : Measurable (Y t) :=
    Real.continuous_exp.measurable.comp ((hP.1 t).snd.sub measurable_const)
  have hXM (n j : ℕ) : Measurable (X (τ n j)) := (hX _ (hτ n j)).mono (noisePast_le_space hP _) le_rfl
  have hZₘ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have heₘ (n j : ℕ) : Measurable (e n j) :=
    (((hXM n (j+1)).sub (hXM n j)).div (hYₘ _)).sub (hZₘ n j).fst
  have hSm (n j : ℕ) : Measurable (S n j) :=
    (continuous_abs.measurable.comp (hZₘ n j).fst).add
      (continuous_abs.measurable.comp (hZₘ n j).snd)
  have hEm (n j : ℕ) : Measurable (E n j) :=
    (continuous_abs.measurable.comp (heₘ n j)).add measurable_const
  let Cub (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (S n j ω+E n j ω)^3
  let Bil (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (2*S n j ω+E n j ω)*E n j ω
  have hCm (n : ℕ) : AEMeasurable (Cub n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => ((hSm n j).add (hEm n j)).pow_const 3).aemeasurable
  have hBm (n : ℕ) : AEMeasurable (Bil n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => ((measurable_const.mul (hSm n j)).add (hEm n j)).mul
      (hEm n j)).aemeasurable
  have hApp : TendstoInMeasure P.law Cub atTop (fun _ => 0) ∧
      TendstoInMeasure P.law Bil atTop (fun _ => 0) := by
    simpa only [Cub,Bil,S,E,dt,sub_zero] using
      tendstoInMeasure_brownianUniformMesh_perturbation hP hT (δ+1/2) e heₘ hSquare
  have hDom : TendstoInMeasure P.law (fun n ω => M*(20*Cub n ω+6*Bil n ω)) atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real_pair hCm hBm hApp.1 hApp.2
      (φ := fun p => M*(20*p.1+6*p.2)) (by fun_prop)
    simpa only [mul_zero,add_zero] using ht
  have hR : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      F n j ω*(R n j ω - (L n j ω+Q n j ω))) atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_le_on_small_envelope (d := (1/16:ℝ)^3)
      (by norm_num) hApp.1 hDom
    intro n
    apply Eventually.of_forall
    intro ω hSmall
    have hSn (j : ℕ) : 0 ≤ S n j ω := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hEn (j : ℕ) : 0 ≤ E n j ω := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hdt n))
    have hCell (j : ℕ) (hj : j ∈ Finset.range n) : S n j ω+E n j ω ≤ 1/16 := by
      have h := (Finset.single_le_sum (fun k _ => pow_nonneg (add_nonneg (hSn k) (hEn k)) 3) hj).trans hSmall
      exact (pow_le_pow_iff_left₀ (add_nonneg (hSn j) (hEn j)) (by norm_num) (by decide)).mp h
    have hStep (j : ℕ) (hj : j ∈ Finset.range n) :
        |R n j ω-(L n j ω+Q n j ω)| ≤ 20*(S n j ω+E n j ω)^3 +
            6*((2*S n j ω+E n j ω)*E n j ω) := by
      have hy : 0 < Y (τ n j) ω := Real.exp_pos _
      have hXstep : X (τ n (j+1)) ω = X (τ n j) ω + Y (τ n j) ω*((Z n j ω).1+e n j ω) := by
        change X (τ n (j+1)) ω = X (τ n j) ω + Y (τ n j) ω*((Z n j ω).1 +
          ((X (τ n (j+1)) ω-X (τ n j) ω)/Y (τ n j) ω-(Z n j ω).1))
        field_simp [hy.ne']
        ring
      have hYstep : Y (τ n (j+1)) ω =
          Y (τ n j) ω*Real.exp ((Z n j ω).2-(δ+1/2)*dt n) := by
        rw [← hτstep n j]
        exact hyperbolicEndpointSourceHeight_step _ _ _ _ _
      unfold R hyperbolicReflectedSourceNormalizedHorizontalStep hyperbolicReflectedSourceHorizontal
        hyperbolicReflectedSourceHeight
      change hyperbolicEndpointSourceHeight P δ (τ n (j+1)) ω = _ at hYstep
      rw [hXstep,hYstep]
      have htaylor := abs_hyperbolicReflectedRotationX_step_error_le
        (q := q) (δ := δ) (x := X (τ n j) ω) (w := (Z n j ω).1) (v := (Z n j ω).2)
        (e := e n j ω) hy (hdt n) (hCell j hj)
      dsimp only at htaylor
      have hEq (x r l q : ℝ) : x-r-(l+q) = x-(r+l+q) := by ring
      rw [hEq]
      simpa only [L,Q,A,K,u,hyperbolicReflectedSourceDisplacement,
        hyperbolicReflectedSourceGaussianStep,hyperbolicEndpointSourceShift,hτstep,S,E,Prod.mk.eta]
        using htaylor
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range n, M*(20*(S n j ω+E n j ω)^3 +
            6*((2*S n j ω+E n j ω)*E n j ω)) := Finset.sum_le_sum fun j hj => by
        rw [abs_mul]
        exact mul_le_mul (hBound n j ω) (hStep j hj) (abs_nonneg _) hM
      _ = M*(20*Cub n ω+6*Bil n ω) := by
        simp only [Cub,Bil,← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ _ := le_abs_self _
  refine (tendstoInMeasure_zero_add_real hR (tendstoInMeasure_zero_add_real hL hQ)).congr ?_
    EventuallyEq.rfl
  intro n
  apply Eventually.of_forall
  intro ω
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SineBetaMom

end
