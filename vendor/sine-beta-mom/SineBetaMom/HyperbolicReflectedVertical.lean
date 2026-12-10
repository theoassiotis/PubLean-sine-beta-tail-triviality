module

public import SineBetaMom.HyperbolicReflectedVerticalBase
public import SineBetaMom.HyperbolicReflectedVerticalPrefix
public import SineBetaMom.BrownianTiltPathRotation
import SineBetaMom.CJGaussianPrefixProbability
import SineBetaMom.ZetaPositivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

/-- The vertical coordinate of the reflected centered increment is a
scalar linear combination of the exact Gaussian log score, the original
vertical increment, and the cell length. -/
theorem hyperbolicReflectedRotation_step_snd_eq_score {q δ x y : ℝ} (hy : 0 < y)
    (dt : ℝ) (z : ℝ × ℝ) :
    let u := (q-x)/y
    let θ := hyperbolicEndpointShift q δ x y
    (δ+1)*(brownianPlanarOrthogonal true (hyperbolicRotationCos u) (hyperbolicRotationSin u)
      (z-dt • θ)).2 =
      brownianLogTiltScore dt θ z - δ*z.2 - (δ+1/2)*dt := by
  intro u θ
  have h := hyperbolicEndpointShift_eq_rotation (q := q) (δ := δ) (x := x) hy
  change hyperbolicEndpointThetaX q δ x y = (δ+1)*hyperbolicRotationSin u ∧
    hyperbolicEndpointThetaY q δ x y = δ-(δ+1)*hyperbolicRotationCos u at h
  have h1 : (z - dt • θ).1 = z.1 - dt * θ.1 := rfl
  have h2 : (z - dt • θ).2 = z.2 - dt * θ.2 := rfl
  simp only [brownianPlanarOrthogonal, ↓reduceIte, brownianLogTiltScore]
  rw [h1, h2]
  have hX : θ.1 = (δ+1)*hyperbolicRotationSin u := h.1
  have hY : θ.2 = δ-(δ+1)*hyperbolicRotationCos u := h.2
  rw [hX, hY]
  linear_combination (-dt*(δ+1)^2/2) * hyperbolicRotationCos_sq_add_sin_sq u

/-- Summing the reflected vertical cell identity gives the prefix Gaussian
log score minus the original vertical Brownian and time terms. -/
theorem hyperbolicReflectedSourceVerticalEvaluations_eq_score
    (P : PhaseModel) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) (X : ℝ → P.Sample → ℝ) (q δ : ℝ)
    {m : ℕ} (s : Fin m → ℝ) (n : ℕ) (ω : P.Sample) (j : Fin m) :
    let k := brownianUniformTiltPrefix T (s j) n
    let t := phaseEulerUniformGrid 0 T n k
    (δ+1)* (predictablyRotatedBrownianUniformTiltEvaluations P T
      (hyperbolicEndpointSourceShift P X q δ) true
      (hyperbolicReflectedSourceRotationCos P X q δ T)
      (hyperbolicReflectedSourceRotationSin P X q δ T) s n ω j).2 =
      hyperbolicEndpointSourceLogScore P X q δ T n k ω - δ*(P.noise t ω).2 - (δ+1/2)*t := by
  intro k t
  let τ := phaseEulerUniformGrid 0 T n
  let z (i : ℕ) := noiseIncrement P (τ i) (τ (i+1)) ω
  let θ (i : ℕ) := hyperbolicEndpointSourceShift P X q δ (τ i) ω
  let c (i : ℕ) := hyperbolicReflectedSourceRotationCos P X q δ T n i ω
  let r (i : ℕ) := hyperbolicReflectedSourceRotationSin P X q δ T n i ω
  have hCell (i : ℕ) : (δ+1)*(brownianPlanarOrthogonal true (c i) (r i) (z i-(T/(n:ℝ)) • θ i)).2 =
      brownianLogTiltScore (T/(n:ℝ)) (θ i) (z i) - δ*(z i).2 - (δ+1/2)*(T/(n:ℝ)) :=
    hyperbolicReflectedRotation_step_snd_eq_score
      (hyperbolicEndpointSourceHeight_pos P δ (τ i) ω) (T/(n:ℝ)) (z i)
  rw [predictablyRotatedBrownianUniformTiltEvaluations_eq_sum P hT]
  change (δ+1)*(∑ i ∈ Finset.range k, brownianPlanarOrthogonal true (c i) (r i)
    (z i-(T/(n:ℝ)) • θ i)).2 = _
  simp only [Prod.snd_sum, Finset.mul_sum, hCell, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hz : ∑ i ∈ Finset.range k, (z i).2 = (P.noise t ω).2 := by
    change (∑ i ∈ Finset.range k, ((P.noise (τ (i+1)) ω).2-(P.noise (τ i) ω).2)) = _
    have hτ0 : τ 0 = 0 := phaseEulerUniformGrid_zero _ _ _
    rw [Finset.sum_range_sub (fun i => (P.noise (τ i) ω).2) k, hτ0, h0]
    exact sub_zero _
  have hdt : ∑ _i ∈ Finset.range k, T/(n:ℝ) = t := by
    simp [t, phaseEulerUniformGrid, nsmul_eq_mul]
  rw [hz, hdt]
  rfl

private theorem log_hyperbolicEndpointSourceLikelihood_eq_vertical (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) :
    Real.log (hyperbolicEndpointSourceLikelihood P X q δ t ω) =
      (δ+1)*hyperbolicReflectedSourceVerticalDriver P X q δ t ω +
        δ*(P.noise t ω).2 + (δ+1/2)*t := by
  unfold hyperbolicEndpointSourceLikelihood
  rw [log_hyperbolicEndpointWeight_normalized_eq_reflected (hyperbolicEndpointSourceHeight_pos P δ t ω)]
  simp only [hyperbolicReflectedSourceVerticalDriver, hyperbolicEndpointSourceHeight, Real.log_exp]
  ring

/-- The second coordinate of the recentered, predictably reflected mesh
converges to the Brownian driver recovered from the reflected height. -/
theorem tendstoInMeasure_hyperbolicReflectedSourceVerticalDriver
    {P : PhaseModel} (hP : IsBrownianNoise P) (h0 : ∀ ω, P.noise 0 ω = (0,0))
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hX0 : ∀ᵐ ω ∂P.law, X 0 ω = 0)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (q δ : ℝ) (hδ : δ+1 ≠ 0)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω)))
    {m : ℕ} {s : Fin m → ℝ} (j : Fin m) (hs : s j ∈ Icc 0 T) :
    TendstoInMeasure P.law (fun n ω =>
      (predictablyRotatedBrownianUniformTiltEvaluations P T
        (hyperbolicEndpointSourceShift P X q δ) true
        (hyperbolicReflectedSourceRotationCos P X q δ T)
        (hyperbolicReflectedSourceRotationSin P X q δ T) s n ω j).2)
      atTop (hyperbolicReflectedSourceVerticalDriver P X q δ (s j)) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0:ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let k := brownianUniformTiltPrefix T (s j)
  let τ (n : ℕ) := phaseEulerUniformGrid 0 T n (k n)
  let R (n : ℕ) (ω : P.Sample) := (predictablyRotatedBrownianUniformTiltEvaluations P T
    (hyperbolicEndpointSourceShift P X q δ) true (hyperbolicReflectedSourceRotationCos P X q δ T)
    (hyperbolicReflectedSourceRotationSin P X q δ T) s n ω j).2
  let V := hyperbolicReflectedSourceVerticalDriver P X q δ
  let D (n : ℕ) := hyperbolicEndpointSourceLikelihood P X q δ (τ n)
  let score (n : ℕ) := hyperbolicEndpointSourceLogScore P X q δ T n (k n)
  change TendstoInMeasure P.law R atTop (V (s j))
  have hError : TendstoInMeasure P.law (fun n ω => Real.log (D n ω)-score n ω) atTop (fun _ => 0) :=
    tendstoInMeasure_hyperbolicEndpointSourceLogScore_prefix_error hP h0 hT hX hX0 q δ hLeft
      (fun n => brownianUniformTiltPrefix_le T (s j) n)
  have hPoint (n : ℕ) (ω : P.Sample) :
      (δ+1)*(R n ω-V (τ n) ω) = score n ω-Real.log (D n ω) := by
    have hScore : (δ+1)*R n ω = score n ω-δ*(P.noise (τ n) ω).2-(δ+1/2)*τ n :=
      hyperbolicReflectedSourceVerticalEvaluations_eq_score P h0 hT X q δ s n ω j
    have hD : Real.log (D n ω) = (δ+1)*V (τ n) ω+δ*(P.noise (τ n) ω).2+(δ+1/2)*τ n :=
      log_hyperbolicEndpointSourceLikelihood_eq_vertical P X q δ (τ n) ω
    linear_combination hScore+hD
  have hLocal : TendstoInMeasure P.law (fun n ω => R n ω-V (τ n) ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hError ⊢
    simp only [sub_zero, Real.norm_eq_abs] at hError ⊢
    intro ε hε
    have hε' := mul_pos (abs_pos.mpr hδ) hε
    apply (hError (|δ+1| * ε) hε').congr
    intro n
    congr 1
    ext ω
    change |δ+1| * ε ≤ |Real.log (D n ω)-score n ω| ↔ ε ≤ |R n ω-V (τ n) ω|
    rw [abs_sub_comm (Real.log (D n ω)), ← hPoint, abs_mul]
    exact mul_le_mul_iff_right₀ (abs_pos.mpr hδ)
  have hτ (n : ℕ) : τ n ∈ Icc 0 T :=
    phaseEulerUniformGrid_mem_Icc_zero hT (brownianUniformTiltPrefix_le T (s j) n)
  have hVgrid : TendstoInMeasure P.law (fun n ω => V (τ n) ω) atTop (V (s j)) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (measurable_hyperbolicReflectedSourceVerticalDriver hP
        ((hX _ (hτ n).1).mono (noisePast_le_space hP _) le_rfl) q δ).aestronglyMeasurable
    · filter_upwards [hCont, hP.2.1] with ω hXω hBω
      exact (continuousOn_hyperbolicReflectedSourceVerticalDriver hXω hBω.1 q δ _ hs).tendsto.comp
        (tendsto_inf.mpr ⟨tendsto_brownianUniformTiltPrefix_grid hT hs,
          tendsto_principal.mpr (Eventually.of_forall hτ)⟩)
  have hGridDiff : TendstoInMeasure P.law (fun n ω => V (τ n) ω-V (s j) ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hVgrid ⊢
    simpa only [sub_zero] using hVgrid
  have hDiff := (tendstoInMeasure_zero_add_real hLocal hGridDiff).congr
    (fun n => Eventually.of_forall fun ω => sub_add_sub_cancel (R n ω) (V (τ n) ω) (V (s j) ω))
    EventuallyEq.rfl
  rw [tendstoInMeasure_iff_norm] at hDiff ⊢
  simpa only [sub_zero] using hDiff

end SineBetaMom

end
