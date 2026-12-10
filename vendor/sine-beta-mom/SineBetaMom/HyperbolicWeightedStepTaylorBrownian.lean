module

public import SineBetaMom.HyperbolicWeightedStepTaylor
public import SineBetaMom.HyperbolicWeightedStepTaylorComponents
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SineBetaMom

/-- Brownian increments can be rescaled by a common finite path envelope.
With a square-small remainder, the cubic Taylor and quadratic replacement
masses of the resulting frame increments vanish in probability. -/
theorem tendstoInMeasure_brownianFrameTaylorErrors_of_approx
    {P : PhaseModel} (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    (v w : ℕ → ℕ → P.Sample → E)
    (hv : ∀ n j, AEMeasurable (v n j) P.law) (hw : ∀ n j, AEMeasurable (w n j) P.law)
    (hBound : ∀ᵐ ω ∂P.law, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n →
      ‖w n j ω‖ ≤ C*‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖)
    (hErr : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ‖v n j ω-w n j ω‖^2)
      atTop (fun _ => 0)) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ‖v n j ω‖^3) atTop (fun _ => 0) ∧
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖)
      atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0:ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let Z (n j : ℕ) := noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1))
  let Q (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, ((Z n j ω).1^2+(Z n j ω).2^2)
  have hZ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have hQ (n : ℕ) : AEMeasurable (Q n) P.law := Finset.aemeasurable_fun_sum _ fun j _ =>
    ((hZ n j).fst.pow_const 2 |>.add ((hZ n j).snd.pow_const 2)).aemeasurable
  have hSq (x : ℝ × ℝ) : ‖x‖^2 ≤ x.1^2+x.2^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |x.1| |x.2| with h | h
    · rw [max_eq_right h,sq_abs]
      nlinarith only [sq_nonneg x.1]
    · rw [max_eq_left h,sq_abs]
      nlinarith only [sq_nonneg x.2]
  refine tendstoInMeasure_normTaylorErrors_of_approx v w Z hv hw (fun n j => (hZ n j).aemeasurable)
    hBound hQ (tendstoInMeasure_brownianUniformMesh_energy hP hab)
    (fun n => Eventually.of_forall fun ω => Finset.sum_le_sum fun j _ => hSq (Z n j ω))
    (tendstoInMeasure_brownianNoise_uniform_cube hP hab) hErr

/-- The squared mass of the centered vertical quadratic variation
increments is small. This uses only the Brownian cubic mesh bound
and the squared deterministic mesh widths. -/
theorem tendstoInMeasure_brownianVerticalCenteredSquare_sq
    {P : PhaseModel} (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      ((noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω).2^2 -
        (b-a)/(n:ℝ))^2) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0:ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  let Z (n j : ℕ) := noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1))
  let C (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, ‖Z n j ω‖^3
  let w (n : ℕ) := (b-a)/(n:ℝ)
  let S (n : ℕ) (_ : P.Sample) := ∑ _j ∈ Finset.range n, (w n)^2
  let R (n : ℕ) (ω : P.Sample) := 2*((1+C n ω)*C n ω+S n ω)
  have hCm (n : ℕ) : AEMeasurable (C n) P.law := Finset.aemeasurable_fun_sum _ fun j _ =>
    (((hP.1 _).sub (hP.1 _)).norm.pow_const 3).aemeasurable
  have hC : TendstoInMeasure P.law C atTop (fun _ => 0) :=
    tendstoInMeasure_brownianNoise_uniform_cube hP hab
  have hS : TendstoInMeasure P.law S atTop (fun _ => 0) := tendstoInMeasure_sum_uniformWidth_sq a b
  have hR : TendstoInMeasure P.law R atTop (fun _ => 0) := by
    simpa only [mul_zero,add_zero] using
      tendstoInMeasure_map_continuous_real_pair hCm (fun _ => aemeasurable_const) hC hS
        (φ := fun p => 2*((1+p.1)*p.1+p.2)) (by fun_prop)
  apply tendstoInMeasure_zero_of_abs_eventually_le hR
  apply Eventually.of_forall
  intro n
  apply Eventually.of_forall
  intro ω
  change |∑ j ∈ Finset.range n, ((Z n j ω).2^2-w n)^2| ≤ |R n ω|
  have hR0 : 0 ≤ R n ω := by
    have hC0 : 0 ≤ C n ω := Finset.sum_nonneg fun _ _ => by positivity
    have hS0 : 0 ≤ S n ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold R
    positivity
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _),abs_of_nonneg hR0]
  unfold R S
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hLoc : ‖Z n j ω‖ ≤ 1+‖Z n j ω‖^3 := by
    rcases le_total ‖Z n j ω‖ (1:ℝ) with h | h
    · linarith only [h,pow_nonneg (norm_nonneg (Z n j ω)) 3]
    · refine (le_self_pow₀ h (by norm_num : (3:ℕ) ≠ 0)).trans ?_
      linarith
  have hSingle : ‖Z n j ω‖^3 ≤ C n ω :=
    Finset.single_le_sum (fun k _ => pow_nonneg (norm_nonneg (Z n k ω)) 3) hj
  have h4 : ‖Z n j ω‖^4 ≤ (1+C n ω)*‖Z n j ω‖^3 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hLoc.trans (add_le_add le_rfl hSingle)) (by positivity)
  have hVert : ((Z n j ω).2^2)^2 ≤ ‖Z n j ω‖^4 := by
    have h := pow_le_pow_left₀ (norm_nonneg (Z n j ω).2) (norm_snd_le (Z n j ω)) 2
    rw [Real.norm_eq_abs,sq_abs] at h
    simpa only [← pow_mul,show (2:ℕ)*2 = 4 by decide] using
      pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith only [h4,hVert,sq_nonneg ((Z n j ω).2^2+w n)]

end SineBetaMom

end
