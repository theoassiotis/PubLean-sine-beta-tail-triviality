module

public import SineBetaMom.ReversedCanonicalStochasticResidualAlgebra
public import SineBetaMom.HyperbolicWeightedStepTaylorBrownian
public import SineBetaMom.HyperbolicWeightedStepMesh

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The Brownian linear part of an exact canonical frame step. -/
def reversedCanonicalStochasticNoiseVector (p w : ℝ × ℝ) : ℝ × ℝ :=
  w.1 • canonicalPhaseReversedNoiseOne p+w.2 • canonicalPhaseReversedNoiseTwo p

/-- The exact geometric transport makes the frame Taylor costs small.
The finite-variation bound is a finite pathwise constant; it need not
have any moments. -/
theorem tendstoInMeasure_reversedCanonicalStochasticFrameTaylorErrors
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {a b δ : ℝ} (hab : a ≤ b) (p : ℝ → P.Sample → ℝ × ℝ)
    (f : ℕ → ℕ → P.Sample → ℝ × ℝ) {J : ℝ → ℝ → P.Sample → ℝ}
    (hpM : ∀ t, AEMeasurable (p t) P.law) (hfM : ∀ n j, AEMeasurable (f n j) P.law)
    (hJ : HyperbolicNormalizedLeftLimit P (δ+1/2) J)
    (hpC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => p t ω) (Icc a b))
    (hfB : ∀ᵐ ω ∂P.law, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n →
      ‖f n j ω‖ ≤ C*((b-a)/(n:ℝ)))
    (hStep : ∀ᵐ ω ∂P.law, ∀ n j, j < n →
      let s := phaseEulerUniformGrid a b n j
      let t := phaseEulerUniformGrid a b n (j+1)
      p t ω=(( (p s ω).1-J s t ω*(p s ω).2,
        Real.exp ((noiseIncrement P s t ω).2-(δ+1/2)*((b-a)/(n:ℝ)))*(p s ω).2)+f n j ω)) :
    let v (n j : ℕ) (ω : P.Sample) := p (phaseEulerUniformGrid a b n (j+1)) ω-p (phaseEulerUniformGrid a b n j) ω
    let w (n j : ℕ) (ω : P.Sample) := reversedCanonicalStochasticNoiseVector
      (p (phaseEulerUniformGrid a b n j) ω)
      (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω)
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ‖v n j ω‖^3) atTop (fun _ => 0) ∧
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      (‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖) atTop (fun _ => 0) := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let h (n : ℕ) := (b-a)/(n:ℝ)
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let E (n j : ℕ) := hyperbolicWeightedStepError P J (τ n j) (τ n (j+1))
  let R (n j : ℕ) (ω : P.Sample) := reversedCanonicalStochasticHeightRemainder δ (h n) (Z n j ω).2
  let V (n j : ℕ) (ω : P.Sample) := p (τ n (j+1)) ω-p (τ n j) ω
  let W (n j : ℕ) (ω : P.Sample) := reversedCanonicalStochasticNoiseVector (p (τ n j) ω) (Z n j ω)
  have hZ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have hE (n j : ℕ) : AEMeasurable (E n j) P.law :=
    aemeasurable_hyperbolicWeightedStepError hP
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) hJ
  have hR (n j : ℕ) : AEMeasurable (R n j) P.law := by
    have hM : Measurable (fun z : ℝ × ℝ => reversedCanonicalStochasticHeightRemainder δ (h n) z.2) := by
      unfold reversedCanonicalStochasticHeightRemainder
      fun_prop
    exact hM.comp_aemeasurable (hZ n j).aemeasurable
  have hV (n j : ℕ) : AEMeasurable (V n j) P.law := (hpM _).sub (hpM _)
  have hW (n j : ℕ) : AEMeasurable (W n j) P.law := by
    have hM : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => reversedCanonicalStochasticNoiseVector q.1 q.2) := by
      unfold reversedCanonicalStochasticNoiseVector canonicalPhaseReversedNoiseOne canonicalPhaseReversedNoiseTwo
      fun_prop
    exact hM.comp_aemeasurable ((hpM _).prodMk (hZ n j).aemeasurable)
  let A (i : Fin 4) (n j : ℕ) (ω : P.Sample) : ℝ :=
    ![E n j ω,R n j ω,(Z n j ω).2^2-h n,h n] i
  have hAM (i : Fin 4) (n j : ℕ) : AEMeasurable (A i n j) P.law := by
    fin_cases i <;> simp only [A,Matrix.cons_val_zero,Matrix.cons_val_one] <;> first
    | exact hE n j
    | exact hR n j
    | exact ((hZ n j).snd.pow_const 2 |>.sub measurable_const).aemeasurable
    | exact aemeasurable_const
  have hAS (i : Fin 4) : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (A i n j ω)^2) atTop (fun _ => 0) := by
    fin_cases i
    · exact tendstoInMeasure_hyperbolicWeightedStepError_sum_sq hP hab hJ
    · exact tendstoInMeasure_sum_sq_of_sum_abs R hR
        (tendstoInMeasure_reversedCanonicalStochasticHeightRemainder_sum hP hab δ)
    · exact tendstoInMeasure_brownianVerticalCenteredSquare_sq hP hab
    · exact tendstoInMeasure_sum_uniformWidth_sq a b
  have hB : ∀ᵐ ω ∂P.law, ∃ M : ℝ, 0 ≤ M ∧ ∀ n j, j < n → ‖p (τ n j) ω‖ ≤ M := by
    filter_upwards [hpC] with ω hω
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
    refine ⟨max 0 M,le_max_left _ _,fun n j hj => ?_⟩
    exact (hM _ (phaseEulerUniformGrid_mem_Icc hab (Nat.zero_lt_of_lt hj) hj.le)).trans (le_max_right _ _)
  have hErr : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ‖V n j ω-W n j ω‖^2) atTop (fun _ => 0) := by
    apply tendstoInMeasure_sum_norm_sq_of_ae_component_bound (fun n j ω => V n j ω-W n j ω) A
      (fun n j => (hV n j).sub (hW n j)) hAM hAS
    filter_upwards [hB,hfB,hStep] with ω hω hfω hsω
    obtain ⟨M,hM,hMB⟩ := hω
    obtain ⟨C,hC,hCB⟩ := hfω
    refine ⟨M+|δ| *M+C,by positivity,fun n j hj => ?_⟩
    let B := (p (τ n j) ω).2
    have hB0 : |B| ≤ M := (show |(p (τ n j) ω).2| ≤ ‖p (τ n j) ω‖ from by simpa only [Real.norm_eq_abs] using norm_snd_le (p (τ n j) ω)).trans (hMB n j hj)
    have hF := hCB n j hj
    have hEq : V n j ω-W n j ω =
        (-E n j ω*B,0)+(0,R n j ω*B)+(0,((Z n j ω).2^2-h n)*B/2)+
          (0,-δ*(h n)*B)+f n j ω := by
      dsimp [V,W,reversedCanonicalStochasticNoiseVector]
      rw [hsω n j hj]
      apply Prod.ext <;>
        simp [canonicalPhaseReversedNoiseOne,canonicalPhaseReversedNoiseTwo,
          E,hyperbolicWeightedStepError,R,reversedCanonicalStochasticHeightRemainder,Z,B,τ,h] <;> ring
    rw [hEq]
    have hN1 : ‖(-E n j ω*B,(0:ℝ))‖ ≤ M*|E n j ω| := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg (-E n j ω*B)),Real.norm_eq_abs,abs_mul,abs_neg]
      nlinarith [mul_le_mul_of_nonneg_left hB0 (abs_nonneg (E n j ω))]
    have hN2 : ‖((0:ℝ),R n j ω*B)‖ ≤ M*|R n j ω| := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg (R n j ω*B)),Real.norm_eq_abs,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hB0 (abs_nonneg (R n j ω))]
    have hN3 : ‖((0:ℝ),((Z n j ω).2^2-h n)*B/2)‖ ≤ M*|(Z n j ω).2^2-h n| := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg (((Z n j ω).2^2-h n)*B/2)),Real.norm_eq_abs,abs_div,abs_mul]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [mul_le_mul_of_nonneg_left hB0 (abs_nonneg ((Z n j ω).2^2-h n)), mul_nonneg hM (abs_nonneg ((Z n j ω).2^2-h n))]
    have hN4 : ‖((0:ℝ),-δ*(h n)*B)‖ ≤ |δ| *M*|h n| := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg (-δ*(h n)*B)),Real.norm_eq_abs]
      simp only [abs_mul,abs_neg]
      nlinarith [mul_le_mul_of_nonneg_left hB0 (mul_nonneg (abs_nonneg δ) (abs_nonneg (h n)))]
    have hF' : ‖f n j ω‖ ≤ C*|h n| := by simpa only [abs_of_nonneg (show 0 ≤ h n by dsimp [h]; positivity)] using hF
    calc
      _ ≤ ‖(-E n j ω*B,(0:ℝ))‖+‖((0:ℝ),R n j ω*B)‖+
          ‖((0:ℝ),((Z n j ω).2^2-h n)*B/2)‖+‖((0:ℝ),-δ*(h n)*B)‖+‖f n j ω‖ := by
        grw [norm_add_le,norm_add_le,norm_add_le,norm_add_le]
      _ ≤ M*|E n j ω|+M*|R n j ω|+M*|(Z n j ω).2^2-h n|+|δ| *M*|h n|+C*|h n| := by gcongr
      _ ≤ (M+|δ| *M+C)*(∑ i, |A i n j ω|) := by
        simp only [Fin.sum_univ_four]
        change _ ≤ (M+|δ| *M+C)*(|E n j ω|+|R n j ω|+|(Z n j ω).2^2-h n|+|h n|)
        nlinarith [mul_nonneg (abs_nonneg δ) hM,
          mul_nonneg (show 0 ≤ |δ| *M+C by positivity) (abs_nonneg (E n j ω)),
          mul_nonneg (show 0 ≤ |δ| *M+C by positivity) (abs_nonneg (R n j ω)),
          mul_nonneg (show 0 ≤ |δ| *M+C by positivity) (abs_nonneg ((Z n j ω).2^2-h n)),
          mul_nonneg hM (abs_nonneg (h n))]
  apply tendstoInMeasure_brownianFrameTaylorErrors_of_approx hP hab V W hV hW _ hErr
  filter_upwards [hB] with ω hω
  obtain ⟨M,hM,hMB⟩ := hω
  refine ⟨M,hM,fun n j hj => ?_⟩
  have hB0 : |(p (τ n j) ω).2| ≤ M :=
    (show |(p (τ n j) ω).2| ≤ ‖p (τ n j) ω‖ from by simpa only [Real.norm_eq_abs] using norm_snd_le (p (τ n j) ω)).trans (hMB n j hj)
  have hFst : |(Z n j ω).1| ≤ ‖Z n j ω‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (Z n j ω)
  have hSnd : |(Z n j ω).2| ≤ ‖Z n j ω‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (Z n j ω)
  dsimp [W,reversedCanonicalStochasticNoiseVector]
  simp only [canonicalPhaseReversedNoiseOne,canonicalPhaseReversedNoiseTwo,
    Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,mul_zero,add_zero,zero_add]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le
  · rw [abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_left hB0 (abs_nonneg _)).trans (by nlinarith [mul_le_mul_of_nonneg_right hFst hM])
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hB0 (abs_nonneg _)).trans (by nlinarith [mul_le_mul_of_nonneg_right hSnd hM])

end SineBetaMom

end
