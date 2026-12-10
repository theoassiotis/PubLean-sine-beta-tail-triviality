module

public import SineBetaMom.ReversedCanonicalStochasticQuadratic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace SineBetaMom

theorem integrable_reversedCanonicalStochastic_gaussian_norm_pow (m : ℕ) :
    Integrable (fun z : ℝ × ℝ => ‖z‖^m) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hReal : Integrable (fun z : ℝ => ‖z‖^m) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) (m : ℝ≥0)).integrable_norm_pow' (p := m)
  refine ((hReal.comp_fst (gaussianReal 0 1)).add (hReal.comp_snd (gaussianReal 0 1))).mono'
    (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^m),Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- Every absolute Brownian increment moment has its exact Gaussian
scaling. This includes the sixth moment needed to sum cubic remainders in L². -/
theorem reversedCanonicalStochasticNoise_norm_pow_integrable_and_mean {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Integrable (fun ω => ‖noiseIncrement P a b ω‖^m) P.law ∧
      (∫ ω, ‖noiseIncrement P a b ω‖^m ∂P.law) = (Real.sqrt (b-a))^m *
        (∫ z : ℝ × ℝ, ‖z‖^m ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let v := Real.toNNReal (b-a)
  let G := gaussianReal 0 v
  let S := gaussianReal 0 1
  let r := Real.sqrt (b-a)
  let Q (z : ℝ × ℝ) := ‖z‖^m
  have hr : r^2 = b-a := Real.sq_sqrt (sub_nonneg.mpr hab)
  have hv : NNReal.mk (r^2) (sq_nonneg r) = v := NNReal.eq (hr.trans (Real.coe_toNNReal _ (sub_nonneg.mpr hab)).symm)
  have hR : MeasurePreserving (fun z : ℝ => r*z) S G := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,hv]
  have hMap := hR.prod hR
  have hScale (z : ℝ × ℝ) : Q (r*z.1,r*z.2) = r^m*Q z := by
    change ‖r • z‖^m = r^m*‖z‖^m
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow]
  have hQm : Measurable Q := by dsimp [Q]; fun_prop
  have hQ : Integrable Q (G.prod G) := by
    rw [← hMap.map_eq,integrable_map_measure hQm.aestronglyMeasurable hMap.measurable.aemeasurable]
    change Integrable (fun z : ℝ × ℝ => Q (r*z.1,r*z.2)) (S.prod S)
    simp_rw [hScale]
    exact (integrable_reversedCanonicalStochastic_gaussian_norm_pow m).const_mul _
  have hInc := noiseIncrement_hasLaw hP hab
  refine ⟨(integrable_map_measure hQm.aestronglyMeasurable hInc.aemeasurable).mp
    (hInc.map_eq.symm ▸ hQ),?_⟩
  calc
    (∫ ω, Q (noiseIncrement P a b ω) ∂P.law) = ∫ z, Q z ∂G.prod G :=
      hInc.integral_comp hQm.aestronglyMeasurable
    _ = ∫ z : ℝ × ℝ, Q (r*z.1,r*z.2) ∂S.prod S := by
      rw [← hMap.map_eq,integral_map hMap.measurable.aemeasurable hQm.aestronglyMeasurable]
      rfl
    _ = _ := by simp_rw [hScale,integral_const_mul,Q,S,r]

/-- Absolute cubic Brownian mesh sums vanish in mean square, not only in
mean. This gives a direct L² bound for uniformly localized Taylor errors. -/
theorem tendsto_integral_reversedCanonicalStochasticCubicMesh_sq {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ j ∈ Finset.range n,
      ‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖^3)^2 ∂P.law) atTop (𝓝 0) := by
  let K := ∫ z : ℝ × ℝ, ‖z‖^6 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  have hLim : Tendsto (fun n : ℕ => (K*(b-a)^3)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let t := phaseEulerUniformGrid a b n
  have hMon := monotone_phaseEulerUniformGrid hab n
  have hMoment (j : ℕ) := reversedCanonicalStochasticNoise_norm_pow_integrable_and_mean hP (hMon (Nat.le_succ j)) 6
  have hCube (j : ℕ) : MemLp (fun ω => ‖noiseIncrement P (t j) (t (j+1)) ω‖^3) 2 P.law := by
    apply (memLp_two_iff_integrable_sq
      ((((hP.1 (t (j+1))).sub (hP.1 (t j))).norm.pow_const 3).aestronglyMeasurable)).mpr
    convert (hMoment j).1 using 1
    funext ω
    simp only [noiseIncrement,Pi.sub_apply,t,Nat.add_comm]
    ring
  have hSum := memLp_finsetSum (Finset.range n) (fun j _ => hCube j)
  have hI : Integrable (fun ω => (n : ℝ)*∑ j ∈ Finset.range n,
      ‖noiseIncrement P (t j) (t (j+1)) ω‖^6) P.law :=
    (integrable_finsetSum _ fun j _ => (hMoment j).1).const_mul _
  calc
    (∫ ω, (∑ j ∈ Finset.range n, ‖noiseIncrement P (t j) (t (j+1)) ω‖^3)^2 ∂P.law) ≤
        ∫ ω, (n : ℝ)*∑ j ∈ Finset.range n, ‖noiseIncrement P (t j) (t (j+1)) ω‖^6 ∂P.law := by
      apply integral_mono hSum.integrable_sq hI
      intro ω
      have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
        (f := fun j => ‖noiseIncrement P (t j) (t (j+1)) ω‖^3)
      rw [Finset.card_range] at hCS
      apply hCS.trans_eq
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hMoment j).1)]
      have hM (j : ℕ) : (∫ ω, ‖noiseIncrement P (t j) (t (j+1)) ω‖^6 ∂P.law) =
          ((b-a)/(n : ℝ))^3*K := by
        rw [(hMoment j).2]
        simp only [t,phaseEulerUniformGrid_step]
        rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
      rw [show (∑ j ∈ Finset.range n, ∫ ω, ‖noiseIncrement P (t j) (t (j+1)) ω‖^6 ∂P.law) =
        ∑ _j ∈ Finset.range n, ((b-a)/(n : ℝ))^3*K from Finset.sum_congr rfl fun j _ => hM j]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp

end SineBetaMom

end
