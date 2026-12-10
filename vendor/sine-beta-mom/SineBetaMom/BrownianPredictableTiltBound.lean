module

public import SineBetaMom.BrownianPredictableTiltMesh
import SineBetaMom.ZetaPositivity
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SineBetaMom

private theorem gaussianPlanarTilt_sq (v : ℝ≥0) (θ z : ℝ × ℝ) :
    (gaussianPlanarTilt v θ z)^2 =
      gaussianPlanarTilt v (2*θ.1, 2*θ.2) z *
        ENNReal.ofReal (Real.exp ((v : ℝ)*(θ.1^2 + θ.2^2))) := by
  simp only [gaussianPlanarTilt, pow_two,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Bounded predictable coefficients give a uniform second-moment
bound for the finite density products on any fixed time horizon. -/
theorem lintegral_brownianPredictableTiltDensity_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {t : ℕ → ℝ} (ht : Monotone t) {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i))
    {n : ℕ} {C : ℝ}
    (hBound : ∀ i < n, ∀ᵐ ω ∂P.law, (θ i ω).1^2 + (θ i ω).2^2 ≤ C) :
    (∫⁻ ω, (brownianPredictableTiltDensity P t θ n ω)^2 ∂P.law) ≤
      ENNReal.ofReal (Real.exp ((t n - t 0)*C)) := by
  let Θ (i : ℕ) (ω : P.Sample) : ℝ × ℝ := (2*(θ i ω).1, 2*(θ i ω).2)
  let v (i : ℕ) := Real.toNNReal (t (i+1) - t i)
  let a (i : ℕ) (ω : P.Sample) := (θ i ω).1^2 + (θ i ω).2^2
  let W := brownianPredictableTiltDensity P t Θ n
  let B := ENNReal.ofReal (Real.exp ((t n - t 0)*C))
  have hΘ (i : ℕ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (Θ i) :=
    ((hθ i).fst.const_mul 2).prodMk ((hθ i).snd.const_mul 2)
  have hW : Measurable W :=
    (measurable_brownianPredictableTiltDensity_past ht hΘ n).mono (noisePast_le_space hP (t n)) le_rfl
  have hSquare (ω : P.Sample) : (brownianPredictableTiltDensity P t θ n ω)^2 =
      W ω * ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, (v i : ℝ) * a i ω)) := by
    unfold W brownianPredictableTiltDensity
    rw [← Finset.prod_pow]
    simp_rw [gaussianPlanarTilt_sq]
    rw [Finset.prod_mul_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  have hMass : (∫⁻ ω, W ω ∂P.law) = 1 :=
    lintegral_brownianPredictableTiltDensity_eq_one hP ht hΘ n
  have hv (i : ℕ) : (v i : ℝ) = t (i+1) - t i :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (ht (Nat.le_succ i)))
  have hAll : ∀ᵐ ω ∂P.law, ∀ i : Fin n, a i.val ω ≤ C :=
    ae_all_iff.mpr fun i => hBound i.val i.isLt
  calc
    _ ≤ ∫⁻ ω, W ω * B ∂P.law := by
      apply lintegral_mono_ae
      filter_upwards [hAll] with ω hω
      rw [hSquare]
      refine mul_le_mul_right ?_ _
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      calc
        _ ≤ ∑ i ∈ Finset.range n, (v i : ℝ) * C :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hω ⟨i, Finset.mem_range.mp hi⟩) (v i).coe_nonneg
        _ = (t n - t 0)*C := by
          simp_rw [hv, ← Finset.sum_mul, Finset.sum_range_sub]
    _ = B := by rw [lintegral_mul_const _ hW, hMass, one_mul]

end SineBetaMom

end
