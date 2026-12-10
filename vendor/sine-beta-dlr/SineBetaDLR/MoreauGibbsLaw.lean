module

public import SineBetaDLR.DominatedGibbsConvergence
public import SineBetaDLR.MoreauGibbsMoments
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The Gibbs weights of the actual Moreau envelopes converge on the finite
region to the Gibbs weight and vanish in the limit on its complement. -/
theorem CompactDomainPotential.tendsto_moreauGibbsWeight
    {V : E → EReal} {K U : Set E} {M : ℝ} {u : E → ℝ}
    (hV : CompactDomainPotential V K M)
    (hVu : ∀ z ∈ U, V z = (u z : EReal)) (hOut : ∀ z ∉ U, V z = ⊤) (z : E) :
    Tendsto (fun n : ℕ => Real.exp (-compactMoreauRealEnvelope V ((n : ℝ) + 1) z)) atTop
      (𝓝 (U.indicator (fun x => Real.exp (-u x)) z)) := by
  have hExp : Tendsto (fun n : ℕ => (-compactMoreauEnvelope V ((n : ℝ) + 1) z).exp) atTop
      (𝓝 ((-V z).exp)) :=
    (ENNReal.continuous_exp.tendsto _).comp (hV.tendsto_envelope_nat z).neg
  have hF (n : ℕ) : (-compactMoreauEnvelope V ((n : ℝ) + 1) z).exp =
      ENNReal.ofReal (Real.exp (-compactMoreauRealEnvelope V ((n : ℝ) + 1) z)) := by
    rw [hV.envelope_eq_coe_real (by positivity), ← EReal.coe_neg, EReal.exp_coe]
  simp_rw [hF] at hExp
  by_cases hz : z ∈ U
  · rw [hVu z hz, ← EReal.coe_neg, EReal.exp_coe] at hExp
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hExp
    rw [indicator_of_mem hz]
    convert h using 1
    · funext n
      exact (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm
    · rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · rw [hOut z hz, EReal.neg_top, EReal.exp_bot] at hExp
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hExp
    rw [indicator_of_notMem hz]
    convert h using 1
    · funext n
      exact (ENNReal.toReal_ofReal (Real.exp_nonneg _)).symm
    · rw [ENNReal.toReal_zero]

/-- The partition functions and normalized densities of the Moreau Gibbs
laws converge as asserted in (72), with the limiting density supported on the finite region. -/
theorem CompactDomainPotential.moreauGibbs_normalizers_and_densityL1
    {V : E → EReal} {K U : Set E} {M : ℝ} {u : E → ℝ}
    (hV : CompactDomainPotential V K M)
    (hConvex : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal))
    (hU : MeasurableSet U) [IsFiniteMeasure ((volume : Measure E).restrict U)]
    [NeZero ((volume : Measure E).restrict U)]
    (hu : Measurable u) (hVu : ∀ z ∈ U, V z = (u z : EReal))
    (hOut : ∀ z ∉ U, V z = ⊤)
    (hI : ∀ n : ℕ, Integrable (fun z => Real.exp (-compactMoreauRealEnvelope V ((n : ℝ) + 1) z))) :
    let wN (n : ℕ) (z : E) := Real.exp (-compactMoreauRealEnvelope V ((n : ℝ) + 1) z)
    let w := U.indicator (fun z => Real.exp (-u z))
    let ZN (n : ℕ) := ∫ z, wN n z
    let Z := ∫ z in U, Real.exp (-u z)
    Tendsto ZN atTop (𝓝 Z) ∧
      Tendsto (fun n => ∫ z, |wN n z / ZN n - w z / Z|) atTop (𝓝 0) := by
  let wN (n : ℕ) (z : E) := Real.exp (-compactMoreauRealEnvelope V ((n : ℝ) + 1) z)
  let w := U.indicator (fun z => Real.exp (-u z))
  have hw : Measurable w := hu.neg.exp.indicator hU
  have hw₀ : 0 ≤ w := by
    intro z
    by_cases hz : z ∈ U
    · simp [w, hz, Real.exp_nonneg]
    · simp [w, hz]
  have hB (n : ℕ) (z : E) : wN n z ≤ wN 0 z := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply EReal.coe_le_coe_iff.mp
    rw [← hV.envelope_eq_coe_real (by positivity), ← hV.envelope_eq_coe_real (by positivity)]
    exact compactMoreauEnvelope_monotone V z (add_le_add_left (Nat.cast_le.mpr (Nat.zero_le n)) 1)
  have hB' (z : E) : w z ≤ wN 0 z := by
    by_cases hz : z ∈ U
    · simp only [w, indicator_of_mem hz]
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply EReal.coe_le_coe_iff.mp
      rw [← hVu z hz, ← hV.envelope_eq_coe_real (by positivity)]
      exact compactMoreauEnvelope_le_self V _ z
    · simp [w, hz, wN, Real.exp_nonneg]
  have hDom : Integrable (fun z => Real.exp (-u z)) ((volume : Measure E).restrict U) := by
    refine (integrable_const (Real.exp (-M))).mono' hu.neg.exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hM := hV.lower_bound z
    rw [hVu z hz] at hM
    exact Real.exp_le_exp.mpr (neg_le_neg (EReal.coe_le_coe_iff.mp hM))
  have hZN : 0 < ∫ z, w z := by
    rw [show w = U.indicator (fun z => Real.exp (-u z)) from rfl, integral_indicator hU]
    exact integral_exp_pos hDom
  have hMeas (n : ℕ) : Measurable (wN n) := by
    apply Measurable.exp
    apply Measurable.neg
    apply Continuous.measurable
    exact continuous_iff_continuousAt.mpr fun z =>
      (hV.hasGradientAt_envelope hConvex (by positivity : 0 < (n : ℝ) + 1) z).continuousAt
  have h := normalizedWeight_tendsto_of_dominated hMeas hw
    (fun n z => Real.exp_nonneg _) hw₀ (hI 0) (fun n => ae_of_all _ (hB n)) (ae_of_all _ hB')
    (ae_of_all _ (hV.tendsto_moreauGibbsWeight hVu hOut)) hZN
  simpa only [w, integral_indicator hU, wN] using h

end
end SineBetaDLR
end
