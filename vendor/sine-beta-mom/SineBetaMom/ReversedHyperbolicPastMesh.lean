module

public import SineBetaMom.PhasePastBrownianProduct
public import SineBetaMom.PhasePathObservationPast
public import SineBetaMom.BrownianWeightedIntegralUniform
public import SineBetaMom.HyperbolicBrownianPath
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory MeasurableSpace
open scoped NNReal

namespace SineBetaMom

/-- The normalized height at the earlier negative time (s), anchored at (t). -/
noncomputable def reversedHyperbolicRelativeHeight (c s t : ℝ) (B : BrownianDriverPath) : ℝ :=
  Real.exp ((B t - B s).1 + c*(s-t))

/-- The relative horizontal left sum in positive time. On the negative
grid the weight uses the right endpoint of each increment. -/
noncomputable def reversedHyperbolicRelativeHorizontalSum (c s t : ℝ) (n : ℕ)
    (B : BrownianDriverPath) : ℝ :=
  let v (j : ℕ) := phaseEulerUniformGrid (-t) (-s) n j
  ∑ j ∈ Finset.range n,
    reversedHyperbolicRelativeHeight c (-v j) t B * (B (-v j) - B (-v (j+1))).2

theorem measurable_continuousDriverPast_increment {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    @Measurable BrownianDriverPath (ℝ × ℝ) (continuousDriverPast t) inferInstance
      (fun B => B u - B s) :=
  (measurable_pi_apply (⟨(s,u),hsu,hut⟩ : NoisePastInterval t)).comp
    (comap_measurable (continuousDriverPastRecord t))

theorem measurable_reversedHyperbolicRelativeHeight (c : ℝ) {s t : ℝ} (hst : s ≤ t) :
    @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance
      (reversedHyperbolicRelativeHeight c s t) :=
  Real.continuous_exp.measurable.comp
    ((measurable_continuousDriverPast_increment hst le_rfl).fst.add_const (c*(s-t)))

theorem measurable_reversedHyperbolicRelativeHorizontalSum (c : ℝ) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance
      (reversedHyperbolicRelativeHorizontalSum c s t n) := by
  let v (j : ℕ) := phaseEulerUniformGrid (-t) (-s) n j
  have hM : Monotone v := monotone_phaseEulerUniformGrid (neg_le_neg hst) n
  have h0 : v 0 = -t := phaseEulerUniformGrid_zero _ _ _
  have hu (j : ℕ) : -v j ≤ t := by
    have h : -t ≤ v j := h0.ge.trans (hM (Nat.zero_le j))
    simpa only [neg_neg] using neg_le_neg h
  unfold reversedHyperbolicRelativeHorizontalSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_reversedHyperbolicRelativeHeight c (hu j)).mul
    (measurable_continuousDriverPast_increment (neg_le_neg (hM (Nat.le_succ j))) (hu j)).snd

theorem reversedHyperbolicRelativeHeight_eq_ratio
    (c : ℝ) (p : OneSidedRealPath × OneSidedRealPath) (B : BrownianDriverPath)
    (hB : ∀ r ≤ 0, B r = negativeBrownianDriver p r)
    {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    reversedHyperbolicRelativeHeight c s t B =
      hyperbolicHeight c (extendOneSidedPath p.1) (-s) /
        hyperbolicHeight c (extendOneSidedPath p.1) (-t) := by
  unfold reversedHyperbolicRelativeHeight hyperbolicHeight extendOneSidedPath
  rw [hB s hs, hB t ht, ← Real.exp_sub]
  congr 1
  change (p.1 0 - p.1 (-t).toNNReal) - (p.1 0 - p.1 (-s).toNNReal) + c * (s - t) = _
  ring

private theorem negativeDriverIncrement_eq
    (p : OneSidedRealPath × OneSidedRealPath) (B : BrownianDriverPath)
    (hB : ∀ r ≤ 0, B r = negativeBrownianDriver p r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (B (-a) - B (-b)).2 = p.2 b.toNNReal - p.2 a.toNNReal := by
  rw [hB _ (neg_nonpos.mpr ha),hB _ (neg_nonpos.mpr hb)]
  change (p.2 0 - p.2 (-(-a)).toNNReal) - (p.2 0 - p.2 (-(-b)).toNNReal) = _
  rw [neg_neg, neg_neg]
  ring

/-- The raw-past weighted sum is exactly the ordinary positive-time left
sum divided by the height at the anchor (-t). -/
theorem reversedHyperbolicRelativeHorizontalSum_eq_div
    (c : ℝ) (p : OneSidedRealPath × OneSidedRealPath) (B : BrownianDriverPath)
    (hB : ∀ r ≤ 0, B r = negativeBrownianDriver p r)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (n : ℕ) :
    reversedHyperbolicRelativeHorizontalSum c s t n B =
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (hyperbolicHeight c (extendOneSidedPath p.1)) (-t) (-s) n p.2 /
          hyperbolicHeight c (extendOneSidedPath p.1) (-t) := by
  let v (j : ℕ) := phaseEulerUniformGrid (-t) (-s) n j
  have hM : Monotone v := monotone_phaseEulerUniformGrid (neg_le_neg hst) n
  have h0 : v 0 = -t := phaseEulerUniformGrid_zero _ _ _
  have hv (j : ℕ) : 0 ≤ v j := (neg_nonneg.mpr ht).trans (h0.ge.trans (hM (Nat.zero_le j)))
  rw [brownianUniformWeightedSum_eq_sum_range, Finset.sum_div]
  unfold reversedHyperbolicRelativeHorizontalSum
  refine Finset.sum_congr rfl fun j _ => ?_
  change reversedHyperbolicRelativeHeight c (-v j) t B * (B (-v j) - B (-v (j+1))).2 =
    hyperbolicHeight c (extendOneSidedPath p.1) (v j) *
      (p.2 (v (j+1)).toNNReal - p.2 (v j).toNNReal) / hyperbolicHeight c (extendOneSidedPath p.1) (-t)
  rw [reversedHyperbolicRelativeHeight_eq_ratio c p B hB (neg_nonpos.mpr (hv j)) ht,
    neg_neg, negativeDriverIncrement_eq p B hB (hv j) (hv (j+1))]
  ring

end SineBetaMom

end
