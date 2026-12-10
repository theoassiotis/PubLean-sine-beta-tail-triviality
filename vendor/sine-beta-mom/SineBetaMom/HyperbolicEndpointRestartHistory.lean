module

public import SineBetaMom.HyperbolicEndpointRestartAffine

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace SineBetaMom

private theorem hyperbolicClock_of_stop_at_le (c : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (b : OneSidedRealPath) :
    hyperbolicClock c (extendOneSidedPath (oneSidedBrownianStop t b)) (s:ℝ) =
      hyperbolicClock c (extendOneSidedPath b) (s:ℝ) := by
  simp only [hyperbolicClock, intervalIntegral.integral_of_le s.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hus : u.toNNReal ≤ s := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hu.2
  unfold hyperbolicHeight extendOneSidedPath
  simp only [oneSidedBrownianStop_apply, min_eq_left (hus.trans hst)]

private theorem hyperbolicClock_at_le (c : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (b : OneSidedRealPath) :
    hyperbolicClock c (extendOneSidedPath b) (s:ℝ) ≤
      hyperbolicClock c (extendOneSidedPath b) (t:ℝ) := by
  unfold hyperbolicClock
  exact intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((continuous_hyperbolicHeight (continuous_extendOneSidedPath b) c).pow 2).intervalIntegrable 0 (t:ℝ))

/-- The stopped Brownian record retains both coordinates of the hyperbolic
process at every earlier Brownian time. -/
theorem hyperbolicEndpointState_at_le_of_past (c : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointStateX c s (hyperbolicEndpointPast c t p) = hyperbolicEndpointStateX c s p ∧
      hyperbolicEndpointStateY c s (hyperbolicEndpointPast c t p) = hyperbolicEndpointStateY c s p := by
  constructor
  · unfold hyperbolicEndpointStateX hyperbolicEndpointPast
    simp only [hyperbolicClock_of_stop_at_le c hst, oneSidedBrownianStop_apply,
      min_eq_left (Real.toNNReal_mono (hyperbolicClock_at_le c hst p.1))]
  · unfold hyperbolicEndpointStateY hyperbolicEndpointPast hyperbolicHeight extendOneSidedPath
    simp only [Real.toNNReal_coe, oneSidedBrownianStop_apply, min_eq_left hst]

/-- The enlarged stopped driving record used in the conditional law also
recovers the complete preceding canonical-system path. -/
theorem hyperbolicBrownianDiracPath_past_eq {β δ s t : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < 1) (p : OneSidedRealPath × OneSidedRealPath) :
    let R := hyperbolicEndpointPast (δ+1/2) (hyperbolicPhysicalTime β t).toNNReal p
    (hyperbolicBrownianDiracPath β δ R).x s = (hyperbolicBrownianDiracPath β δ p).x s ∧
      (hyperbolicBrownianDiracPath β δ R).y s = (hyperbolicBrownianDiracPath β δ p).y s := by
  have hs₁ : s < 1 := hst.trans_lt ht
  have hNonneg := hyperbolicPhysicalTime_nonneg hβ ⟨hs,hs₁⟩
  have hTime : hyperbolicPhysicalTime β s ≤ hyperbolicPhysicalTime β t := by
    unfold hyperbolicPhysicalTime
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (sub_pos.mpr ht) (sub_le_sub_left hst 1))
      (neg_nonpos.mpr (by positivity))
  have hRec := hyperbolicEndpointState_at_le_of_past (δ+1/2) (Real.toNNReal_mono hTime) p
  simpa only [hyperbolicEndpointStateX, hyperbolicEndpointStateY, hyperbolicBrownianDiracPath,
    hyperbolicLimitPath, extendOneSidedPath, Real.coe_toNNReal _ hNonneg] using hRec

end SineBetaMom

end
