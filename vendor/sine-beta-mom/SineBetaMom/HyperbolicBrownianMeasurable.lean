module

public import SineBetaMom.HyperbolicBrownianSpectrum
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

namespace SineBetaMom

theorem measurable_extendOneSidedPath_joint :
    Measurable (fun w : OneSidedRealPath × ℝ => extendOneSidedPath w.1 w.2) := by
  let f (w : OneSidedRealPath × ℝ≥0) : ℝ := w.1 w.2
  have hf : Continuous f := continuous_eval
  exact hf.measurable.comp
    (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))

private theorem measurable_hyperbolicHeight_oneSided (c : ℝ) :
    Measurable (fun w : OneSidedRealPath × ℝ => hyperbolicHeight c (extendOneSidedPath w.1) w.2) :=
  Real.continuous_exp.measurable.comp
    (measurable_extendOneSidedPath_joint.sub (measurable_snd.const_mul c))

private theorem measurable_hyperbolicClock_oneSided (c : ℝ) :
    Measurable (fun w : OneSidedRealPath × ℝ => hyperbolicClock c (extendOneSidedPath w.1) w.2) := by
  let f (w : (OneSidedRealPath × ℝ) × ℝ) :=
    (hyperbolicHeight c (extendOneSidedPath w.1.1) w.2)^2
  have hf : Measurable f := ((measurable_hyperbolicHeight_oneSided c).comp
    (measurable_fst.fst.prodMk measurable_snd)).pow_const 2
  have hPos : Measurable (fun w : (OneSidedRealPath × ℝ) × ℝ =>
      if w.2 ∈ Ioc (0 : ℝ) w.1.2 then f w else 0) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)) hf measurable_const
  have hNeg : Measurable (fun w : (OneSidedRealPath × ℝ) × ℝ =>
      if w.2 ∈ Ioc w.1.2 (0 : ℝ) then f w else 0) :=
    Measurable.ite ((measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hf measurable_const
  have hA := (hPos.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hB := (hNeg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert (hA.sub hB) using 1
  funext w
  simp only [Pi.sub_apply]
  symm
  have hInt (a b : ℝ) : (∫ v, if v ∈ Ioc a b then f (w, v) else 0) =
      ∫ v in Ioc a b, (hyperbolicHeight c (extendOneSidedPath w.1) v)^2 := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      by_cases hv : v ∈ Ioc a b
      · simp only [ite_eq_left hv, indicator_of_mem hv, f]
      · simp only [ite_eq_right hv, indicator_of_notMem hv]
  rw [hInt, hInt, hyperbolicClock, intervalIntegral]

private theorem measurable_hyperbolicTotalClock_oneSided (c : ℝ) :
    Measurable (fun p : OneSidedRealPath => hyperbolicTotalClock c (extendOneSidedPath p)) := by
  let f (w : OneSidedRealPath × ℝ) := (hyperbolicHeight c (extendOneSidedPath w.1) w.2)^2
  have hf : Measurable f := (measurable_hyperbolicHeight_oneSided c).pow_const 2
  have hI : Measurable (fun w : OneSidedRealPath × ℝ => if w.2 ∈ Ioi (0 : ℝ) then f w else 0) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_snd) hf measurable_const
  convert (hI.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable using 1
  funext p
  symm
  change (∫ v, (Ioi (0 : ℝ)).indicator (fun u => (hyperbolicHeight c (extendOneSidedPath p) u)^2) v) =
    hyperbolicTotalClock c (extendOneSidedPath p)
  rw [integral_indicator measurableSet_Ioi]
  rfl

/-- The explicit Li–Valkó time-changed path on a pair of one-sided
continuous real Brownian path coordinates. -/
noncomputable def hyperbolicBrownianDiracPath (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : DiracPath :=
  hyperbolicLimitPath β δ (extendOneSidedPath p.1) (extendOneSidedPath p.2)

private theorem measurable_hyperbolicPhysicalTime (β : ℝ) :
    Measurable (hyperbolicPhysicalTime β) :=
  (Real.measurable_log.comp (measurable_const.sub measurable_id)).const_mul _

/-- Joint measurability of the spatial and height coordinates, with time
included, and measurability of the limiting endpoint. -/
theorem measurable_hyperbolicBrownianDiracPath (β δ : ℝ) :
    Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      (hyperbolicBrownianDiracPath β δ w.1).x w.2) ∧
    Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      (hyperbolicBrownianDiracPath β δ w.1).y w.2) ∧
    Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      (hyperbolicBrownianDiracPath β δ p).endpoint) := by
  have hTime : Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      (w.1.1, hyperbolicPhysicalTime β w.2)) :=
    measurable_fst.fst.prodMk ((measurable_hyperbolicPhysicalTime β).comp measurable_snd)
  exact ⟨measurable_extendOneSidedPath_joint.comp (measurable_fst.snd.prodMk
      ((measurable_hyperbolicClock_oneSided (δ+1/2)).comp hTime)),
    (measurable_hyperbolicHeight_oneSided (δ+1/2)).comp hTime,
    measurable_extendOneSidedPath_joint.comp
      (measurable_snd.prodMk ((measurable_hyperbolicTotalClock_oneSided (δ+1/2)).comp measurable_fst))⟩

theorem measurable_hyperbolicBrownianDiracPath_x (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    Measurable (hyperbolicBrownianDiracPath β δ p).x :=
  (measurable_hyperbolicBrownianDiracPath β δ).1.comp
    ((measurable_const (a := p)).prodMk measurable_id)

theorem measurable_hyperbolicBrownianDiracPath_y (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    Measurable (hyperbolicBrownianDiracPath β δ p).y :=
  (measurable_hyperbolicBrownianDiracPath β δ).2.1.comp
    ((measurable_const (a := p)).prodMk measurable_id)

end SineBetaMom

end
