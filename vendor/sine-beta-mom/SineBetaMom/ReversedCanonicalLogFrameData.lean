module

public import SineBetaMom.ReversedCanonicalLogFrameDataCore
public import SineBetaMom.ReversedCanonicalRawPastAdapted
import SineBetaMom.ReversedCanonicalMeasurabilitySolution
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped Interval Matrix NNReal Topology

namespace SineBetaMom

/-- The true horizontal path observed in logarithmic time. -/
def reversedCanonicalUpwardLogX
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath) (t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  X p (-t).toNNReal

/-- The source height observed in logarithmic time. -/
noncomputable def reversedCanonicalUpwardLogY (δ t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) (-t)

/-- The true chronological horizontal increment in units of the earlier
log-time height. That height is at the later Brownian age `-s`. -/
noncomputable def reversedCanonicalUpwardLogJ
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath) (δ s t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  (reversedCanonicalUpwardLogX X t p - reversedCanonicalUpwardLogX X s p) /
    reversedCanonicalUpwardLogY δ s p

theorem measurable_reversedCanonicalUpwardLogX
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X) (t : ℝ) :
    Measurable (reversedCanonicalUpwardLogX X t) :=
  (ContinuousMap.measurable_eval (-t).toNNReal).comp hX

theorem measurable_reversedCanonicalUpwardLogY (δ t : ℝ) :
    Measurable (reversedCanonicalUpwardLogY δ t) :=
  Real.continuous_exp.measurable.comp
    (((ContinuousMap.measurable_eval (-t).toNNReal).comp measurable_fst).sub measurable_const)

theorem continuous_reversedCanonicalUpwardLogX
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) :
    Continuous (fun t => reversedCanonicalUpwardLogX X t p) :=
  (X p).continuous.comp (continuous_real_toNNReal.comp continuous_neg)

theorem continuous_reversedCanonicalUpwardLogY (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    Continuous (fun t => reversedCanonicalUpwardLogY δ t p) :=
  (continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) (-(δ+1/2))).comp continuous_neg

theorem reversedCanonicalUpwardLogY_pos (δ t : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    0 < reversedCanonicalUpwardLogY δ t p := Real.exp_pos _

private theorem reversedHyperbolicPhysicalTime_logFrameClock {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    reversedHyperbolicPhysicalTime β (reversedCanonicalLogFrameClock β t) = -t := by
  rw [reversedHyperbolicPhysicalTime, reversedCanonicalLogFrameClock, Real.log_exp]
  field_simp

theorem reversedCanonicalUpwardDiracPath_logFrameClock_x {β : ℝ} (hβ : 0 < β) (δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (t : ℝ) :
    (reversedCanonicalUpwardDiracPath β δ X endpoint p).x (reversedCanonicalLogFrameClock β t) =
      reversedCanonicalUpwardLogX X t p := by
  change X p (reversedHyperbolicPhysicalTime β (reversedCanonicalLogFrameClock β t)).toNNReal =
    X p (-t).toNNReal
  rw [reversedHyperbolicPhysicalTime_logFrameClock hβ]

theorem reversedCanonicalUpwardDiracPath_logFrameClock_y {β : ℝ} (hβ : 0 < β) (δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (t : ℝ) :
    (reversedCanonicalUpwardDiracPath β δ X endpoint p).y (reversedCanonicalLogFrameClock β t) =
      reversedCanonicalUpwardLogY δ t p := by
  change hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)
      (reversedHyperbolicPhysicalTime β (reversedCanonicalLogFrameClock β t)) =
    hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) (-t)
  rw [reversedHyperbolicPhysicalTime_logFrameClock hβ]

/-- The vertical relation is exact for the signed source driver, including
its Brownian anchor at time zero. -/
theorem reversedCanonicalUpwardLogY_step (δ s t : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    reversedCanonicalUpwardLogY δ t p =
      reversedCanonicalUpwardLogY δ s p *
        Real.exp (((reversedCanonicalSignedSwap (negativeBrownianDriver p t)).2 -
          (reversedCanonicalSignedSwap (negativeBrownianDriver p s)).2) - (δ+1/2)*(t-s)) := by
  simp only [reversedCanonicalUpwardLogY, hyperbolicHeight, extendOneSidedPath,
    reversedCanonicalSignedSwap_apply, negativeBrownianDriver, ← Real.exp_add]
  congr 1
  ring

theorem reversedCanonicalUpwardLog_integrable
    {β δ : ℝ} {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : OneSidedRealPath × OneSidedRealPath}
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) :
    IntervalIntegrable (reversedDiracWeightedCoefficient
      (reversedCanonicalUpwardDiracPath β δ X endpoint p) (hyperbolicDecayRate β δ)) volume 0 1 :=
  hp.intervalIntegrable (by norm_num)
    ((measurable_reversedCanonicalUpwardDiracPath_x β δ hX endpoint).comp
      (measurable_const.prodMk measurable_id))
    ((measurable_reversedCanonicalUpwardDiracPath_y β δ X endpoint).comp
      (measurable_const.prodMk measurable_id))

/-- A total measurable version of the genuine canonical solution on the
geometry selected by the source power bounds. -/
noncomputable def reversedCanonicalUpwardLogSolution {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : Fin 2 → ℝ := by
  classical
  exact if hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
    (hyperbolicDecayRate β δ) (1/8) then
      reversedCanonicalLogFrameSolution (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ)
        (reversedCanonicalUpwardLog_integrable hX endpoint hp) β z t
    else diracLeftBoundary

theorem measurable_reversedCanonicalUpwardLogSolution {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z t : ℝ) :
    Measurable (reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t) := by
  classical
  let a := hyperbolicDecayRate β δ
  let P := reversedCanonicalUpwardDiracPath β δ X endpoint
  let S : Set (OneSidedRealPath × OneSidedRealPath) := {p | ReversedCanonicalPowerBounds (P p) a (1/8)}
  have hXm := measurable_reversedCanonicalUpwardDiracPath_x β δ hX endpoint
  have hYm := measurable_reversedCanonicalUpwardDiracPath_y β δ X endpoint
  have hS : MeasurableSet S := measurableSet_reversedCanonicalPowerBounds P a (1/8) hXm hYm
    (continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint)
    (continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint)
  let A : ∀ p : S, IntervalIntegrable (reversedDiracWeightedCoefficient (P p) a) volume 0 1 :=
    fun p => reversedCanonicalUpwardLog_integrable hX endpoint p.2
  have hA := (measurable_reversedCanonicalRawPastCoefficient P a hXm hYm).comp
    ((measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : S × ℝ → S))).prodMk measurable_snd)
  have hH := measurable_reversedDiracGlobalSolution_family
    (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ) zero_le_one (fun p : S => P p)
    hA A (measurable_const (a := z))
  have hEv := hH.comp (measurable_id.prodMk (measurable_const (a := reversedCanonicalLogFrameClock β t)))
  exact Measurable.dite (s := S) hEv measurable_const hS

/-- The source pair appearing in the canonical phase's complex vector `A-iB`. -/
noncomputable def reversedCanonicalUpwardLogFrame {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ × ℝ :=
  let H := reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t p
  (H 0 - reversedCanonicalUpwardLogX X t p * H 1, reversedCanonicalUpwardLogY δ t p * H 1)

theorem measurable_reversedCanonicalUpwardLogFrame {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z t : ℝ) :
    Measurable (reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t) := by
  have hH := measurable_reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t
  have hA (i : Fin 2) := (measurable_pi_apply i).comp hH
  exact ((hA 0).sub ((measurable_reversedCanonicalUpwardLogX hX t).mul (hA 1))).prodMk
    ((measurable_reversedCanonicalUpwardLogY δ t).mul (hA 1))

theorem reversedCanonicalUpwardLogSolution_eq {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : OneSidedRealPath × OneSidedRealPath}
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) (z : ℝ) :
    (fun t => reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t p) =
      reversedCanonicalLogFrameSolution (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ)
        (reversedCanonicalUpwardLog_integrable hX endpoint hp) β z := by
  funext t
  simp only [reversedCanonicalUpwardLogSolution, dite_eq_left hp]

theorem reversedCanonicalUpwardLogFrame_eq {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : OneSidedRealPath × OneSidedRealPath}
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) (z : ℝ) :
    (fun t => reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t p) =
      reversedCanonicalLogFrameVector (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ)
        (reversedCanonicalUpwardLog_integrable hX endpoint hp) β z := by
  funext t
  unfold reversedCanonicalUpwardLogFrame reversedCanonicalLogFrameVector reversedCanonicalFrameVector
  rw [← reversedCanonicalUpwardDiracPath_logFrameClock_x hβ δ X endpoint p t,
    ← reversedCanonicalUpwardDiracPath_logFrameClock_y hβ δ X endpoint p t]
  have hH := congrFun (reversedCanonicalUpwardLogSolution_eq hβ hδ hX endpoint hp z) t
  dsimp only at hH ⊢
  rw [hH]
  rfl

end SineBetaMom

end
