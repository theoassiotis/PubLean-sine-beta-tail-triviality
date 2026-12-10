module

public import SineBetaMom.ReversedCanonicalRawPastFamily
public import SineBetaMom.ReversedHyperbolicPastSimultaneous
public import SineBetaMom.ReversedHyperbolicGrowthTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal Topology

namespace SineBetaMom

/-- The logarithmic time of the phase maps to positive physical time,
with the entrance at physical time zero. -/
def reversedCanonicalRawPastClock {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) : I :=
  ⟨Real.exp (β*t/4), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ.le ht) (by norm_num))⟩

@[simp] theorem coe_reversedCanonicalRawPastClock {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    (reversedCanonicalRawPastClock hβ ht : ℝ) = Real.exp (β*t/4) := rfl

private theorem reversedHyperbolicPhysicalTime_eq_neg_anchor {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    reversedHyperbolicPhysicalTime β (reversedCanonicalRawPastClock hβ ht) = -t := by
  rw [reversedHyperbolicPhysicalTime, coe_reversedCanonicalRawPastClock, Real.log_exp]
  field_simp

private theorem reversedHyperbolicPhysicalTime_antitone {β u v : ℝ} (hβ : 0 < β)
    (hu : 0 < u) (huv : u ≤ v) :
    reversedHyperbolicPhysicalTime β v ≤ reversedHyperbolicPhysicalTime β u :=
  mul_le_mul_of_nonpos_left (Real.log_le_log hu huv) (neg_nonpos.mpr (by positivity))

/-- The exact upward canonical geometry on the original Brownian pair,
using the continuous horizontal weighted-integral process. -/
def reversedCanonicalUpwardDiracPath (β δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : DiracPath where
  x u := X p (reversedHyperbolicPhysicalTime β u).toNNReal
  y := reversedHyperbolicUpwardY β δ p.1
  endpoint := endpoint p

theorem measurable_reversedCanonicalUpwardDiracPath_x (β δ : ℝ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      (reversedCanonicalUpwardDiracPath β δ X endpoint w.1).x w.2) := by
  have hc : Measurable (fun u => (reversedHyperbolicPhysicalTime β u).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (Real.measurable_log.const_mul _)
  have he : Continuous (fun w : OneSidedRealPath × ℝ≥0 => w.1 w.2) := continuous_eval
  exact he.measurable.comp ((hX.comp measurable_fst).prodMk (hc.comp measurable_snd))

theorem measurable_reversedCanonicalUpwardDiracPath_y (β δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      (reversedCanonicalUpwardDiracPath β δ X endpoint w.1).y w.2) := by
  have hc : Measurable (reversedHyperbolicPhysicalTime β) := Real.measurable_log.const_mul _
  have hT : Measurable (fun w : (OneSidedRealPath × OneSidedRealPath) × ℝ =>
      reversedHyperbolicPhysicalTime β w.2) := hc.comp measurable_snd
  have he : Continuous (fun w : OneSidedRealPath × ℝ≥0 => w.1 w.2) := continuous_eval
  have hB := he.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (continuous_real_toNNReal.measurable.comp hT))
  exact Real.continuous_exp.measurable.comp (hB.sub (hT.const_mul (-(δ+1/2))))

private theorem continuousOn_reversedHyperbolicPhysicalTime (β : ℝ) :
    ContinuousOn (reversedHyperbolicPhysicalTime β) (Ioc (0 : ℝ) 1) :=
  fun _u hu => ((Real.continuousAt_log hu.1.ne').const_mul _).continuousWithinAt

theorem continuousOn_reversedCanonicalUpwardDiracPath_x (β δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    ContinuousOn (reversedCanonicalUpwardDiracPath β δ X endpoint p).x (Ioc (0 : ℝ) 1) :=
  (X p).continuous.comp_continuousOn
    (continuous_real_toNNReal.comp_continuousOn (continuousOn_reversedHyperbolicPhysicalTime β))

theorem continuousOn_reversedCanonicalUpwardDiracPath_y (β δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    ContinuousOn (reversedCanonicalUpwardDiracPath β δ X endpoint p).y (Ioc (0 : ℝ) 1) :=
  (continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) (-(δ+1/2))).comp_continuousOn
    (continuousOn_reversedHyperbolicPhysicalTime β)

/-- The observed geometry is centered and scaled at the anchor. At times
past the observed prefix it stays at the age-zero coordinate. -/
def reversedCanonicalObservedDiracPath (β t : ℝ) (F : ReversedHyperbolicRelativePath) : DiracPath where
  x u := (F (t + reversedHyperbolicPhysicalTime β u).toNNReal).2
  y u := (F (t + reversedHyperbolicPhysicalTime β u).toNNReal).1
  endpoint := 0

private theorem measurable_reversedCanonicalObservedDiracPath_coords (β t : ℝ) :
    Measurable (fun w : ReversedHyperbolicRelativePath × ℝ =>
      w.1 (t + reversedHyperbolicPhysicalTime β w.2).toNNReal) := by
  have he : Continuous (fun w : ReversedHyperbolicRelativePath × ℝ≥0 => w.1 w.2) := continuous_eval
  have hc : Measurable (fun u => (t + reversedHyperbolicPhysicalTime β u).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_const.add (Real.measurable_log.const_mul _))
  exact he.measurable.comp (measurable_fst.prodMk (hc.comp measurable_snd))

theorem measurable_reversedCanonicalObservedDiracPath_x (β t : ℝ) :
    Measurable (fun w : ReversedHyperbolicRelativePath × ℝ => (reversedCanonicalObservedDiracPath β t w.1).x w.2) :=
  (measurable_reversedCanonicalObservedDiracPath_coords β t).snd

theorem measurable_reversedCanonicalObservedDiracPath_y (β t : ℝ) :
    Measurable (fun w : ReversedHyperbolicRelativePath × ℝ => (reversedCanonicalObservedDiracPath β t w.1).y w.2) :=
  (measurable_reversedCanonicalObservedDiracPath_coords β t).fst

private theorem continuousOn_reversedCanonicalObservedDiracPath_coords (β t : ℝ)
    (F : ReversedHyperbolicRelativePath) :
    ContinuousOn (fun u => F (t + reversedHyperbolicPhysicalTime β u).toNNReal) (Ioc (0 : ℝ) 1) :=
  F.continuous.comp_continuousOn <| continuous_real_toNNReal.comp_continuousOn <|
    continuousOn_const.add (continuousOn_reversedHyperbolicPhysicalTime β)

theorem continuousOn_reversedCanonicalObservedDiracPath_x (β t : ℝ) (F : ReversedHyperbolicRelativePath) :
    ContinuousOn (reversedCanonicalObservedDiracPath β t F).x (Ioc (0 : ℝ) 1) :=
  (continuousOn_reversedCanonicalObservedDiracPath_coords β t F).snd

theorem continuousOn_reversedCanonicalObservedDiracPath_y (β t : ℝ) (F : ReversedHyperbolicRelativePath) :
    ContinuousOn (reversedCanonicalObservedDiracPath β t F).y (Ioc (0 : ℝ) 1) :=
  (continuousOn_reversedCanonicalObservedDiracPath_coords β t F).fst

/-- On the observed prefix the geometry is exactly the positive affine
normalization of the full path at the anchor. -/
theorem reversedCanonicalObservedDiracPath_eq_normalized {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0)
    (δ : ℝ) (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (reversedCanonicalRawPastClock hβ ht : ℝ)) :
    let S : ℝ := reversedCanonicalRawPastClock hβ ht
    let P := reversedCanonicalUpwardDiracPath β δ X endpoint p
    let Q := reversedCanonicalObservedDiracPath β t (reversedHyperbolicRelativePath (-(δ+1/2)) t X p)
    Q.x u = (P.x u - P.x S) / P.y S ∧ Q.y u = P.y u / P.y S := by
  dsimp only
  let s := -reversedHyperbolicPhysicalTime β u
  have hst : s ≤ t := by
    dsimp only [s]
    have h := reversedHyperbolicPhysicalTime_antitone hβ hu.1 hu.2
    rwa [reversedHyperbolicPhysicalTime_eq_neg_anchor hβ ht, neg_le] at h
  have hAge : t - s = t + reversedHyperbolicPhysicalTime β u := by dsimp only [s]; ring
  have h := reversedHyperbolicRelativePath_apply_of_le (-(δ+1/2)) X p hst ht
  rw [hAge] at h
  dsimp only [s, neg_neg] at h
  exact ⟨by
    simpa only [reversedCanonicalObservedDiracPath, reversedCanonicalUpwardDiracPath, reversedHyperbolicUpwardY,
      reversedHyperbolicPhysicalTime_eq_neg_anchor hβ ht, neg_neg] using congrArg Prod.snd h,
    by
    simpa only [reversedCanonicalObservedDiracPath, reversedCanonicalUpwardDiracPath, reversedHyperbolicUpwardY,
      reversedHyperbolicPhysicalTime_eq_neg_anchor hβ ht, neg_neg] using congrArg Prod.fst h⟩

theorem reversedCanonicalObservedDiracPath_eq_const_above {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0)
    (δ : ℝ) (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) {u : ℝ} (hu : (reversedCanonicalRawPastClock hβ ht : ℝ) ≤ u) :
    let Q := reversedCanonicalObservedDiracPath β t (reversedHyperbolicRelativePath (-(δ+1/2)) t X p)
    Q.x u = 0 ∧ Q.y u = 1 := by
  have hS : 0 < (reversedCanonicalRawPastClock hβ ht : ℝ) := Real.exp_pos _
  have h := reversedHyperbolicPhysicalTime_antitone hβ hS hu
  rw [reversedHyperbolicPhysicalTime_eq_neg_anchor hβ ht] at h
  have hAge : (t + reversedHyperbolicPhysicalTime β u).toNNReal = 0 := by
    apply Real.toNNReal_eq_zero.mpr
    linarith
  simp only [reversedCanonicalObservedDiracPath, hAge]
  have h0 := reversedHyperbolicRelativePath_apply_of_le (-(δ+1/2)) X p (le_refl t) ht
  have hY : hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) (-t) ≠ 0 := Real.exp_ne_zero _
  rw [sub_self, Real.toNNReal_zero, sub_self, zero_div, div_self hY] at h0
  exact ⟨congrArg Prod.snd h0, congrArg Prod.fst h0⟩

/-- Affine normalization at a positive time preserves the power envelope
on the earlier interval. The constant continuation also obeys it. -/
theorem ReversedCanonicalPowerBounds.normalized_prefix {P Q : DiracPath} {a η S : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hS : S ∈ Ioc (0 : ℝ) 1)
    (hP : ReversedCanonicalPowerBounds P a η)
    (hNorm : ∀ u ∈ Ioc (0 : ℝ) S, Q.x u = (P.x u-P.x S)/P.y S ∧ Q.y u = P.y u/P.y S)
    (hConst : ∀ u > S, Q.x u = 0 ∧ Q.y u = 1) :
    ReversedCanonicalPowerBounds Q a η := by
  obtain ⟨C, hC, hP⟩ := hP
  let Y := P.y S
  have hC₀ := zero_lt_one.trans_le hC
  have hY : 0 < Y := (mul_pos (inv_pos.mpr hC₀) (Real.rpow_pos_of_pos hS.1 _)).trans_le (hP S hS).1
  let K := (C+|P.x S|)/Y
  let D := max (max 1 (C*Y)) (max K (S^(-a-η)))
  have hD₁ : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDC : C*Y ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDK : K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDS : S^(-a-η) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hDK' : C/Y ≤ D := (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hY.le).trans hDK
  refine ⟨D, hD₁, fun u hu => ?_⟩
  have hPow : 0 ≤ u^(-a-η) := Real.rpow_nonneg hu.1.le _
  have hPow₁ : 1 ≤ u^(-a-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 hu.2 (by linarith)
  by_cases huS : u ≤ S
  · rw [(hNorm u ⟨hu.1, huS⟩).1, (hNorm u ⟨hu.1, huS⟩).2]
    refine ⟨?_, ?_, ?_⟩
    · calc
        D⁻¹*u^(-a+η) ≤ (C*Y)⁻¹*u^(-a+η) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hC₀ hY) hDC) (Real.rpow_nonneg hu.1.le _)
        _ = (C⁻¹*u^(-a+η))/Y := by rw [mul_inv, div_eq_mul_inv]; ring
        _ ≤ P.y u / Y := div_le_div_of_nonneg_right (hP u hu).1 hY.le
    · calc
        P.y u/Y ≤ (C*u^(-a-η))/Y := div_le_div_of_nonneg_right (hP u hu).2.1 hY.le
        _ = (C/Y)*u^(-a-η) := by ring
        _ ≤ D*u^(-a-η) := mul_le_mul_of_nonneg_right hDK' hPow
    · rw [abs_div, abs_of_pos hY]
      apply le_trans (div_le_div_of_nonneg_right (abs_sub _ _) hY.le)
      calc
        (|P.x u|+|P.x S|)/Y ≤ (C*u^(-a-η)+|P.x S| * u^(-a-η))/Y :=
          div_le_div_of_nonneg_right (add_le_add (hP u hu).2.2
            (le_mul_of_one_le_right (abs_nonneg _) hPow₁)) hY.le
        _ = K*u^(-a-η) := by dsimp only [K]; ring
        _ ≤ D*u^(-a-η) := mul_le_mul_of_nonneg_right hDK hPow
  · rw [(hConst u (lt_of_not_ge huS)).1, (hConst u (lt_of_not_ge huS)).2, abs_zero]
    refine ⟨?_, hPow₁.trans (le_mul_of_one_le_left hPow hD₁),
      mul_nonneg (zero_le_one.trans hD₁) hPow⟩
    apply (inv_mul_le_iff₀ (zero_lt_one.trans_le hD₁)).mpr
    rw [mul_one]
    calc
      u^(-a+η) = u^(-a-η) * u^(2*η) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      _ ≤ u^(-a-η) := mul_le_of_le_one_right hPow (Real.rpow_le_one hu.1.le hu.2 (by positivity))
      _ ≤ S^(-a-η) := Real.rpow_le_rpow_of_nonpos hS.1 (le_of_not_ge huS) (by linarith)
      _ ≤ D := hDS

end SineBetaMom

end
