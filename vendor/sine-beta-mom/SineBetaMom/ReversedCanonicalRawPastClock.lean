module

public import SineBetaMom.ReversedCanonicalRawPast
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Filter MeasureTheory Set unitInterval
open scoped Topology

namespace SineBetaMom

/-- Zero spectral parameter gives the constant canonical vector and the
zero branch at every physical time. -/
theorem reversedCanonicalPowerBoundedPhase_zero_spectral {P : DiracPath} {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (hP : ReversedCanonicalPowerBounds P a η) (u : I) :
    reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy hP (0,u) = 0 := by
  let hA := ReversedCanonicalPowerBounds.intervalIntegrable hP hη₃ hxM hyM
  have hFrame (v : I) : reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA 0) v = (1,0) := by
    have hInt := reversedDiracUnscale_eq_integrals ha zero_le_one hA 0
      (reversedDiracWeightedGlobalSolution_eq ha zero_le_one hA 0) v.property
    have hH : reversedDiracGlobalSolution ha hA 0 v = ![1,0] := by
      simpa only [reversedDiracGlobalSolution, zero_mul, add_zero] using hInt
    unfold reversedCanonicalFrameVector
    rw [hH]
    simp
  have hAngle : (canonicalPhaseStructure ((1,0) : ℝ × ℝ)).arg = 0 := by
    simp [canonicalPhaseStructure_eq]
  let Φ := reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy hP
  let F : C(I, ℝ) := ⟨fun v => Φ (0,v), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have he : F = 0 := by
    apply reversedCanonicalMeasurability_phasePath_unique
    · exact reversedCanonicalPowerBoundedPhase_zero ha hη hη₃ hxM hyM hx hy hP 0
    · intro v
      have h := canonicalPhase_half_coe_of_four_pi
        (reversedCanonicalPowerBoundedPhase_lifts ha hη hη₃ hxM hyM hx hy hP hA 0 v)
      rw [hFrame v, hAngle] at h
      simpa only [F, Φ, ContinuousMap.coe_mk, ContinuousMap.zero_apply, zero_div] using h
  exact congrArg (fun f : C(I,ℝ) => f u) he

/-- The phase realization uses the source branch `α₀=0` at every time. -/
@[simp] theorem reversedCanonicalUpwardPhase_zero_spectral {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (u : I) :
    reversedCanonicalUpwardPhase hβ hδ hX endpoint p (0,u) = 0 := by
  unfold reversedCanonicalUpwardPhase reversedCanonicalPhaseFamily
  split
  · exact reversedCanonicalPowerBoundedPhase_zero_spectral ..
  · rfl

/-- Extend the physical clock by its terminal value for positive logarithmic
 times, retaining the exact clock throughout the source domain. -/
def reversedCanonicalStoppedClock {β : ℝ} (hβ : 0 < β) (t : ℝ) : I :=
  reversedCanonicalRawPastClock hβ (min_le_right t 0)

@[simp] theorem coe_reversedCanonicalStoppedClock {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (reversedCanonicalStoppedClock hβ t : ℝ) = Real.exp (β * min t 0 / 4) := rfl

theorem reversedCanonicalStoppedClock_eq {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    reversedCanonicalStoppedClock hβ t = reversedCanonicalRawPastClock hβ ht := by
  apply Subtype.ext
  rw [coe_reversedCanonicalStoppedClock, coe_reversedCanonicalRawPastClock, min_eq_left ht]

theorem continuous_reversedCanonicalStoppedClock {β : ℝ} (hβ : 0 < β) :
    Continuous (reversedCanonicalStoppedClock hβ) :=
  (Real.continuous_exp.comp (((continuous_id.min continuous_const).const_mul β).div_const 4)).subtype_mk _

private theorem tendsto_reversedCanonicalStoppedClock_atBot {β : ℝ} (hβ : 0 < β) :
    Tendsto (reversedCanonicalStoppedClock hβ) atBot (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  have hEq : (fun t : ℝ => Real.exp ((β/4)*t)) =ᶠ[atBot] fun t =>
      (reversedCanonicalStoppedClock hβ t : ℝ) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [coe_reversedCanonicalStoppedClock, min_eq_left ht]
    congr 1
    ring
  have hMul : Tendsto (fun t : ℝ => (β/4)*t) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (show 0 < β/4 by positivity)).mpr tendsto_id
  exact (Real.tendsto_exp_atBot.comp hMul).congr' hEq

/-- The logarithmic-time version is jointly continuous in spectrum and time,
including the constant extension past the terminal time. -/
def reversedCanonicalUpwardLogPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : C(ℝ × ℝ, ℝ) :=
  ⟨fun v => reversedCanonicalUpwardPhase hβ hδ hX endpoint p (v.1, reversedCanonicalStoppedClock hβ v.2),
    (reversedCanonicalUpwardPhase hβ hδ hX endpoint p).continuous.comp
      (continuous_fst.prodMk ((continuous_reversedCanonicalStoppedClock hβ).comp continuous_snd))⟩

theorem measurable_reversedCanonicalUpwardLogPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    Measurable (reversedCanonicalUpwardLogPhase hβ hδ hX endpoint) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro v
  exact (ContinuousMap.measurable_eval (v.1, reversedCanonicalStoppedClock hβ v.2)).comp
    (measurable_reversedCanonicalUpwardPhase hβ hδ hX endpoint)

theorem reversedCanonicalUpwardLogPhase_apply_of_nonpos {β δ t : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (z : ℝ) (ht : t ≤ 0) :
    reversedCanonicalUpwardLogPhase hβ hδ hX endpoint p (z,t) =
      reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z, reversedCanonicalRawPastClock hβ ht) := by
  simp only [reversedCanonicalUpwardLogPhase, ContinuousMap.coe_mk, reversedCanonicalStoppedClock_eq hβ ht]

/-- Logarithmic time zero corresponds to the physical terminal time one. -/
theorem reversedCanonicalUpwardLogPhase_zero_time {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (z : ℝ) :
    reversedCanonicalUpwardLogPhase hβ hδ hX endpoint p (z,0) =
      reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z,1) := by
  have hClock : reversedCanonicalStoppedClock hβ 0 = 1 := by
    apply Subtype.ext
    simp
  change reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z,reversedCanonicalStoppedClock hβ 0) = _
  rw [hClock]

/-- The entrance limit holds jointly in real spectrum and negative time. -/
theorem tendsto_reversedCanonicalUpwardLogPhase_atBot {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (z : ℝ) :
    Tendsto (fun v : ℝ × ℝ => reversedCanonicalUpwardLogPhase hβ hδ hX endpoint p v)
      (𝓝 z ×ˢ atBot) (𝓝 0) := by
  have h : Tendsto (fun v : ℝ × ℝ => (v.1, reversedCanonicalStoppedClock hβ v.2))
      (𝓝 z ×ˢ atBot) (𝓝 (z, (0 : I))) := by
    rw [nhds_prod_eq]
    exact tendsto_fst.prodMk ((tendsto_reversedCanonicalStoppedClock_atBot hβ).comp tendsto_snd)
  have ht := ((reversedCanonicalUpwardPhase hβ hδ hX endpoint p).continuous.tendsto _).comp h
  simpa only [reversedCanonicalUpwardLogPhase, ContinuousMap.coe_mk, Function.comp_def,
    reversedCanonicalUpwardPhase_zero_time] using ht

end SineBetaMom

end
