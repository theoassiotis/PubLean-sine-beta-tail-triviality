module

public import SineBetaMom.ReversedCanonicalRawPastPrefix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal Topology

namespace SineBetaMom

theorem hyperbolicDecayRate_nonneg_of_realTilt {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    0 ≤ hyperbolicDecayRate β δ := by
  unfold hyperbolicDecayRate
  positivity

/-- The literal jointly continuous real-spectral phase of the upward
Brownian geometry. At exceptional geometries the completion is zero. -/
def reversedCanonicalUpwardPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    (OneSidedRealPath × OneSidedRealPath) → C(ℝ × I, ℝ) :=
  reversedCanonicalPhaseFamily (reversedCanonicalUpwardDiracPath β δ X endpoint)
    (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ) (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)
    (measurable_reversedCanonicalUpwardDiracPath_x β δ hX endpoint)
    (measurable_reversedCanonicalUpwardDiracPath_y β δ X endpoint)
    (continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint)
    (continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint)

theorem measurable_reversedCanonicalUpwardPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    Measurable (reversedCanonicalUpwardPhase hβ hδ hX endpoint) :=
  measurable_reversedCanonicalPhaseFamily ..

/-- At every regular sample the measurable phase is precisely the global
canonical lift, with the same (A-iB) convention and branch. -/
theorem reversedCanonicalUpwardPhase_eq_globalPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath)
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) :
    let P := reversedCanonicalUpwardDiracPath β δ X endpoint p
    let a := hyperbolicDecayRate β δ
    ∃ (C : ℝ) (hC : 0 < C)
      (hL : ∀ u ∈ Ioc (0 : ℝ) 1, C⁻¹ * u^(-a+1/8) ≤ P.y u)
      (hU : ∀ u ∈ Ioc (0 : ℝ) 1, P.y u ≤ C * u^(-a-1/8))
      (hH : ∀ u ∈ Ioc (0 : ℝ) 1, |P.x u| ≤ C * u^(-a-1/8))
      (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1),
      reversedCanonicalUpwardPhase hβ hδ hX endpoint p = reversedCanonicalGlobalPhase
        (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ) hC (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)
        (continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint p)
        (continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint p) hL hU hH hA := by
  let hₓ := measurable_reversedCanonicalUpwardDiracPath_x β δ hX endpoint
  let hᵧ := measurable_reversedCanonicalUpwardDiracPath_y β δ X endpoint
  refine ⟨hp.choose, zero_lt_one.trans_le hp.choose_spec.1, fun u hu => (hp.choose_spec.2 u hu).1,
    fun u hu => (hp.choose_spec.2 u hu).2.1, fun u hu => (hp.choose_spec.2 u hu).2.2,
    ReversedCanonicalPowerBounds.intervalIntegrable hp (by norm_num)
      (hₓ.comp (measurable_const.prodMk measurable_id)) (hᵧ.comp (measurable_const.prodMk measurable_id)), ?_⟩
  unfold reversedCanonicalUpwardPhase
  rw [reversedCanonicalPhaseFamily_eq _ _ _ _ _ _ _ _ hp]
  rfl

/-- The physical entrance of the canonical lift is normalized simultaneously
for all real spectral parameters. -/
@[simp] theorem reversedCanonicalUpwardPhase_zero_time {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (z : ℝ) :
    reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z,0) = 0 := by
  unfold reversedCanonicalUpwardPhase reversedCanonicalPhaseFamily
  split
  · exact reversedCanonicalPowerBoundedPhase_zero ..
  · rfl

private def reversedCanonicalObservedPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (t : ℝ) :
    ReversedHyperbolicRelativePath → C(ℝ × I, ℝ) :=
  reversedCanonicalPhaseFamily (reversedCanonicalObservedDiracPath β t)
    (hyperbolicDecayRate_nonneg_of_realTilt hβ hδ) (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)
    (measurable_reversedCanonicalObservedDiracPath_x β t)
    (measurable_reversedCanonicalObservedDiracPath_y β t)
    (continuousOn_reversedCanonicalObservedDiracPath_x β t)
    (continuousOn_reversedCanonicalObservedDiracPath_y β t)

private theorem measurable_reversedCanonicalObservedPhase {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (t : ℝ) :
    Measurable (reversedCanonicalObservedPhase hβ hδ t) :=
  measurable_reversedCanonicalPhaseFamily ..

private theorem reversedCanonicalObservedPhase_eq_upwardPhase {β δ t : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (ht : t ≤ 0)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath)
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) (z : ℝ) :
    reversedCanonicalObservedPhase hβ hδ t (reversedHyperbolicRelativePath (-(δ+1/2)) t X p)
      (z, reversedCanonicalRawPastClock hβ ht) =
    reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z, reversedCanonicalRawPastClock hβ ht) := by
  let S := reversedCanonicalRawPastClock hβ ht
  have hS : (S : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, S.property.2⟩
  have ha := hyperbolicDecayRate_nonneg_of_realTilt hβ hδ
  have hη : 0 ≤ (1/8 : ℝ) := by norm_num
  let Q := reversedCanonicalObservedDiracPath β t (reversedHyperbolicRelativePath (-(δ+1/2)) t X p)
  have hN (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) (S : ℝ)) :
      let P := reversedCanonicalUpwardDiracPath β δ X endpoint p
      Q.x u = (P.x u - P.x S)/P.y S ∧ Q.y u = P.y u/P.y S :=
    reversedCanonicalObservedDiracPath_eq_normalized hβ ht δ X endpoint p hu
  have hC (u : ℝ) (hu : (S : ℝ) < u) : Q.x u = 0 ∧ Q.y u = 1 :=
    reversedCanonicalObservedDiracPath_eq_const_above hβ ht δ X p hu.le
  have hQ : ReversedCanonicalPowerBounds Q (hyperbolicDecayRate β δ) (1/8) :=
    ReversedCanonicalPowerBounds.normalized_prefix ha hη hS hp hN hC
  unfold reversedCanonicalObservedPhase reversedCanonicalUpwardPhase
  rw [reversedCanonicalPhaseFamily_eq (reversedCanonicalObservedDiracPath β t) ha hη (by norm_num)
      _ _ _ _ (ω := reversedHyperbolicRelativePath (-(δ+1/2)) t X p) hQ,
    reversedCanonicalPhaseFamily_eq (reversedCanonicalUpwardDiracPath β δ X endpoint) ha hη (by norm_num)
      _ _ _ _ (ω := p) hp]
  symm
  exact reversedCanonicalPowerBoundedPhase_eq_of_normalized_prefix ha hη (by norm_num) hS
    _ _ _ _ _ _ _ _ hp hQ hN z S le_rfl

/-- The phase is determined by the geometry and the entrance. A real
terminal point is used only later when taking a spectral level set. -/
theorem reversedCanonicalUpwardPhase_endpoint_eq {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (q₁ q₂ : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    reversedCanonicalUpwardPhase hβ hδ hX q₁ p = reversedCanonicalUpwardPhase hβ hδ hX q₂ p := by
  classical
  by_cases hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X q₁ p)
      (hyperbolicDecayRate β δ) (1/8)
  · have hp' : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X q₂ p)
        (hyperbolicDecayRate β δ) (1/8) := hp
    apply ContinuousMap.ext
    rintro ⟨z,u⟩
    by_cases hu₀ : u = 0
    · rw [hu₀, reversedCanonicalUpwardPhase_zero_time, reversedCanonicalUpwardPhase_zero_time]
    · have hu : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (fun h => hu₀ (Subtype.ext h.symm))
      let t := -reversedHyperbolicPhysicalTime β u
      have ht : t ≤ 0 := neg_nonpos.mpr (reversedHyperbolicPhysicalTime_nonneg hβ ⟨hu,u.property.2⟩)
      have hClock : reversedCanonicalRawPastClock hβ ht = u := by
        apply Subtype.ext
        rw [coe_reversedCanonicalRawPastClock]
        have hArg : β*t/4 = Real.log u := by
          dsimp only [t, reversedHyperbolicPhysicalTime]
          field_simp [hβ.ne']
        rw [hArg, Real.exp_log hu]
      rw [← hClock]
      exact (reversedCanonicalObservedPhase_eq_upwardPhase hβ hδ ht hX q₁ p hp z).symm.trans
        (reversedCanonicalObservedPhase_eq_upwardPhase hβ hδ ht hX q₂ p hp' z)
  · have hp' : ¬ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X q₂ p)
        (hyperbolicDecayRate β δ) (1/8) := hp
    simp only [reversedCanonicalUpwardPhase, reversedCanonicalPhaseFamily, dite_eq_right hp, dite_eq_right hp']

/-- The source canonical phase is a function of the exact raw negative past
at each nonpositive time. One full event works for all anchors, all real
spectral parameters and every continuous extension of the negative driver. -/
theorem exists_reversedCanonicalRawPastPhase_of_weightedLeftSums
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a))
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    ∃ raw : ℝ → ℝ → BrownianDriverPath → ℝ,
      (∀ z t, t ≤ 0 →
        @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance (raw z t)) ∧
      ∀ᵐ p ∂μB.prod μW,
        ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
          (hyperbolicDecayRate β δ) (1/8) ∧
        ∀ B : BrownianDriverPath, (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
          ∀ (z t : ℝ) (ht : t ≤ 0), raw z t B =
            reversedCanonicalUpwardPhase hβ hδ hX endpoint p (z, reversedCanonicalRawPastClock hβ ht) := by
  classical
  obtain ⟨F, hF, hEq⟩ := exists_rawPast_reversedHyperbolicRelativePath_simultaneous
    (-(δ+1/2)) X hLeft
  let raw (z t : ℝ) (B : BrownianDriverPath) :=
    if ht : t ≤ 0 then reversedCanonicalObservedPhase hβ hδ t (F t B)
      (z, reversedCanonicalRawPastClock hβ ht) else 0
  have hRaw (z t : ℝ) (ht : t ≤ 0) :
      @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance (raw z t) := by
    let _ : MeasurableSpace BrownianDriverPath := continuousDriverPast t
    simp only [raw, dite_eq_left ht]
    exact (ContinuousMap.measurable_eval _).comp ((measurable_reversedCanonicalObservedPhase hβ hδ t).comp (hF t ht))
  refine ⟨raw, hRaw, ?_⟩
  have hδ' : -1/2 < δ := by linarith
  have hη : 0 < (1/8 : ℝ) := by norm_num
  filter_upwards [hEq, ae_reversedHyperbolicUpward_growth_of_weightedLeftSums hB hW hβ hδ' hη hX h0 hLeft] with p hp hg
  have hP : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8) := hg
  refine ⟨hP, fun B hB z t ht => ?_⟩
  simp only [raw, dite_eq_left ht, hp B hB t ht]
  exact reversedCanonicalObservedPhase_eq_upwardPhase hβ hδ ht hX endpoint p hP z

end SineBetaMom

end
