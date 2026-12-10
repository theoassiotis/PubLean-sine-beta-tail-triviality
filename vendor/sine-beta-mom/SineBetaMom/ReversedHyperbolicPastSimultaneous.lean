module

public import SineBetaMom.ReversedHyperbolicPastPath
public import SineBetaMom.PhasePathObservationTransport
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- The normalized earlier path varies continuously with its anchor in the
compact-open topology. -/
theorem continuous_reversedHyperbolicRelativePath_anchor (c : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) :
    Continuous (fun t : ℝ => reversedHyperbolicRelativePath c t X p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let a (w : ℝ × ℝ≥0) : ℝ≥0 := (-w.1).toNNReal
  let b (w : ℝ × ℝ≥0) : ℝ≥0 := a w + w.2
  let Y := hyperbolicHeight c (extendOneSidedPath p.1)
  change Continuous (fun w : ℝ × ℝ≥0 => (Y (b w) / Y (a w), (X p (b w) - X p (a w)) / Y (a w)))
  have ha : Continuous a := continuous_real_toNNReal.comp continuous_fst.neg
  have hb : Continuous b := ha.add continuous_snd
  have hY : Continuous Y := continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) c
  have hYa : Continuous (fun w => Y (a w)) := hY.comp (continuous_subtype_val.comp ha)
  have hYb : Continuous (fun w => Y (b w)) := hY.comp (continuous_subtype_val.comp hb)
  have hNZ (w : ℝ × ℝ≥0) : Y (a w) ≠ 0 := Real.exp_ne_zero _
  exact (hYb.div hYa hNZ).prodMk
    (((X p).continuous.comp hb |>.sub ((X p).continuous.comp ha)).div hYa hNZ)

private noncomputable def reversedPastRationalAnchor (t : ℝ) : ℕ → ℚ :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose

private theorem reversedPastRationalAnchor_lt (t : ℝ) (n : ℕ) :
    (reversedPastRationalAnchor t n : ℝ) < t :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.1 n

private theorem reversedPastRationalAnchor_tendsto (t : ℝ) :
    Tendsto (fun n => (reversedPastRationalAnchor t n : ℝ)) atTop (𝓝 t) :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.2

/-- One full event realizes the compact-open factor for all nonpositive
anchor times and for every continuous extension of the negative driver. -/
theorem exists_rawPast_reversedHyperbolicRelativePath_simultaneous
    {μB μW : Measure OneSidedRealPath} (c : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight c (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    ∃ F : ℝ → BrownianDriverPath → ReversedHyperbolicRelativePath,
      (∀ t ≤ 0,
        @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t) inferInstance
          (F t)) ∧
      ∀ᵐ p ∂μB.prod μW, ∀ B : BrownianDriverPath,
        (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
          ∀ t ≤ 0, F t B = reversedHyperbolicRelativePath c t X p := by
  classical
  let Q := {q : ℚ // (q : ℝ) ≤ 0}
  have hq (q : Q) := exists_rawPast_reversedHyperbolicRelativePath
    (μB := μB) (μW := μW) c q.property X hLeft
  choose G hG hG_eq using hq
  let q (t : ℝ) (ht : t ≤ 0) (n : ℕ) : Q :=
    ⟨reversedPastRationalAnchor t n, (reversedPastRationalAnchor_lt t n).le.trans ht⟩
  let F (t : ℝ) (B : BrownianDriverPath) : ReversedHyperbolicRelativePath :=
    if ht : t ≤ 0 then limUnder atTop (fun n => G (q t ht n) B)
    else ContinuousMap.const _ (1,0)
  have hF (t : ℝ) (ht : t ≤ 0) :
      @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t) inferInstance
        (F t) := by
    let _ : MeasurableSpace BrownianDriverPath := continuousDriverPast t
    have hFG (n : ℕ) : Measurable (G (q t ht n)) :=
      (hG (q t ht n)).mono (continuousDriverPast_mono (reversedPastRationalAnchor_lt t n).le) le_rfl
    simpa only [F, dite_eq_left ht] using
      (StronglyMeasurable.limUnder (l := atTop) fun n => (hFG n).stronglyMeasurable).measurable
  refine ⟨F,hF,?_⟩
  filter_upwards [ae_all_iff.mpr hG_eq] with p hp B hB t ht
  simp only [F, dite_eq_left ht]
  have hPath (n : ℕ) :
      G (q t ht n) B = reversedHyperbolicRelativePath c (reversedPastRationalAnchor t n : ℝ) X p :=
    hp (q t ht n) B hB
  simp only [hPath]
  exact ((continuous_reversedHyperbolicRelativePath_anchor c X p).continuousAt.tendsto.comp
    (reversedPastRationalAnchor_tendsto t)).limUnder_eq

/-- The source horizontal Itô process with its exact joint clock law and the
simultaneously valid raw-past normalized geometry, for real tilt. -/
theorem exists_realTilt_hyperbolicWeightedProcess_with_rawPast
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) :
    ∃ (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
      (F : ℝ → BrownianDriverPath → ReversedHyperbolicRelativePath),
      Measurable X ∧
      (∀ᵐ p ∂μB.prod μW, X p 0 = 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
        (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
            (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
        atTop (fun p => X p b - X p a)) ∧
      (μB.prod μW).map (fun p => (p.1, X p)) =
        (μB.prod μW).map (fun p => (p.1, hyperbolicHorizontalClockPath δ p.1 p.2)) ∧
      (∀ t ≤ 0, @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t)
        inferInstance (F t)) ∧
      ∀ᵐ p ∂μB.prod μW, ∀ B : BrownianDriverPath,
        (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
          ∀ t ≤ 0, F t B = reversedHyperbolicRelativePath (δ+1/2) t X p := by
  obtain ⟨X,hX,h0,hLeft,_⟩ := exists_hyperbolicWeightedProcess_rawPastRelativePath hB hW (δ+1/2)
  obtain ⟨F,hF,hEq⟩ := exists_rawPast_reversedHyperbolicRelativePath_simultaneous (δ+1/2) X hLeft
  exact ⟨X,F,hX,h0,hLeft,map_hyperbolicHorizontalPath_eq_clock hB hW δ hX h0 hLeft,hF,hEq⟩

end SineBetaMom

end
