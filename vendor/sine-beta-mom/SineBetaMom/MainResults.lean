module

public import SineBetaMom.CorrelationDensityLimit
public import SineBetaMom.FiniteCountMoments
public import SineBetaMom.OnePointAsymptotic
public import SineBetaMom.SzegoBlock

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace SineBetaMom

/-- Equation (21) bounds the second moments of all compact factorial tests. -/
theorem finiteCorrelationTestSquareBound_of_uniform (hUniform : finiteScaledCorrelationUniform)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) : FiniteCorrelationTestSquareBound β m := by
  intro f
  let g (x : Angles m) := (f x : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp f.continuous
  have hRange : IsCompact (Set.range f) := f.hasCompactSupport.isCompact_range f.continuous
  obtain ⟨B, hB⟩ := hRange.isBounded.subset_closedBall (0 : ℝ≥0)
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Angles m)
  have hgB (x : Angles m) : |g x| ≤ max 0 B := by
    have h := hB (Set.mem_range_self x)
    have h' : dist (f x) 0 ≤ B := Metric.mem_closedBall.mp h
    have h'' : |g x| ≤ B := by simpa [g, NNReal.dist_eq, Real.dist_eq] using h'
    exact h''.trans (le_max_right _ _)
  have hout (x : Angles m) (hx : x ∉ Set.pi univ (fun _ : Fin m => Icc (-R) R)) : g x = 0 := by
    have h : x ∉ tsupport f := by
      intro ht
      have hDist : dist x (0 : Angles m) ≤ R := Metric.mem_closedBall.mp (hR ht)
      apply hx
      refine Set.mem_pi.mpr fun i _ => ?_
      have hc := (dist_le_pi_dist x (0 : Angles m) i).trans hDist
      exact abs_le.mp (by simpa [Real.dist_eq] using hc)
    have he : f x = 0 := by
      by_contra hh
      exact h (subset_closure (show x ∈ Function.support f from hh))
    simp [g, he]
  obtain ⟨C, hC, hC'⟩ := exists_integral_finiteFactorialSum_sq_bound hUniform hβ hg
    (le_max_left 0 B) hgB hout
  exact ⟨C, hC, Eventually.of_forall hC'⟩

/-- The reference Sineβ local-limit input for the ordered factorial statistics. -/
def sineBetaFactorialLocalLimitExistence : Prop :=
  ∀ (β : ℝ) (m : ℕ), 0 < β → 0 < m → ∀ S : PhaseModel, IsPhaseModel S β 0 →
    Nonempty (SineBetaFactorialLocalLimit β m S)

/-- Theorem 1.8 with only the one-point asymptotic, sharp multipoint estimate,
and the two coupling inputs. Finite factorial moments are obtained from (21). -/
theorem theorem1_8_of_couplingExistence (hOnePoint : lemma2_6) (hSharp : theorem2_11)
    (hJacobi : jacobiZetaCouplingExistence) (hSine : sineBetaFactorialLocalLimitExistence) :
    theorem1_8 :=
  theorem1_8_of_localLimit_inputs hOnePoint hSharp hJacobi hSine
    (fun _ m hβ _ => finiteCorrelationTestSquareBound_of_uniform
      (finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11 hOnePoint hSharp) hβ m)

/-- Both conclusions of Theorem 1.7 and the corrected Theorem 1.8, conditional
on the exact cited finite ensemble identities and the two limit inputs. -/
theorem mainTheorems_of_externalInputs (hKN : KillipNenciuFiniteEvaluations)
    (hImag : VerblunskyImaginaryMGF) (hReal : VerblunskyRealMoment)
    (hMorris : CircularMorrisIntegral) (hGamma : GammaShiftProductAsymptotic)
    (hJacobi : jacobiZetaCouplingExistence) (hSine : sineBetaFactorialLocalLimitExistence) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  have hOnePoint := lemma2_6_of_morris_and_gammaShiftAsymptotic hMorris hGamma
  have hSharp := theorem2_11_of_section3_inputs hKN hImag hReal hOnePoint
  exact ⟨theorem1_7_integer_of_couplingExistence hOnePoint hSharp hJacobi,
    theorem1_7_real_of_couplingExistence hOnePoint hSharp hJacobi,
    theorem1_8_of_couplingExistence hOnePoint hSharp hJacobi hSine⟩

end SineBetaMom

end
