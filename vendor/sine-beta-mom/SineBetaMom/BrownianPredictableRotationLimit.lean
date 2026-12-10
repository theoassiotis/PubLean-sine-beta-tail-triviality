module

public import SineBetaMom.BrownianPredictableRotationMesh
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- A probability limit of random variables all carrying the same law
carries that law. In particular, this applies to finite-dimensional vectors
built from predictable rotations on refining meshes. -/
theorem hasLaw_of_tendstoInMeasure_sameLaw
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]
    {Z : ℕ → Ω → E} {X : Ω → E}
    (hZ : ∀ n, HasLaw (Z n) ν μ) (hT : TendstoInMeasure μ Z atTop X) :
    HasLaw X ν μ := by
  have h := hT.tendstoInDistribution (fun n => (hZ n).aemeasurable)
  let νp : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have hEq : (fun n => (⟨μ.map (Z n), inferInstance⟩ : ProbabilityMeasure E)) =
      fun _ => νp := by
    funext n
    apply Subtype.ext
    exact (hZ n).map_eq
  have hL := h.tendsto
  rw [hEq] at hL
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).2 inferInstance
  have hProbEq : (⟨μ.map X, inferInstance⟩ : ProbabilityMeasure E) = νp :=
    tendsto_nhds_unique (X := ProbabilityMeasure E) hL (tendsto_const_nhds (X := ProbabilityMeasure E) (x := νp))
  exact ⟨h.aemeasurable_limit, congrArg (fun ρ : ProbabilityMeasure E => (ρ : Measure E)) hProbEq⟩

/-- Any deterministic finite observation of rotated mesh increments has
the same law as the corresponding observation of the original noise. If
these laws are identical across a refining family and the rotated
observations converge in probability, the limit has that law. -/
theorem hasLaw_of_tendstoInMeasure_predictablyRotatedFiniteMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {rank : ℕ → ℕ}
    {t : (n : ℕ) → Fin (rank n+1) → ℝ} (ht : ∀ n, Monotone (t n))
    {c s : (n : ℕ) → Fin (rank n) → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (t n i.castSucc)) _ (c n i))
    (hs : ∀ n i, @Measurable P.Sample ℝ (noisePast P (t n i.castSucc)) _ (s n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω ^ 2 + s n i ω ^ 2 = 1)
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {F : (n : ℕ) → (Fin (rank n) → ℝ × ℝ) → E} (hF : ∀ n, Measurable (F n))
    (hOriginal : ∀ n, HasLaw (fun ω => F n (fun i =>
      noiseIncrement P (t n i.castSucc) (t n i.succ) ω)) ν P.law)
    {X : P.Sample → E}
    (hLimit : TendstoInMeasure P.law (fun n ω => F n (fun i =>
      brownianPlanarOrthogonal reflected (c n i ω) (s n i ω)
        (noiseIncrement P (t n i.castSucc) (t n i.succ) ω))) atTop X) :
    HasLaw X ν P.law := by
  refine hasLaw_of_tendstoInMeasure_sameLaw (fun n => ?_) hLimit
  let original (ω : P.Sample) (i : Fin (rank n)) :=
    noiseIncrement P (t n i.castSucc) (t n i.succ) ω
  let rotated (ω : P.Sample) (i : Fin (rank n)) :=
    brownianPlanarOrthogonal reflected (c n i ω) (s n i ω) (original ω i)
  have hRotated := measurePreserving_predictablyRotatedNoiseOnFiniteMesh hP reflected (ht n)
    (hc n) (hs n) (hUnit n)
  have hZero (i : Fin (rank n)) : ∀ᵐ ω ∂P.law,
      (fun _ : P.Sample => (1 : ℝ)) ω ^ 2 + (fun _ : P.Sample => (0 : ℝ)) ω ^ 2 = 1 :=
    Eventually.of_forall fun _ => by norm_num
  have hUnrotated := measurePreserving_predictablyRotatedNoiseOnFiniteMesh hP false (ht n)
    (fun _ => measurable_const) (fun _ => measurable_const) hZero
  simp only [brownianPlanarOrthogonal, Bool.false_eq_true, ite_false, one_mul, zero_mul,
    sub_zero, zero_add, Prod.mk.eta] at hUnrotated
  refine ⟨((hF n).comp hRotated.measurable).aemeasurable, ?_⟩
  change P.law.map (F n ∘ rotated) = ν
  rw [← Measure.map_map (hF n) hRotated.measurable, hRotated.map_eq, ← hUnrotated.map_eq,
    Measure.map_map (hF n) hUnrotated.measurable]
  exact (hOriginal n).map_eq

end SineBetaMom

end
