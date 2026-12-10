module

public import CollisionNoncollision.RationalTrajectoryExtension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Probability.Kernel.Composition.MapComap

                                                                             
                        

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section

@[instance_reducible]
def configurationPathMetric : MetricSpace Configuration := by
  letI := metrizable_configuration
  exact TopologicalSpace.metrizableSpaceMetric Configuration

attribute [local instance] configurationPathMetric

local instance : BorelSpace Configuration := SineBetaDLR.Configuration.vague_borelSpace

local instance : Nonempty Configuration :=
  ⟨SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0⟩

def CanonicalRationalPathGood (F : ℕ → Set Configuration) (ω : ℚ≥0 → Configuration) : Prop :=
  IsContinuousRationalTrajectory F ω

def deadPath : Path :=
  ⟨fun _ => cemetery, fun _ => continuous_const.continuousWithinAt,
    continuous_const.continuousOn, fun _ _ _ _ => rfl⟩

def rationalPathOnGood (F : ℕ → Set Configuration) (hF : ∀ n, IsCompact (F n))
    (ω : {ω // CanonicalRationalPathGood F ω}) : Path := by
  have hc : Continuous (fun t => Sum.inl (rationalTrajectoryExtend ω.val t) : Time → State) :=
    continuous_inl.comp (continuous_rationalTrajectoryExtend hF ω.property)
  refine ⟨_, fun _ => hc.continuousWithinAt, hc.continuousOn, ?_⟩
  intro _ _ _ hs
  exact (Sum.inl_ne_inr hs).elim

def canonicalRationalPath (F : ℕ → Set Configuration) (hF : ∀ n, IsCompact (F n))
    (ω : ℚ≥0 → Configuration) : Path :=
  if h : CanonicalRationalPathGood F ω then rationalPathOnGood F hF ⟨ω, h⟩ else deadPath

theorem measurableSet_canonicalRationalPathGood {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) : MeasurableSet {ω | CanonicalRationalPathGood F ω} :=
  measurableSet_isContinuousRationalTrajectory fun n => (hF n).isClosed.measurableSet

theorem measurable_canonicalRationalPath {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) : Measurable (canonicalRationalPath F hF) := by
  unfold canonicalRationalPath
  change Measurable (fun ω => if h : ω ∈ {ω | CanonicalRationalPathGood F ω}
    then rationalPathOnGood F hF ⟨ω, h⟩ else deadPath)
  apply Measurable.dite _ measurable_const (measurableSet_canonicalRationalPathGood hF)
  apply measurable_comap_iff.mpr
  apply measurable_pi_iff.mpr
  intro t
  apply measurable_inl.comp
  apply measurable_of_tendsto_metrizable
    (f := fun n ω => ω.val (rationalTimeApproximation t n))
    (fun n => (measurable_pi_apply (rationalTimeApproximation t n)).comp measurable_subtype_coe)
  exact tendsto_pi_nhds.mpr fun ω => tendsto_rationalTrajectoryExtend hF ω.property t

theorem canonicalRationalPath_eval {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    {ω : ℚ≥0 → Configuration} (hω : CanonicalRationalPathGood F ω) (q : ℚ≥0) :
    (canonicalRationalPath F hF ω).val (rationalNNReal q) = .inl (ω q) := by
  rw [canonicalRationalPath, dite_eq_left hω]
  exact congrArg Sum.inl (rationalTrajectoryExtend_eq hF hω q)

theorem canonicalRationalPath_ne_cemetery {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    {ω : ℚ≥0 → Configuration} (hω : CanonicalRationalPathGood F ω) (t : Time) :
    (canonicalRationalPath F hF ω).val t ≠ cemetery := by
  rw [canonicalRationalPath, dite_eq_left hω]
  exact Sum.inl_ne_inr

/-- Once rational paths are supported on the continuous trajectories, this
pushforward preserves their initial states and exact coordinate laws. -/
def canonicalRationalPathKernel {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration)) : PathKernel :=
  L.map (canonicalRationalPath F hF)

instance {F : ℕ → Set Configuration} (hF : ∀ n, IsCompact (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration)) [IsMarkovKernel L] :
    IsMarkovKernel (canonicalRationalPathKernel hF L) := by
  unfold canonicalRationalPathKernel
  exact Kernel.IsMarkovKernel.map L (measurable_canonicalRationalPath hF)

theorem canonicalRationalPathKernel_coordinate {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) (L : Kernel Configuration (ℚ≥0 → Configuration))
    (θ : Configuration) (hθ : ∀ᵐ ω ∂L θ, CanonicalRationalPathGood F ω) (q : ℚ≥0) :
    ((canonicalRationalPathKernel hF L) θ).map (fun ω => ω.val (rationalNNReal q)) =
      (L θ).map (fun ω => Sum.inl (ω q)) := by
  rw [canonicalRationalPathKernel, Kernel.map_apply _ (measurable_canonicalRationalPath hF),
    Measure.map_map (measurable_pathEval _) (measurable_canonicalRationalPath hF)]
  exact Measure.map_congr (hθ.mono fun ω hω => canonicalRationalPath_eval hF hω q)

theorem canonicalRationalPathKernel_starts {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) (L : Kernel Configuration (ℚ≥0 → Configuration))
    (θ : Configuration) (hθ : ∀ᵐ ω ∂L θ, CanonicalRationalPathGood F ω)
    (hStart : ∀ᵐ ω ∂L θ, ω 0 = θ) :
    StartsAt (canonicalRationalPathKernel hF L) θ := by
  unfold StartsAt canonicalRationalPathKernel
  rw [Kernel.map_apply _ (measurable_canonicalRationalPath hF)]
  have hMeas : MeasurableSet {ω : Path | ω.val 0 = Sum.inl θ} := by
    change MeasurableSet ((fun ω : Path => ω.val 0) ⁻¹' {Sum.inl θ})
    apply measurable_pathEval 0
    simpa only [image_singleton] using (measurableSet_singleton θ).inl_image (β := Unit)
  apply (ae_map_iff (measurable_canonicalRationalPath hF).aemeasurable hMeas).mpr
  filter_upwards [hθ, hStart] with ω hω hs
  simpa only [rationalNNReal_zero, hs] using canonicalRationalPath_eval hF hω 0

end

end CollisionNoncollision

end
