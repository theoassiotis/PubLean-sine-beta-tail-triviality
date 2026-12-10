module

public import SineBetaDLR.HilbertWeakLimit
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- A countable family of scalar weak evaluations of a separable Hilbert vector. -/
def hilbertWeakCoordinates (x : H) (k : ℕ) : ℝ :=
  hilbertWeakEmbedding x (denseSeq H k)

theorem continuous_hilbertWeakCoordinates : Continuous (hilbertWeakCoordinates : H → ℕ → ℝ) := by
  apply continuous_pi
  intro k
  exact ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.continuous.clm_apply
    continuous_const : Continuous (fun (x : H) => (InnerProductSpace.toDual ℝ H) x (denseSeq H k)))

theorem injective_hilbertWeakCoordinates : Function.Injective (hilbertWeakCoordinates : H → ℕ → ℝ) := by
  intro x y hxy
  apply (InnerProductSpace.toDual ℝ H).injective
  apply ContinuousLinearMap.ext
  let f := (InnerProductSpace.toDual ℝ H) x
  let g := (InnerProductSpace.toDual ℝ H) y
  have he : (f : H → ℝ) = g := (denseRange_denseSeq H).equalizer f.continuous g.continuous
    (funext fun k => congrFun hxy k)
  exact fun z => congrFun he z

/-- Code images of closed balls are compact, with the weak-dual compactness
provided by Banach–Alaoglu and the Riesz isometry. -/
theorem isCompact_image_hilbertWeakCoordinates_closedBall (R : ℝ) :
    IsCompact ((hilbertWeakCoordinates : H → ℕ → ℝ) '' Metric.closedBall 0 R) := by
  let K : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  let j : WeakDual ℝ H → ℕ → ℝ := fun x k => x (denseSeq H k)
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R
  have hj : Continuous j := continuous_pi fun _ => WeakDual.eval_continuous _
  have hEq : j '' K = (hilbertWeakCoordinates : H → ℕ → ℝ) '' Metric.closedBall 0 R := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      let y := (InnerProductSpace.toDual ℝ H).symm x.toStrongDual
      have hy : y ∈ Metric.closedBall 0 R := by
        change x.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ H) R at hx
        simpa only [y, Metric.mem_closedBall, dist_zero_right,
          (InnerProductSpace.toDual ℝ H).symm.norm_map] using hx
      refine ⟨y, hy, ?_⟩
      funext k
      simp only [hilbertWeakCoordinates, hilbertWeakEmbedding, y, LinearIsometryEquiv.apply_symm_apply,
        WeakDual.toWeakDual_toStrongDual, j]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hilbertWeakEmbedding y, ?_, rfl⟩
      simpa only [K, hilbertWeakEmbedding, mem_preimage, StrongDual.toStrongDual_toWeakDual,
        Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ H).norm_map] using hy
  rw [← hEq]
  exact hK.image hj

variable [MeasurableSpace H] [BorelSpace H]

theorem measurableEmbedding_hilbertWeakCoordinates :
    MeasurableEmbedding (hilbertWeakCoordinates : H → ℕ → ℝ) := by
  have : PolishSpace H := inferInstance
  exact continuous_hilbertWeakCoordinates.measurableEmbedding injective_hilbertWeakCoordinates

/-- Decode the countable evaluations. Only its values on the range will be used. -/
def hilbertWeakCoordinateDecode (z : ℕ → ℝ) : H :=
  measurableEmbedding_hilbertWeakCoordinates.invFun z

theorem measurable_hilbertWeakCoordinateDecode :
    Measurable (hilbertWeakCoordinateDecode : (ℕ → ℝ) → H) :=
  measurableEmbedding_hilbertWeakCoordinates.measurable_invFun

@[simp]
theorem hilbertWeakCoordinateDecode_coordinates (x : H) :
    hilbertWeakCoordinateDecode (hilbertWeakCoordinates x) = x :=
  measurableEmbedding_hilbertWeakCoordinates.leftInverse_invFun x

theorem hilbertWeakCoordinates_decode {z : ℕ → ℝ}
    (hz : z ∈ range (hilbertWeakCoordinates : H → ℕ → ℝ)) :
    hilbertWeakCoordinates (hilbertWeakCoordinateDecode z : H) = z := by
  obtain ⟨x, rfl⟩ := hz
  rw [hilbertWeakCoordinateDecode_coordinates]

/-- The squared norm on the code range, extended by infinity off that range. -/
def hilbertWeakCoordinateSq (z : ℕ → ℝ) : ℝ≥0∞ :=
  if z ∈ range (hilbertWeakCoordinates : H → ℕ → ℝ) then
    ENNReal.ofReal (‖(hilbertWeakCoordinateDecode z : H)‖ ^ 2)
  else ⊤

theorem measurable_hilbertWeakCoordinateSq :
    Measurable (hilbertWeakCoordinateSq (H := H)) := by
  unfold hilbertWeakCoordinateSq
  exact Measurable.ite measurableEmbedding_hilbertWeakCoordinates.measurableSet_range
    ((measurable_hilbertWeakCoordinateDecode (H := H)).norm.pow_const 2).ennreal_ofReal
    measurable_const

@[simp]
theorem hilbertWeakCoordinateSq_coordinates (x : H) :
    hilbertWeakCoordinateSq (H := H) (hilbertWeakCoordinates x) = ENNReal.ofReal (‖x‖ ^ 2) := by
  simp [hilbertWeakCoordinateSq]

theorem hilbertWeakCoordinateSq_le_iff {z : ℕ → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    hilbertWeakCoordinateSq (H := H) z ≤ c ↔
      z ∈ hilbertWeakCoordinates '' Metric.closedBall (0 : H) (Real.sqrt c.toReal) := by
  constructor
  · intro h
    by_cases hz : z ∈ range (hilbertWeakCoordinates : H → ℕ → ℝ)
    · refine ⟨hilbertWeakCoordinateDecode z, ?_, hilbertWeakCoordinates_decode hz⟩
      rw [hilbertWeakCoordinateSq, ite_eq_left hz] at h
      rw [Metric.mem_closedBall, dist_zero_right,
        Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg]
      exact (ENNReal.ofReal_le_iff_le_toReal hc).mp h
    · exact (hc (top_le_iff.mp (by simpa only [hilbertWeakCoordinateSq, ite_eq_right hz] using h))).elim
  · rintro ⟨x, hx, rfl⟩
    rw [hilbertWeakCoordinateSq_coordinates, ENNReal.ofReal_le_iff_le_toReal hc]
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg] at hx
    exact hx

theorem isClosed_hilbertWeakCoordinateSq_sublevel (c : ℝ≥0∞) :
    IsClosed {z | hilbertWeakCoordinateSq (H := H) z ≤ c} := by
  by_cases hc : c = ⊤
  · subst c
    simp only [le_top, Set.ofPred_true, isClosed_univ]
  · have h : {z | hilbertWeakCoordinateSq (H := H) z ≤ c} =
        hilbertWeakCoordinates '' Metric.closedBall (0 : H) (Real.sqrt c.toReal) :=
      Set.ext fun _ => hilbertWeakCoordinateSq_le_iff hc
    rw [h]
    exact (isCompact_image_hilbertWeakCoordinates_closedBall _).isClosed

theorem lowerSemicontinuous_hilbertWeakCoordinateSq :
    LowerSemicontinuous (hilbertWeakCoordinateSq (H := H)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  exact isClosed_hilbertWeakCoordinateSq_sublevel

end

end SineBetaDLR

end
