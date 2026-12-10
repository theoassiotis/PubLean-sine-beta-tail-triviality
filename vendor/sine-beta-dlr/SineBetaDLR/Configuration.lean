module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Locally finite integer-valued Borel measures on the real line (Section 1.2).
Every bounded Borel set has finite natural mass. -/
structure Configuration where
  measure : Measure ℝ
  naturalMass : ∀ s : Set ℝ, MeasurableSet s → Bornology.IsBounded s →
    ∃ n : ℕ, measure s = n

namespace Configuration

instance : MeasurableSpace Configuration :=
  MeasurableSpace.comap Configuration.measure inferInstance

theorem measurable_measure : Measurable Configuration.measure :=
  comap_measurable _

theorem measurable_apply {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun γ : Configuration => γ.measure s) :=
  (Measure.measurable_coe hs).comp measurable_measure

def count (γ : Configuration) (s : Set ℝ) : ℕ :=
  ⌊(γ.measure s).toReal⌋₊

theorem measure_eq_count (γ : Configuration) {s : Set ℝ}
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    γ.measure s = γ.count s := by
  obtain ⟨n, hn⟩ := γ.naturalMass s hs hb
  simp [count, hn]

def Inside (s : Set ℝ) : Set Configuration := {γ | γ.measure sᶜ = 0}

def fibre (s : Set ℝ) (n : ℕ) : Set Configuration :=
  {γ | γ ∈ Inside s ∧ γ.measure s = n}

def Simple (γ : Configuration) : Prop :=
  ∀ x : ℝ, γ.measure {x} ≤ 1

def restrict (γ : Configuration) (s : Set ℝ) (hs : MeasurableSet s) : Configuration where
  measure := γ.measure.restrict s
  naturalMass t ht hb := by
    rw [Measure.restrict_apply ht]
    exact γ.naturalMass (t ∩ s) (ht.inter hs) (hb.subset inter_subset_left)

def add (η ξ : Configuration) : Configuration where
  measure := η.measure + ξ.measure
  naturalMass s hs hb := by
    obtain ⟨n, hn⟩ := η.naturalMass s hs hb
    obtain ⟨m, hm⟩ := ξ.naturalMass s hs hb
    exact ⟨n + m, by simp [Measure.add_apply, hn, hm]⟩

def ofTuple {n : ℕ} (x : Fin n → ℝ) : Configuration where
  measure := ∑ i, Measure.dirac (x i)
  naturalMass s _hs _hb := by
    classical
    refine ⟨∑ i, if x i ∈ s then 1 else 0, ?_⟩
    rw [Measure.finsetSum_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hx : x i ∈ s <;> simp [Measure.dirac_apply, hx]

/-- The convention of Section 1.2, `θ_t γ(A) = γ(A + t)`. -/
def translate (t : ℝ) (γ : Configuration) : Configuration where
  measure := γ.measure.map (fun x : ℝ => x - t)
  naturalMass s hs hb := by
    have hf : Measurable (fun x : ℝ => x - t) := measurable_id.sub_const t
    rw [Measure.map_apply hf hs]
    apply γ.naturalMass _ (hf hs)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖t‖, fun x hx => ?_⟩
    have hxt : x - t ∈ s := hx
    calc
      ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ C + ‖t‖ := add_le_add (hC _ hxt) le_rfl

/-- The vague topology from the compactly supported continuous tests. -/
@[instance_reducible]
def vagueTopology : TopologicalSpace Configuration :=
  ⨅ f : {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f},
    TopologicalSpace.induced (fun γ : Configuration => ∫ x, f.val x ∂γ.measure)
      inferInstance

end Configuration

abbrev PointProcess := ProbabilityMeasure Configuration

def IsStationary (P : PointProcess) : Prop :=
  ∀ t : ℝ, (P : Measure Configuration).map (Configuration.translate t) = P

end

end SineBetaDLR

end
