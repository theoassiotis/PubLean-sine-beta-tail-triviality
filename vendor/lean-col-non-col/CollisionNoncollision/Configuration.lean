module

public import SineBetaDLR.ConfigurationStandardBorel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Configuration space and factorial measures, arXiv:2607.22333v1, §§1.1–1.2. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Locally finite, nonnegative integer-valued Borel measures, with arbitrary multiplicities. -/
abbrev Configuration := SineBetaDLR.Configuration

abbrev Law := ProbabilityMeasure Configuration
abbrev Tuple (n : ℕ) := Fin n → ℝ

instance : Nonempty Configuration :=
  ⟨SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0⟩

instance : TopologicalSpace Configuration := SineBetaDLR.Configuration.vagueTopology

instance : BorelSpace Configuration := SineBetaDLR.Configuration.vague_borelSpace

def window (r : ℝ) : Set ℝ := Ioo (-r) r

theorem measurableSet_window (r : ℝ) : MeasurableSet (window r) := measurableSet_Ioo

def interior (r : ℝ) (θ : Configuration) : Configuration :=
  θ.restrict (window r) (measurableSet_window r)

def exterior (r : ℝ) (θ : Configuration) : Configuration :=
  θ.restrict (window r)ᶜ (measurableSet_window r).compl

def windowTuples (r : ℝ) (n : ℕ) : Set (Tuple n) :=
  Set.pi univ (fun _ => window r)

def sector (r : ℝ) (n : ℕ) : Set Configuration :=
  {θ | θ.measure (window r) = n}

def insideSector (r : ℝ) (n : ℕ) : Set Configuration :=
  SineBetaDLR.Configuration.fibre (window r) n

def collision : Set Configuration :=
  {θ | ∃ x : ℝ, 2 ≤ θ.measure {x}}

/-- `(x,j)` is one of the particles at `x`, with `j` running through its multiplicity. -/
def Particle (θ : Configuration) :=
  {p : ℝ × ℕ // p.2 < θ.count {p.1}}

def position {θ : Configuration} (i : Particle θ) : ℝ := i.val.1

/-- Ordered injective tuples of particle indices, including tuples with repeated positions. -/
def factorialMeasure (θ : Configuration) (n : ℕ) : Measure (Tuple n) :=
  Measure.sum (fun i : Fin n ↪ Particle θ => Measure.dirac (position ∘ i))

def Symmetric {n : ℕ} {α : Type*} (f : Tuple n → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Tuple n), f (x ∘ σ) = f x

/-- Factorial correlation identity, expressed for all nonnegative Borel test functions. -/
def IsCorrelation (μ : Law) (n : ℕ) (ρ : Tuple n → ℝ≥0) : Prop :=
  Measurable ρ ∧ LocallyIntegrable (fun x => (ρ x : ℝ)) volume ∧ Symmetric ρ ∧
    ∀ f : Tuple n → ℝ≥0∞, Measurable f →
      (∫⁻ θ, ∫⁻ x, f x ∂(factorialMeasure θ n) ∂(μ : Measure Configuration)) =
        ∫⁻ x, f x * (ρ x : ℝ≥0∞)

end

end CollisionNoncollision

end
