module

public import CollisionNoncollision.Form
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Path laws and proper association for the hitting conclusions in §1.2. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

abbrev Time := ℝ≥0
abbrev State := Configuration ⊕ Unit

def cemetery : State := .inr ()

def IsDiffusionPath (ω : Time → State) : Prop :=
  (∀ t, ContinuousWithinAt ω (Ici t) t) ∧
    ContinuousOn ω {t | ω t ≠ cemetery} ∧
    ∀ s t : Time, s ≤ t → ω s = cemetery → ω t = cemetery

/-- The canonical path type carries the trajectory conditions before taking the
coordinate σ-field. Its cemetery is absorbing. -/
def Path := {ω : Time → State // IsDiffusionPath ω}

instance : MeasurableSpace Path :=
  MeasurableSpace.comap (fun ω : Path => ω.val) inferInstance

abbrev PathKernel := ProbabilityTheory.Kernel Configuration Path

def onState (f : Configuration → ℝ) : State → ℝ :=
  Sum.elim f (fun _ => 0)

def transition (P : PathKernel) (t : Time) (f : Configuration → ℝ)
    (θ : Configuration) : ℝ :=
  ∫ ω, onState f (ω.val t) ∂(P θ)

@[instance_reducible]
def pathFiltration (t : Time) : MeasurableSpace Path :=
  ⨆ s : Iic t, MeasurableSpace.comap (fun ω : Path => ω.val s.val) inferInstance

def IsPathStoppingTime (τ : Path → WithTop Time) : Prop :=
  ∀ t : Time, @MeasurableSet Path (pathFiltration t) {ω | τ ω ≤ (t : WithTop Time)}

def IsBeforeStoppingTime (τ : Path → WithTop Time) (A : Set Path) : Prop :=
  ∀ t : Time, @MeasurableSet Path (pathFiltration t) (A ∩ {ω | τ ω ≤ (t : WithTop Time)})

def StartsAt (P : PathKernel) (θ : Configuration) : Prop :=
  ∀ᵐ ω ∂(P θ), ω.val 0 = .inl θ

def IsSymmetricLawFamily (μ : Law) (P : PathKernel) : Prop :=
  ∀ (t : Time) (f g : Configuration → ℝ), Measurable f → Measurable g →
    Bornology.IsBounded (range f) → Bornology.IsBounded (range g) →
      (∫ θ, f θ * transition P t g θ ∂(μ : Measure Configuration)) =
        ∫ θ, g θ * transition P t f θ ∂(μ : Measure Configuration)

/-- The time-homogeneous strong Markov identity at finite stopping times before the cemetery. -/
def StrongMarkovAt (P : PathKernel) (θ : Configuration) : Prop :=
  ∀ (τ : Path → WithTop Time) (A : Set Path), IsPathStoppingTime τ →
    IsBeforeStoppingTime τ A → ∀ (s : Time) (f : Configuration → ℝ),
    Measurable f → Bornology.IsBounded (range f) →
    let finitePast := A ∩ {ω | τ ω < ⊤}
    (∫ ω in finitePast, onState f (ω.val ((τ ω).untopD 0 + s)) ∂(P θ)) =
      ∫ ω in finitePast, onState (transition P s f) (ω.val ((τ ω).untopD 0)) ∂(P θ)

/-- Identification of the transition semigroup by the variational resolvent of the closure. -/
def RealizesForm (μ : Law) (P : PathKernel) : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ f : Configuration → ℝ, Measurable f →
    MemLp f 2 (μ : Measure Configuration) →
    let u := fun θ => ∫ t in Ici (0 : ℝ), Real.exp (-a * t) *
      transition P t.toNNReal f θ
    ClosedDomain μ u ∧
      ∀ v, ClosedDomain μ v →
        energyBilinear μ u v + a * (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) =
          ∫ θ, f θ * v θ ∂(μ : Measure Configuration)

/-- The analytic identification is a variational identity. Proper association also
requires quasi-continuous transition versions. The path conditions are capacity-q.e. -/
structure ProperlyAssociatedDiffusion (μ : Law) where
  laws : PathKernel
  markov : ProbabilityTheory.IsMarkovKernel laws
  starts : QuasiEverywhere μ (StartsAt laws)
  strongMarkov : QuasiEverywhere μ (StrongMarkovAt laws)
  symmetric : IsSymmetricLawFamily μ laws
  realizesForm : RealizesForm μ laws
  proper : ∀ (t : Time), 0 < t → ∀ f : Configuration → ℝ,
    Measurable f → MemLp f 2 (μ : Measure Configuration) →
    QuasiContinuous μ (transition laws t f)

/-- First hitting time, with time zero included and the empty infimum equal to infinity. -/
def hittingTime (A : Set Configuration) (ω : Path) : WithTop Time :=
  ⨅ (t : Time) (_ : ω.val t ∈ Sum.inl '' A), (t : WithTop Time)

def hits (A : Set Configuration) : Set Path :=
  {ω | hittingTime A ω < ⊤}

theorem mem_hits_iff (A : Set Configuration) (ω : Path) :
    ω ∈ hits A ↔ ∃ (t : Time) (θ : Configuration), θ ∈ A ∧ ω.val t = Sum.inl θ := by
  simp only [hits, mem_ofPred_eq, hittingTime, iInf_lt_top, WithTop.coe_lt_top, exists_prop, and_true,
    mem_image]
  constructor
  · rintro ⟨t, θ, hθ, h⟩
    exact ⟨t, θ, hθ, h.symm⟩
  · rintro ⟨t, θ, hθ, h⟩
    exact ⟨t, θ, hθ, h.symm⟩

def hitProbability {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) (γ : Configuration) : ℝ≥0∞ :=
  X.laws γ (hits A)

def mixedHitProbability {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (A : Set Configuration) : ℝ≥0∞ :=
  ((μ : Measure Configuration).bind X.laws) (hits A)

end

end CollisionNoncollision

end
