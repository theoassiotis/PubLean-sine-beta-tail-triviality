module

public import CollisionNoncollision.Configuration
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The form and its 1-capacity, arXiv:2607.22333v1, §1.1. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The representative in (1.2) with fixed exterior. -/
def sectorRep (r : ℝ) (η : Configuration) (f : Configuration → ℝ)
    {n : ℕ} (x : Tuple n) : ℝ :=
  f ((exterior r η).add (SineBetaDLR.Configuration.ofTuple x))

def IsLocal (f : Configuration → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    @Measurable Configuration ℝ (MeasurableSpace.comap (interior r) inferInstance)
      inferInstance f

/-- Smoothness is required in every window and with every exterior frozen. -/
def IsLocalSmooth (f : Configuration → ℝ) : Prop :=
  IsLocal f ∧ (∃ M : ℝ, ∀ θ, |f θ| ≤ M) ∧
    ∀ r : ℝ, 0 < r → ∀ (η : Configuration) (n : ℕ),
      ContDiffOn ℝ ∞ (sectorRep r η f (n := n)) (windowTuples r n)

theorem exists_windowCoordinates (r : ℝ) (θ : Configuration) :
    ∃ x : Tuple (θ.count (window r)), SineBetaDLR.Configuration.ofTuple x = interior r θ ∧
      x ∈ windowTuples r (θ.count (window r)) := by
  have hf := θ.restrict_fibre (measurableSet_window r) (Metric.isBounded_Ioo (-r) r)
  obtain ⟨x, hx⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre
    (measurableSet_window r) hf
  exact ⟨fun i => (x i : ℝ), hx, fun i _ => (x i).property⟩

def windowCoordinates (r : ℝ) (θ : Configuration) : Tuple (θ.count (window r)) :=
  Classical.choose (exists_windowCoordinates r θ)

/-- Finite-window square field (including the factor 1/2). -/
def windowSquare (r : ℝ) (f : Configuration → ℝ) (θ : Configuration) : ℝ≥0∞ :=
  let x := windowCoordinates r θ
  ENNReal.ofReal (1 / 2 * ∑ i, (fderiv ℝ (sectorRep r θ f) x (Pi.single i 1)) ^ 2)

/-- On the local smooth core the square fields agree beyond any locality window, by (1.3).
The supremum over increasing positive integer windows gives that common value. -/
def squareField (f : Configuration → ℝ) (θ : Configuration) : ℝ≥0∞ :=
  ⨆ m : ℕ, windowSquare ((m : ℝ) + 1) f θ

def preEnergy (μ : Law) (f : Configuration → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, squareField f θ ∂(μ : Measure Configuration)

def l2DistanceSq (μ : Law) (f g : Configuration → ℝ) : ℝ≥0∞ :=
  (eLpNorm (fun θ => f θ - g θ) 2 (μ : Measure Configuration)) ^ 2

def IsCore (μ : Law) (f : Configuration → ℝ) : Prop :=
  IsLocalSmooth f ∧ MemLp f 2 (μ : Measure Configuration) ∧ preEnergy μ f < ⊤

abbrev Core (μ : Law) := {f : Configuration → ℝ // IsCore μ f}

def EnergyCauchy (μ : Law) (u : ℕ → Core μ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    preEnergy μ (fun θ => (u m).val θ - (u n).val θ) < ε

def ApproximatesL2 (μ : Law) (u : ℕ → Core μ) (f : Configuration → ℝ) : Prop :=
  Tendsto (fun n => l2DistanceSq μ (u n).val f) atTop (𝓝 0)

/-- The sequential closability criterion in L². -/
def Closable (μ : Law) : Prop :=
  ∀ u : ℕ → Core μ, ApproximatesL2 μ u 0 → EnergyCauchy μ u →
    Tendsto (fun n => preEnergy μ (u n).val) atTop (𝓝 0)

def HasClosedEnergy (μ : Law) (f : Configuration → ℝ) (e : ℝ≥0∞) : Prop :=
  MemLp f 2 (μ : Measure Configuration) ∧ e < ⊤ ∧
    ∃ u : ℕ → Core μ, ApproximatesL2 μ u f ∧ EnergyCauchy μ u ∧
      Tendsto (fun n => preEnergy μ (u n).val) atTop (𝓝 e)

def ClosedDomain (μ : Law) (f : Configuration → ℝ) : Prop :=
  ∃ e, HasClosedEnergy μ f e

/-- For a closable form the limit is unique on the closed domain. -/
def closedEnergy (μ : Law) (f : Configuration → ℝ) : ℝ≥0∞ :=
  ⨅ e : {e : ℝ≥0∞ // HasClosedEnergy μ f e}, e.val

def formNormSq (μ : Law) (f : Configuration → ℝ) : ℝ≥0∞ :=
  closedEnergy μ f + l2DistanceSq μ f 0

def energyBilinear (μ : Law) (f g : Configuration → ℝ) : ℝ :=
  ((closedEnergy μ (f + g)).toReal - (closedEnergy μ (f - g)).toReal) / 4

def openCapacity (μ : Law) (O : Set Configuration) : ℝ≥0∞ :=
  ⨅ (u : Configuration → ℝ)
      (_ : ClosedDomain μ u ∧ ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ u θ),
    formNormSq μ u

def capacity (μ : Law) (A : Set Configuration) : ℝ≥0∞ :=
  ⨅ (O : Set Configuration) (_ : IsOpen O ∧ A ⊆ O), openCapacity μ O

/-- Capacity-zero exceptional initial configurations, as in §1.1. -/
def QuasiEverywhere (μ : Law) (p : Configuration → Prop) : Prop :=
  capacity μ {θ | ¬ p θ} = 0

def Irreducible (μ : Law) : Prop :=
  ∀ f, ClosedDomain μ f → closedEnergy μ f = 0 →
    ∃ c : ℝ, ∀ᵐ θ ∂(μ : Measure Configuration), f θ = c

def FormDense (μ : Law) (S : Set (Configuration → ℝ)) : Prop :=
  ∀ f, ClosedDomain μ f → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ g ∈ S, ClosedDomain μ g ∧ formNormSq μ (f - g) < ε

def IsNest (μ : Law) (F : ℕ → Set Configuration) : Prop :=
  Monotone F ∧ (∀ n, IsClosed (F n)) ∧
    FormDense μ {f | ∃ n, ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ F n → f θ = 0}

def FormExceptional (μ : Law) (A : Set Configuration) : Prop :=
  ∃ F, IsNest μ F ∧ A ⊆ (⋃ n, F n)ᶜ

def QuasiContinuous (μ : Law) (f : Configuration → ℝ) : Prop :=
  ∃ F, IsNest μ F ∧ ∀ n, ContinuousOn f (F n)

def HasQuasiContinuousVersion (μ : Law) (f : Configuration → ℝ) : Prop :=
  ∃ g, f =ᵐ[(μ : Measure Configuration)] g ∧ QuasiContinuous μ g

/-- The three quasi-regularity conditions in Chen–Fukushima, Definition 1.3.8. -/
def QuasiRegular (μ : Law) : Prop :=
  (∃ F, IsNest μ F ∧ ∀ n, IsCompact (F n)) ∧
    FormDense μ {f | HasQuasiContinuousVersion μ f} ∧
    ∃ (f : ℕ → Configuration → ℝ) (N : Set Configuration),
      (∀ n, ClosedDomain μ (f n) ∧ QuasiContinuous μ (f n)) ∧ FormExceptional μ N ∧
        ∀ x ∉ N, ∀ y ∉ N, x ≠ y → ∃ n, f n x ≠ f n y

end

end CollisionNoncollision

end
