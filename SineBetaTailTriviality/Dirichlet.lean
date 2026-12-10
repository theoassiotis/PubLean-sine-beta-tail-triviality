module

public import SineBetaTailTriviality.Tail
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Remove one copy of an occupied site. The empty-site branch is outside the particle sum. -/
noncomputable def removeParticle (γ : Configuration) (x : ℝ) : Configuration :=
  if hx : 1 ≤ γ.measure {x} then
    have hle : Measure.dirac x ≤ γ.measure := by
      apply Measure.le_iff.mpr
      intro s _
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply_of_mem hxs]
        exact hx.trans (measure_mono (singleton_subset_iff.mpr hxs))
      · simp [Measure.dirac_apply, hxs]
    ⟨γ.measure - Measure.dirac x, by
      intro s hs hb
      obtain ⟨n, hn⟩ := γ.naturalMass s hs hb
      rw [Measure.sub_apply hs hle, hn]
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply_of_mem hxs]
        exact ⟨n - 1, by simp⟩
      · exact ⟨n, by simp [Measure.dirac_apply, hxs]⟩⟩
  else γ

noncomputable def particleGradient (F : Configuration → ℝ) (γ : Configuration)
    (x : ℝ) : ℝ :=
  deriv (fun y => (F ((removeParticle γ x).add (Configuration.ofTuple (fun _ : Fin 1 => y))))) x

/-- Bounded local observables smooth in every sector and at every fixed exterior. -/
def SmoothLocal (F : Configuration → ℝ) : Prop :=
  Bornology.IsBounded (range F) ∧
  (∃ r : ℝ, 0 < r ∧ @Measurable Configuration ℝ (regionSigma (Ioo (-r) r)) _ F) ∧
  ∀ (s : ℝ), 0 < s → ∀ η : Configuration, η ∈ Configuration.Inside (Ioo (-s) s)ᶜ →
    ∀ n : ℕ, ContDiffOn ℝ ∞ (fun x : Fin n → ℝ => F (η.add (Configuration.ofTuple x)))
      {x | ∀ i, x i ∈ Ioo (-s) s}

/-- The pre-energy in v1 p. 4. Integration in `x` counts multiplicities. -/
noncomputable def preEnergy (P : PointProcess) (F : Configuration → ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ γ, (∫⁻ x, ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure)
    ∂(P : Measure Configuration)

abbrev L2 (P : PointProcess) := Lp ℝ 2 (P : Measure Configuration)

structure CoreFunction (P : PointProcess) where
  toFun : Configuration → ℝ
  smoothLocal : SmoothLocal toFun
  memL2 : MemLp toFun 2 (P : Measure Configuration)
  finiteEnergy : preEnergy P toFun < ⊤

/-- Diagonal of the form closure, using convergence in the energy norm. -/
def ClosedEnergyGraph (P : PointProcess) (f : L2 P) (e : ℝ) : Prop :=
  ∃ F : ℕ → CoreFunction P,
    Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
      preEnergy P ((F m).toFun - (F n).toFun) < ε) ∧
    Tendsto (fun n => (preEnergy P (F n).toFun).toReal) atTop (𝓝 e)

/-- v1 p. 5. The zero-energy elements of the closed form are constants in L². -/
def FormIrreducible (P : PointProcess) : Prop :=
  ∀ f : L2 P, ClosedEnergyGraph P f 0 →
    ∃ c : ℝ, f = Lp.const 2 (P : Measure Configuration) c

/-- The form and semigroup relation is the diagonal quadratic-form limit at zero. -/
structure PaperSemigroup (P : PointProcess) where
  apply : ℝ≥0 → L2 P →L[ℝ] L2 P
  atZero : ∀ f, apply 0 f = f
  add : ∀ s t f, apply (s + t) f = apply s (apply t f)
  stronglyContinuous : ∀ f, Continuous (fun t => apply t f)
  contraction : ∀ t f, ‖apply t f‖ ≤ ‖f‖
  symmetric : ∀ t f g, inner ℝ (apply t f) g = inner ℝ f (apply t g)
  realizesForm : ∀ f e, ClosedEnergyGraph P f e ↔
    Tendsto (fun t : ℝ≥0 => inner ℝ (f - apply t f) f / (t : ℝ)) (𝓝[>] 0) (𝓝 e)

def L2Ergodic {P : PointProcess} (T : PaperSemigroup P) : Prop :=
  ∀ f : L2 P, Tendsto (fun t => T.apply t f) atTop
    (𝓝 (Lp.const 2 (P : Measure Configuration) (∫ γ, f γ ∂(P : Measure Configuration))))

noncomputable local instance : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Open-set 1-capacity, then its outer extension. See arXiv:2607.22333v1, §1.1. -/
noncomputable def openCapacity (P : PointProcess) (O : Set Configuration) : ℝ≥0∞ :=
  ⨅ (f : L2 P) (e : ℝ) (_ : ClosedEnergyGraph P f e)
    (_ : ∀ᵐ γ ∂((P : Measure Configuration).restrict O), 1 ≤ f γ),
    ENNReal.ofReal (e + ‖f‖ ^ 2)

noncomputable def capacity (P : PointProcess) (A : Set Configuration) : ℝ≥0∞ :=
  ⨅ (O : Set Configuration) (_ : IsOpen O) (_ : A ⊆ O), openCapacity P O

def QuasiEverywhere (P : PointProcess) (p : Configuration → Prop) : Prop :=
  capacity P {γ | ¬ p γ} = 0

def QuasiContinuous (P : PointProcess) (f : Configuration → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ O : Set Configuration, IsOpen O ∧ capacity P O < ε ∧
    ContinuousOn f Oᶜ

end SineBetaTailTriviality

end
