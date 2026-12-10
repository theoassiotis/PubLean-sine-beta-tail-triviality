module

public import SineBetaMom.Constants
public import SineBetaMom.Processes

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Equation (9), with finiteness made explicit before taking the real value.
At k = 1 the extended zeroth power is one, even for infinite spatial mass. -/
def SupercriticalLimit (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (β k s : ℝ) : Prop :=
  zetaSpatialMoment P k s ζ < ⊤ ∧
  Tendsto (fun N : ℕ => moment β k s N /
      (N : ℝ) ^ (2 * k ^ (2 : ℕ) * s ^ (2 : ℕ) / β - k + 1))
    atTop (𝓝 (momentConstant β k s * (zetaSpatialMoment P k s ζ).toReal))

/-- Theorem 1.7, first part. Model construction is recorded separately. -/
def theorem1_7_integer : Prop :=
  ∀ (β s : ℝ) (k : ℕ), 0 < β → 0 < s → β < 2 * (k : ℝ) * s ^ (2 : ℕ) →
    ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ),
      IsPhaseModel P β ((k : ℝ) * s) → IsZeta P ζ → SupercriticalLimit P ζ β k s

/-- Theorem 1.7, second part. The integer instances overlap the first part. -/
def theorem1_7_real : Prop :=
  ∀ (β s k : ℝ), 0 < β → 0 < s → 1 ≤ k →
    β < 2 * s ^ (2 : ℕ) * (2 * k - (⌈k⌉ : ℝ)) →
    (1 < k → β < 4 * (⌈k - 1⌉ : ℝ) * (k - (⌈k - 1⌉ : ℝ)) * s ^ (2 : ℕ)) →
    ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ),
      IsPhaseModel P β (k * s) → IsZeta P ζ → SupercriticalLimit P ζ β k s

noncomputable def anchor {m : ℕ} (hm : 0 < m) : Fin m := ⟨0, hm⟩

noncomputable def correlationWeight {m : ℕ} (hm : 0 < m)
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (β : ℝ)
    (x : Fin m → ℝ) (ω : P.Sample) : ℝ :=
  ∏ j ∈ Finset.univ.erase (anchor hm), ‖ζ ω ((x j - x (anchor hm) : ℝ) : ℂ)‖ ^ β

noncomputable def correlationFactor {m : ℕ} (hm : 0 < m)
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ ω, correlationWeight hm P ζ β x ω ∂P.law

noncomputable def correlationFormula {m : ℕ} (hm : 0 < m)
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (β C : ℝ) (x : Fin m → ℝ) : ℝ :=
  C * (pairProduct fun i j => |x i - x j| ^ β) * correlationFactor hm P ζ β x

/-- The disjoint-rectangle definition in §1.2, for ordered tuples and product
Lebesgue measure in the x = Nθ scale. Extended integrals admit unbounded sets. -/
def IsCorrelationDensity {m : ℕ} (P : PhaseModel) (ρ : (Fin m → ℝ) → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
  (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), ρ (x ∘ σ) = ρ x) ∧
  ∀ A : Fin m → Set ℝ, (∀ j, MeasurableSet (A j)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    (∫⁻ ω, ∏ j, pointCount P (A j) ω ∂P.law) =
      ∫⁻ x in Set.pi Set.univ A, ENNReal.ofReal (ρ x)

/-- The formula specifies the everywhere-defined continuous version. -/
def CorrelationTheorem (constant : ℝ → ℕ → ℝ) : Prop :=
  ∀ (β : ℝ) (m : ℕ) (hm : 0 < m), 0 < β →
    ∀ (S P : PhaseModel) (ζ : P.Sample → ℂ → ℂ),
      IsPhaseModel S β 0 → IsPhaseModel P β ((m : ℝ) * β / 2) → IsZeta P ζ →
      IsCorrelationDensity S (correlationFormula hm P ζ β (constant β m)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, correlationFormula hm P ζ β (constant β m) x ≤ C) ∧
      (∀ x, Integrable (correlationWeight hm P ζ β x) P.law) ∧
      Continuous (correlationFactor hm P ζ β) ∧
      ∀ x, 0 < correlationFactor hm P ζ β x

/-- Theorem 1.8 with the printed constant. -/
def theorem1_8_printed : Prop :=
  CorrelationTheorem correlationConstant

                                                                              
def theorem1_8 : Prop :=
  CorrelationTheorem correlationConstantDysonProposal

                                                                  
abbrev theorem1_8_dysonProposal : Prop := theorem1_8

/-- Construction obligations for these model-based target statements. -/
def phaseExistence : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 ≤ δ → ∃ P : PhaseModel, IsPhaseModel P β δ

def zetaExistence : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ →
    ∃ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ), IsPhaseModel P β δ ∧ IsZeta P ζ

/-- Uniqueness in law of the process specified by (5)–(7), tested by joint
counts. Needed to pass from a reference coupling to arbitrary realizations. -/
def phaseCountLawUnique : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 ≤ δ → ∀ (P Q : PhaseModel),
    IsPhaseModel P β δ → IsPhaseModel Q β δ →
    ∀ (m : ℕ) (A : Fin m → Set ℝ), (∀ j, MeasurableSet (A j)) →
      Measure.map (fun ω j => pointCount P (A j) ω) P.law =
        Measure.map (fun ω j => pointCount Q (A j) ω) Q.law

end SineBetaMom

end
