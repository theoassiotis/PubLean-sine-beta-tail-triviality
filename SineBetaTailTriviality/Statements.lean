module

public import SineBetaTailTriviality.Gibbs
public import SineBetaTailTriviality.Diffusion
public import SineBetaDLR.HuaPickrellNativeLimit

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Unit-intensity circular weak limit in v1 pp. 1–2. -/
noncomputable def sineBetaLaw (β : ℝ) (hβ : 0 < β) : PointProcess :=
  nativeHuaPickrellSineBeta β hβ

/-- Theorem 1.1, p. 2. -/
def theorem_1_1 : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), TailTrivial (sineBetaLaw β hβ)

/-- Corollary 1.2, p. 3. For each choice fix the same kernels throughout the Gibbs class. -/
def corollary_1_2 : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β),
    Nonempty (PaperGibbsSpecification β (sineBetaLaw β hβ)) ∧
    ∀ Γ : PaperGibbsSpecification β (sineBetaLaw β hβ),
      IsExtremeFixedKernelGibbs Γ (sineBetaLaw β hβ)

/-- Corollary 1.3, p. 5. Both equivalent formulations for the paper's closed form. -/
def corollary_1_3 : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β),
    Nonempty (PaperSemigroup (sineBetaLaw β hβ)) ∧
    FormIrreducible (sineBetaLaw β hβ) ∧
    ∀ T : PaperSemigroup (sineBetaLaw β hβ), L2Ergodic T

/-- Corollary 1.4, p. 5. The starting configuration is deterministic and quasi-everywhere. -/
def corollary_1_4 : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β),
    Nonempty (PaperDiffusion (sineBetaLaw β hβ)) ∧
    ∀ X : PaperDiffusion (sineBetaLaw β hβ),
      (β < 1 → QuasiEverywhere (sineBetaLaw β hβ)
        (fun γ => γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w < ⊤} = 1)) ∧
      (1 ≤ β → QuasiEverywhere (sineBetaLaw β hβ)
        (fun γ => γ ∉ X.exceptional ∧ X.law γ {w | collisionTime w = ⊤} = 1))

/-- Proposition 3.2, pp. 13–14, equation (21). -/
def proposition_3_2 : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), TailTranslationInvariant (sineBetaLaw β hβ)

/-- Construction and proper association obligation for the actual reversible diffusion. -/
def AssociatedDiffusionExists : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), Nonempty (PaperDiffusion (sineBetaLaw β hβ))

end SineBetaTailTriviality

end
