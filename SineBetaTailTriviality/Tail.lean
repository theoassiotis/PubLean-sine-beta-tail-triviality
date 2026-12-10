module

public import SineBetaDLR.CanonicalDLR

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The count sigma-field of a Borel region, v1 p. 2. -/
@[instance_reducible]
def regionSigma (D : Set ℝ) : MeasurableSpace Configuration :=
  exteriorSigma Dᶜ

/-- The raw exterior tail on the full configuration space, v1 p. 2. -/
@[instance_reducible]
def tailSigma : MeasurableSpace Configuration :=
  ⨅ r : {r : ℝ // 0 < r}, exteriorSigma (Icc (-r.val) r.val)

/-- The conclusion in v1 Theorem 1.1. -/
def TailTrivial (P : PointProcess) : Prop :=
  ∀ A : Set Configuration, @MeasurableSet Configuration tailSigma A →
    (P : Measure Configuration) A = 0 ∨ (P : Measure Configuration) A = 1

/-- The sign convention of v1 (2). -/
noncomputable def translate (a : ℝ) : Configuration → Configuration :=
  Configuration.translate (-a)

/-- v1 Proposition 3.2. The exceptional set can depend on the fixed shift. -/
def TailTranslationInvariant (P : PointProcess) : Prop :=
  ∀ A : Set Configuration, @MeasurableSet Configuration tailSigma A →
    ∀ a : ℝ, (translate a ⁻¹' A) =ᵐ[(P : Measure Configuration)] A

end SineBetaTailTriviality

end
