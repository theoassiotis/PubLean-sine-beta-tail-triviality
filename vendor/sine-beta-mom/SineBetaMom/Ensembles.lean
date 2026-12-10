module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

abbrev Angles (N : ℕ) := Fin N → ℝ

noncomputable def angleInterval : Set ℝ := Ico (-Real.pi) Real.pi

noncomputable def angleVolume : Measure ℝ :=
  volume.restrict angleInterval

noncomputable def anglesVolume (N : ℕ) : Measure (Angles N) :=
  Measure.pi fun _ : Fin N => angleVolume

noncomputable def unitPoint (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

noncomputable def characteristic {N : ℕ} (θ : Angles N) (z : ℂ) : ℂ :=
  ∏ j, (1 - z * unitPoint (-θ j))

noncomputable def pairProduct {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then f i j else 1

noncomputable def circularWeight {N : ℕ} (β : ℝ) (θ : Angles N) : ℝ :=
  pairProduct fun i j => ‖unitPoint (θ i) - unitPoint (θ j)‖ ^ β

noncomputable def jacobiWeight {N : ℕ} (β δ : ℝ) (θ : Angles N) : ℝ :=
  circularWeight β θ * ‖characteristic θ 1‖ ^ (2 * δ)

noncomputable def circularZ (β : ℝ) (N : ℕ) : ℝ :=
  ∫ θ, circularWeight β θ ∂anglesVolume N

noncomputable def jacobiZ (β δ : ℝ) (N : ℕ) : ℝ :=
  ∫ θ, jacobiWeight β δ θ ∂anglesVolume N

/-- Defined by total mass. The explicit evaluation of circularZ is a separate obligation. -/
noncomputable def circularLaw (β : ℝ) (N : ℕ) : Measure (Angles N) :=
  (anglesVolume N).withDensity fun θ => ENNReal.ofReal (circularWeight β θ / circularZ β N)

noncomputable def jacobiLaw (β δ : ℝ) (N : ℕ) : Measure (Angles N) :=
  (anglesVolume N).withDensity fun θ => ENNReal.ofReal (jacobiWeight β δ θ / jacobiZ β δ N)

/-- The formula printed in §1.1 of arXiv:2602.08739v1. -/
noncomputable def printedCircularZ (β : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ N * Real.Gamma (1 + β * (N : ℝ) / 2) / Real.Gamma (1 + β / 2)

                                                                                        
noncomputable def dysonCircularZ (β : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ N * Real.Gamma (1 + β * (N : ℝ) / 2) / Real.Gamma (1 + β / 2) ^ N

/-- Definition 1.1. The norm formula supplies the value at polynomial zeros. -/
noncomputable def partition {N : ℕ} (s : ℝ) (θ : Angles N) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t, ‖characteristic θ (unitPoint t)‖ ^ (2 * s) ∂angleVolume

noncomputable def moment (β k s : ℝ) (N : ℕ) : ℝ :=
  ∫ θ, partition s θ ^ k ∂circularLaw β N

/-- Definition 2.2. The denominator is nonzero almost surely under the Jacobi law. -/
noncomputable def q {N : ℕ} (θ : Angles N) (z : ℂ) : ℂ :=
  ∏ j, (z - unitPoint (θ j)) / (1 - unitPoint (θ j))

noncomputable def scaledQ {N : ℕ} (θ : Angles N) (z : ℂ) : ℂ :=
  q θ (Complex.exp (Complex.I * z / (N : ℂ)))

noncomputable def centredQ {N : ℕ} (θ : Angles N) (z : ℂ) : ℂ :=
  scaledQ θ z * Complex.exp (-Complex.I * z / 2)

noncomputable def spatialInterval (N : ℕ) : Set ℝ :=
  Ico (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ))

noncomputable def jacobiSpatialMass {N : ℕ} (s : ℝ) (θ : Angles N) : ℝ :=
  ∫ x in spatialInterval N, ‖scaledQ θ (x : ℂ)‖ ^ (2 * s)

noncomputable def multipointMoment {ℓ : ℕ} (β δ : ℝ) (N : ℕ)
    (r x : Fin ℓ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (∏ j, ‖scaledQ θ (x j : ℂ)‖ ^ (r j)) ∂jacobiLaw β δ N

/-- Section 3 uses the scaled chord. It is comparable to geodesic distance on
the circle of circumference 2πN by absolute constants. -/
noncomputable def scaledChord (N : ℕ) (x y : ℝ) : ℝ :=
  (N : ℝ) * ‖unitPoint (x / (N : ℝ)) - unitPoint (y / (N : ℝ))‖

noncomputable def multipointBound {ℓ : ℕ} (d : ℝ → ℝ → ℝ) (β δ : ℝ)
    (r x : Fin ℓ → ℝ) : ℝ :=
  (∏ j, (1 + (d (x j) 0) ^ ((2 * δ - ∑ i, r i) * r j / β))⁻¹) *
    pairProduct fun i j => (1 + (d (x i) (x j)) ^ (r i * r j / β))⁻¹

/-- The literal statement of (18), with the necessary index domain N ≥ 1.
This proposition is false by periodicity. It is kept for source comparison. -/
def theorem2_11_printed : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 < δ → ∀ (ℓ : ℕ) (r : Fin ℓ → ℝ),
    (∀ j, 0 ≤ r j) → (∑ j, r j) ≤ 2 * δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin ℓ → ℝ,
      multipointMoment β δ N r x ≤
        ENNReal.ofReal (C * multipointBound (fun u v => |u - v|) β δ r x)

                                                                                          
def theorem2_11_chordProposal : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 < δ → ∀ (ℓ : ℕ) (r : Fin ℓ → ℝ),
    (∀ j, 0 ≤ r j) → (∑ j, r j) ≤ 2 * δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin ℓ → ℝ,
      multipointMoment β δ N r x ≤
        ENNReal.ofReal (C * multipointBound (scaledChord N) β δ r x)

                                                               
abbrev theorem2_11 : Prop := theorem2_11_chordProposal

end SineBetaMom

end
