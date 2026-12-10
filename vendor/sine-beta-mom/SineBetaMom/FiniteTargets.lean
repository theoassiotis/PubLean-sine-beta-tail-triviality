module

public import SineBetaMom.Ensembles
public import SineBetaMom.Constants

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

noncomputable def onePointMoment (β r : ℝ) (N : ℕ) : ℝ :=
  ∫ θ, ‖characteristic θ 1‖ ^ (2 * r) ∂circularLaw β N

noncomputable def jacobiPartition {N : ℕ} (s : ℝ) (θ : Angles N) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t, ‖q θ (unitPoint t)‖ ^ (2 * s) ∂angleVolume

/-- Proposition 2.3. Rotation and the tilt suffice for this finite identity. -/
def proposition2_3 : Prop :=
  ∀ (β k s : ℝ) (N : ℕ), 0 < β → 0 < k → 0 < s →
    moment β k s N =
      onePointMoment β (k * s) N *
        (∫ θ, jacobiPartition s θ ^ (k - 1) ∂jacobiLaw β (k * s) N)

/-- Lemma 2.6 in its real nonnegative-moment form. -/
def lemma2_6 : Prop :=
  ∀ (β r : ℝ), 0 < β → 0 ≤ r →
    Tendsto (fun N : ℕ => onePointMoment β r N / (N : ℝ) ^ (2 * r ^ (2 : ℕ) / β))
      atTop (𝓝 (onePointConstant β r))

noncomputable def correlationCombinatorialFactor (N m : ℕ) : ℝ :=
  (N.factorial : ℝ) / ((N - m).factorial : ℝ)

/-- A periodic extension of the ordered factorial correlation density. The
rank of `Fin.addCases` is m + (N - m) = N in the intended domain. -/
noncomputable def finiteCorrelationPeriodic (β : ℝ) (N m : ℕ) (x : Angles m) : ℝ :=
  correlationCombinatorialFactor N m / circularZ β N *
    (∫ θ : Angles (N - m),
      circularWeight β (Fin.addCases x θ : Angles (m + (N - m))) ∂anglesVolume (N - m))

noncomputable def finiteScaledCorrelation (β : ℝ) (N m : ℕ) (x : Angles m) : ℝ :=
  (Set.pi Set.univ (fun _ : Fin m => spatialInterval N)).indicator
    (fun y : Angles m => (N : ℝ) ^ (-(m : ℝ)) *
      finiteCorrelationPeriodic β N m (fun j => y j / (N : ℝ))) x

/-- Proposition 2.5, in radians and with the anchor indexed by zero. -/
def proposition2_5 : Prop :=
  ∀ (β : ℝ) (N m : ℕ) (hm : 0 < m), 0 < β → m < N → ∀ x : Angles m,
    finiteCorrelationPeriodic β N m x =
      correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
        circularWeight β x * onePointMoment β ((m : ℝ) * β / 2) (N - m) *
        (∫ θ, (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          ‖q θ (unitPoint (x j - x ⟨0, hm⟩))‖ ^ β) ∂jacobiLaw β ((m : ℝ) * β / 2) (N - m))

/-- Equation (21), with the zero extension of the rescaled density. -/
def finiteScaledCorrelationUniform : Prop :=
  ∀ (β : ℝ) (m : ℕ), 0 < β → 0 < m →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), m < N → ∀ x : Angles m,
      finiteScaledCorrelation β N m x ≤ C

end SineBetaMom

end
