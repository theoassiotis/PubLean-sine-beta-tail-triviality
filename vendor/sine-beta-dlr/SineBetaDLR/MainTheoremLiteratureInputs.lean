module

public import SineBetaDLR.ConditionalMainTheorem
public import SineBetaDLR.RigidityInterface
public import SineBetaDLR.EnergyStrip
public import SineBetaDLR.CircularVarianceInterface
public import SineBetaDLR.CyclicGapTransportReduction

@[expose] public section

open MeasureTheory

namespace SineBetaDLR

/-- Theorem 1.1 from the six remaining literature inputs. The reduction
uses the actual affine circular gap law and constructs the above-tangent
coupling on that domain by Moreau approximation. The angular variance
estimate gives the full finite-cell profile, and rigidity is only needed
on positive-volume windows. -/
theorem theorem_1_1_of_literature_inputs
    (hCircular : ∀ β : ℝ, 0 < β → AngularCircularVarianceBound β)
    (hTransport : ∀ n : ℕ, 3 ≤ n → FinitePotentialAboveTangent (gapTangentSpace n))
    (hRigid : ∀ (q β : ℝ) (P : PointProcess), 1 < q → q < 2 → IsSolution q β P →
      ∀ Λ : Window, ∃ n : Configuration → ℕ, Measurable n ∧
        (fun γ : Configuration => γ.count Λ.carrier) =ᵐ[(P : Measure Configuration)]
          fun γ => n (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
    (hLimit : ∀ β : ℝ, 0 < β → ∃ S : PointProcess, IsSineBeta β S)
    (hEnergy : ∀ (β : ℝ) (S : PointProcess), 0 < β →
      IsSineBeta β S → processEnergy (3 / 2) S < ⊤)
    (hDLR : ∀ (β : ℝ) (S : PointProcess), 0 < β → IsSineBeta β S → CanonicalDLR β S) :
    theorem_1_1 := by
  apply theorem_1_1_of_explicit_inputs
  · exact fun β hβ => (hCircular β hβ).logarithmicCircularCumulativeBound hβ
  · exact fun _ hβ => circularGapBregmanTransport_of_finitePotentialAboveTangent hβ hTransport
  · intro q β P hq hq₂ hP
    exact numberRigid_of_positiveWindow_exterior_count
      (unitIntensity_of_stationary_processEnergy_lt_top hq.le hq₂ P hP.1 hP.2.1)
      (hRigid q β P hq hq₂ hP)
  · intro q β hq hq₂ hβ
    obtain ⟨S, hS⟩ := hLimit β hβ
    refine ⟨S, hS, ?_, hDLR β S hβ hS⟩
    rw [processEnergy_eq_of_exponents (q := 3 / 2) hq.le hq₂ (by norm_num) (by norm_num)]
    exact hEnergy β S hβ hS

end SineBetaDLR
end
