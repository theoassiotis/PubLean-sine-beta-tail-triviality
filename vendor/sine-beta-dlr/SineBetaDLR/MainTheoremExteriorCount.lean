module

public import SineBetaDLR.ExteriorCountEntropyLimit
public import SineBetaDLR.MainTheoremLiteratureInputs

@[expose] public section

namespace SineBetaDLR

/-- Uniqueness through the exterior-and-count entropy comparison and Palm inversion. -/
theorem IsSolution.eq_sineBeta_of_exteriorCountInputs
    {q β : ℝ} {P S : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hTransport : CircularGapBregmanTransport β)
    (hS : IsSineBeta β S) (hSDLR : CanonicalDLR β S) : P = S := by
  obtain ⟨T⟩ := hP.exists_cyclicGapTransportFamily_of_exteriorCount hq hq₂ hV hTransport
  exact hP.eq_sineBeta_of_transportFamily hq hq₂ hV T hS hSDLR

/-- The exact Theorem 1.1 from five inputs. Canonical DLR fixes the count on
every resampling fibre, which suffices for the common-base entropy comparison. -/
theorem theorem_1_1_of_five_literature_inputs
    (hCircular : ∀ β : ℝ, 0 < β → AngularCircularVarianceBound β)
    (hTransport : ∀ n : ℕ, 3 ≤ n → FinitePotentialAboveTangent (gapTangentSpace n))
    (hLimit : ∀ β : ℝ, 0 < β → ∃ S : PointProcess, IsSineBeta β S)
    (hEnergy : ∀ (β : ℝ) (S : PointProcess), 0 < β →
      IsSineBeta β S → processEnergy (3 / 2) S < ⊤)
    (hDLR : ∀ (β : ℝ) (S : PointProcess), 0 < β → IsSineBeta β S → CanonicalDLR β S) :
    theorem_1_1 := by
  intro q β hq hq₂ hβ
  obtain ⟨S, hS⟩ := hLimit β hβ
  have hSDLR := hDLR β S hβ hS
  refine ⟨S, hS, fun P => ⟨?_, ?_⟩⟩
  · intro hP
    exact hP.eq_sineBeta_of_exteriorCountInputs hq.le hq₂
      ((hCircular β hβ).logarithmicCircularCumulativeBound hβ)
      (circularGapBregmanTransport_of_finitePotentialAboveTangent hβ hTransport) hS hSDLR
  · intro hEq
    subst P
    apply hS.isSolution_of_finiteEnergy_canonicalDLR hβ _ hSDLR
    rw [processEnergy_eq_of_exponents (q := 3 / 2) hq.le hq₂ (by norm_num) (by norm_num)]
    exact hEnergy β S hβ hS

end SineBetaDLR

end
