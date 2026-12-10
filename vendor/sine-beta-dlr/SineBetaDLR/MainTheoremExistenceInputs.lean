module

public import SineBetaDLR.MainTheoremTriangular
public import SineBetaDLR.CircularArcFourierVariance

@[expose] public section

namespace SineBetaDLR

/-- The exact Theorem 1.1 from finite energy and canonical DLR for the
constructed circular weak-limit witness. -/
theorem theorem_1_1_of_existence_inputs
    (hEnergy : ∀ (β : ℝ) (hβ : 0 < β),
      processEnergy (3 / 2) (nativeHuaPickrellSineBeta β hβ) < ⊤)
    (hDLR : ∀ (β : ℝ) (hβ : 0 < β), CanonicalDLR β (nativeHuaPickrellSineBeta β hβ)) :
    theorem_1_1 := by
  apply theorem_1_1_of_three_literature_inputs
  · exact fun _ hβ => angularCircularVarianceBound_cbeta hβ
  · intro β S hβ hS
    rw [hS.unique (isSineBeta_nativeHuaPickrell β hβ)]
    exact hEnergy β hβ
  · intro β S hβ hS
    rw [hS.unique (isSineBeta_nativeHuaPickrell β hβ)]
    exact hDLR β hβ

/-- Any two solutions at the same β agree, regardless of whether existence has
yet been established. Their reduced Palm laws have the same circular limit. -/
theorem IsSolution.eq_of_same_beta {q₁ q₂ β : ℝ} {P Q : PointProcess}
    (hP : IsSolution q₁ β P) (hQ : IsSolution q₂ β Q)
    (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < 2) (hq₂ : 1 ≤ q₂) (hq₂₂ : q₂ < 2) :
    P = Q := by
  have hβ := hP.2.2.1
  let S := nativeHuaPickrellSineBeta β hβ
  have hS : IsSineBeta β S := isSineBeta_nativeHuaPickrell β hβ
  have hV := (angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ
  have hB := circularGapBregmanTransport_of_finitePotentialAboveTangent hβ
    (fun n _ => finitePotentialAboveTangent_of_triangular (gapTangentSpace n))
  obtain ⟨TP⟩ := hP.exists_cyclicGapTransportFamily_of_exteriorCount hq₁ hq₁₂ hV hB
  obtain ⟨TQ⟩ := hQ.exists_cyclicGapTransportFamily_of_exteriorCount hq₂ hq₂₂ hV hB
  have hPalmP := hP.reducedPalmMeasure_eq_sineBeta_of_transportFamily hq₁ hq₁₂ hV TP hS
  have hPalmQ := hQ.reducedPalmMeasure_eq_sineBeta_of_transportFamily hq₂ hq₂₂ hV TQ hS
  obtain ⟨hPI, _, _⟩ := hP.countDiscrepancies hq₁ hq₁₂
  obtain ⟨hQI, _, _⟩ := hQ.countDiscrepancies hq₂ hq₂₂
  exact pointProcess_eq_of_reducedPalmMeasure_eq hP.1 hQ.1 hPI hQI hP.2.2.ae_simple hQ.2.2.ae_simple
    (hPalmP.trans hPalmQ.symm)

end SineBetaDLR

end
