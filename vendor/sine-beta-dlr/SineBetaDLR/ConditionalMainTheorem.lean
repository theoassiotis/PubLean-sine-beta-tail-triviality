module

public import SineBetaDLR.CyclicRootTransportLimit
public import SineBetaDLR.CyclicGapSeam
public import SineBetaDLR.OrdinaryRootedPalmLimit
public import SineBetaDLR.PalmInversion

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

local instance instVagueTopologyConditionalMain : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The identification (98) using the actual two weak limits of a common
ordinary rooted law, given the checked transport family. -/
theorem IsSolution.reducedPalmMeasure_eq_sineBeta_of_transportFamily
    {q β : ℝ} {P S : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (T : CyclicGapTransportFamily P β)
    (hS : IsSineBeta β S) :
    reducedPalmMeasure P = reducedPalmMeasure S := by
  have hβ := hP.2.2.1
  have hArc := hV.linearCircularArcCountBound hβ
  obtain ⟨hI,hLinear,_⟩ := hP.countDiscrepancies hq hq₂
  let L := fun t : ℝ => max 1 t
  have hL (t : ℝ) : 0 < L t := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hLength : Tendsto L atTop atTop := tendsto_atTop_mono (fun t => le_max_right 1 t) tendsto_id
  let Q := reducedPalm S (hS.unitIntensity_of_linearCircularArcCountBound hβ hArc)
  have hRef : Tendsto (circularRootedReferenceSector hβ) atTop (𝓝 Q) :=
    circularRootedReferenceSector_tendsto hβ hS hArc
  have hCy : Tendsto (β := PointProcess) (fun t : ℝ => cyclicRootedCandidateProcess P hβ (hL t))
      atTop (𝓝 Q) := T.tendsto_cyclicRootedCandidateLaw hβ hLinear hRef hL hLength
  have hOrd := ordinaryRootedProcess_tendsto_of_cyclic hI hP.2.2.ae_simple hLinear hβ hL hLength Q hCy
  have hPalm := tendsto_ordinaryRootedLaw_of_length_tendsto hP.1 hI hLinear L hL hLength
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hPalm hOrd)

/-- The identification (98) using the actual two weak limits of a common
ordinary rooted law, conditional on the listed rigidity and circular inputs. -/
theorem IsSolution.reducedPalmMeasure_eq_sineBeta
    {q β : ℝ} {P S : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hRigid : NumberRigid P) (hV : LogarithmicCircularCumulativeBound β)
    (hTransport : CircularGapBregmanTransport β) (hS : IsSineBeta β S) :
    reducedPalmMeasure P = reducedPalmMeasure S := by
  obtain ⟨T⟩ := hP.exists_cyclicGapTransportFamily hq hq₂ hRigid hV hTransport
  exact hP.reducedPalmMeasure_eq_sineBeta_of_transportFamily hq hq₂ hV T hS

/-- Palm inversion of the common reduced Palm law. The circular DLR input supplies simplicity for Palm inversion. -/
theorem IsSolution.eq_sineBeta_of_transportFamily
    {q β : ℝ} {P S : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (T : CyclicGapTransportFamily P β)
    (hS : IsSineBeta β S)
    (hSDLR : CanonicalDLR β S) : P = S := by
  have hβ := hP.2.2.1
  obtain ⟨hI,_,_⟩ := hP.countDiscrepancies hq hq₂
  have hSI := hS.unitIntensity_of_linearCircularArcCountBound hβ (hV.linearCircularArcCountBound hβ)
  exact pointProcess_eq_of_reducedPalmMeasure_eq hP.1 (hS.isStationary hβ) hI hSI
    hP.2.2.ae_simple hSDLR.ae_simple (hP.reducedPalmMeasure_eq_sineBeta_of_transportFamily hq hq₂ hV T hS)

/-- The uniqueness direction as soon as the requisite source inputs are
supplied. The circular DLR input supplies simplicity for Palm inversion. -/
theorem IsSolution.eq_sineBeta_of_inputs
    {q β : ℝ} {P S : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hRigid : NumberRigid P) (hV : LogarithmicCircularCumulativeBound β)
    (hTransport : CircularGapBregmanTransport β) (hS : IsSineBeta β S)
    (hSDLR : CanonicalDLR β S) : P = S := by
  obtain ⟨T⟩ := hP.exists_cyclicGapTransportFamily hq hq₂ hRigid hV hTransport
  exact hP.eq_sineBeta_of_transportFamily hq hq₂ hV T hS hSDLR

                                                                           
                                                 
theorem theorem_1_1_of_explicit_inputs
    (hCircular : ∀ β : ℝ, 0 < β → LogarithmicCircularCumulativeBound β)
    (hTransport : ∀ β : ℝ, 0 < β → CircularGapBregmanTransport β)
    (hRigid : ∀ (q β : ℝ) (P : PointProcess), 1 < q → q < 2 → IsSolution q β P → NumberRigid P)
    (hExist : ∀ (q β : ℝ), 1 < q → q < 2 → 0 < β →
      ∃ S : PointProcess, IsSineBeta β S ∧ processEnergy q S < ⊤ ∧ CanonicalDLR β S) :
    theorem_1_1 := by
  intro q β hq hq₂ hβ
  obtain ⟨S,hS,hE,hDLR⟩ := hExist q β hq hq₂ hβ
  refine ⟨S,hS, fun P => ⟨?_,?_⟩⟩
  · intro hP
    exact hP.eq_sineBeta_of_inputs hq.le hq₂ (hRigid q β P hq hq₂ hP)
      (hCircular β hβ) (hTransport β hβ) hS hDLR
  · rintro rfl
    exact hS.isSolution_of_finiteEnergy_canonicalDLR hβ hE hDLR

end
end SineBetaDLR
end
