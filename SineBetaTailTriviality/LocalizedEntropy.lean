module

public import SineBetaTailTriviality.PairedGibbsTransport
public import SineBetaTailTriviality.SectorSymmetry
public import SineBetaTailTriviality.SymmetricKL
public import SineBetaTailTriviality.TailConditioning
public import SineBetaDLR.MainTheoremFiniteEnergy
import Mathlib.Tactic

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem ae_orderedInteriorLaw_pairCost {β R a : ℝ} (hβ : 0 < β) (ha : |a| < R)
    {η : Configuration} (hη : η ∈ Configuration.Inside (shiftWindow R).carrierᶜ)
    (hzero : η.measure {0} = 0) (n : ℕ) {ω : ℝ → ℝ}
    (hω : ∀ᵐ x ∂(volume : Measure ℝ).restrict (shiftWindow R).carrier,
      0 < ω x ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω x)))
    (hZp : 0 < gibbsPartition β (shiftWindow R) n ω)
    (hZt : gibbsPartition β (shiftWindow R) n ω < ⊤) :
    let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * (gibbsPartition β (shiftWindow R) n ω)⁻¹
    ∀ᵐ x ∂orderedInteriorLaw β (shiftWindow R) n ω,
      0 ≤ sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x ∧
      ENNReal.ofReal (sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x) =
        configurationSymmetricCost β R a (η.add (Configuration.ofTuple x)) := by
  dsimp only
  let W := shiftWindow R
  have hN : 0 < (n.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos n
  have hc := ENNReal.mul_pos hN.ne' (ENNReal.inv_ne_zero.2 hZt.ne)
  have hct := ENNReal.mul_lt_top (by simp : (n.factorial : ℝ≥0∞) < ⊤)
    (ENNReal.inv_lt_top.2 hZp)
  have h0 := ae_orderedInteriorVolume_coord W n hω
  have hPlus := (quasiMeasurePreserving_tupleTransport_shift ha n).tendsto_ae.eventually h0
  have hMinus := (quasiMeasurePreserving_tupleTransport_shift ((abs_neg a).trans_lt ha) n).tendsto_ae.eventually h0
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_orderedInteriorVolume_mem W n, h0, hPlus, hMinus] with x hx h₀ hPos hNeg
  exact sectorShiftLogRatio_add_cost hβ.le ha η hη hzero hx.1.injective hx.2
    (fun i => ⟨(h₀ i).1, (hPos i).1, (hNeg i).1⟩) (fun i => (h₀ i).2)
    (fun i => (hPos i).2) (fun i => (hNeg i).2) hc hct

/-- Equations (11)--(13), applied under the reference law by exterior disintegration. -/
theorem ae_transportedLLR_add_eq_cost {β R a : ℝ} {P : PointProcess}
    (hβ : 0 < β) (ha : |a| < R) {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) :
    let TPos := localizedShift R a ha
    let TNeg := localizedShift R (-a) ((abs_neg a).trans_lt ha)
    let μ := (P : Measure Configuration)
    let L := fun γ => llr (μ.map TPos) μ (TPos γ) + llr (μ.map TNeg) μ (TNeg γ)
    μ.map TPos ≪ μ ∧ μ.map TNeg ≪ μ ∧
      ∀ᵐ γ ∂μ, 0 ≤ L γ ∧ ENNReal.ofReal (L γ) = configurationSymmetricCost β R a γ := by
  dsimp only
  have ha' := (abs_neg a).trans_lt ha
  let W := shiftWindow R
  let e : Bool → (ℝ ≃ₜ ℝ) := fun b => if b then shiftHomeomorph R a ha else shiftHomeomorph R (-a) ha'
  let d : Bool → ℝ → ℝ := fun b => if b then shiftDerivative R a else shiftDerivative R (-a)
  have hFix (b : Bool) : EqOn (e b) id W.carrierᶜ := by
    cases b
    · exact shiftHomeomorph_eq_id_on_shiftWindow_compl ha'
    · exact shiftHomeomorph_eq_id_on_shiftWindow_compl ha
  have hd (b : Bool) : Measurable (d b) := by
    cases b
    · exact measurable_shiftDerivative R (-a)
    · exact measurable_shiftDerivative R a
  have hdp (b : Bool) (x : ℝ) : 0 < d b x := by
    cases b
    · exact shiftDerivative_pos ha' x
    · exact shiftDerivative_pos ha x
  have hJac (b : Bool) (n : ℕ) : ((orderedInteriorVolume W n).withDensity (tupleJacobian (d b))).map
      (tupleTransport (e b) n) = orderedInteriorVolume W n := by
    cases b
    · exact map_orderedInteriorVolume_withDensity_shiftJacobian ha' n
    · exact map_orderedInteriorVolume_withDensity_shiftJacobian ha n
  refine hDLR.ae_transportedLLR_add_eq_sectorCost W e d hFix hd hdp hJac
    (configurationSymmetricCost β R a) (measurable_configurationSymmetricCost β R a) ?_
  intro η hη hzero n ω hω hZp hZt
  filter_upwards [ae_orderedInteriorLaw_pairCost hβ ha hη hzero n hω hZp hZt] with x hx
  let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * (gibbsPartition β W n ω)⁻¹
  have hi : orderedGibbsLogRatio β W ω (e true) (d true) x = sectorShiftLogRatio β ω c R a x :=
    (sectorShiftLogRatio_eq_tupleTransport β ω c ha x).symm
  have hj : orderedGibbsLogRatio β W ω (e false) (d false) x = sectorShiftLogRatio β ω c R (-a) x :=
    (sectorShiftLogRatio_eq_tupleTransport β ω c ha' x).symm
  rw [hi, hj]
  exact hx

/-- Equation (5) for the cutoff family, in its exact intensity-measure form. -/
theorem localizedSymmetricEntropyIdentity_of_disintegration {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hI : UnitIntensity P) (hPair : BoundedTwoPointDensity P)
    (hDis : HasPaperDisintegration β P) : LocalizedSymmetricEntropyIdentity β P := by
  obtain ⟨Γ, hΓ⟩ := hDis
  intro R a ha
  let μ := (P : Measure Configuration)
  let TPos := localizedShift R a ha
  let TNeg := localizedShift R (-a) ((abs_neg a).trans_lt ha)
  let L := fun γ => llr (μ.map TPos) μ (TPos γ) + llr (μ.map TNeg) μ (TNeg γ)
  have hmPos : Measurable TPos := measurable_localizedShift _ _ _
  have hmNeg : Measurable TNeg := measurable_localizedShift _ _ _
  obtain ⟨hACPos, hACNeg, hCost⟩ := ae_transportedLLR_add_eq_cost hβ ha hΓ
  have hFin := lintegral_configurationSymmetricCost_lt_top (β := β) hI hPair ha
  have hReal : L =ᵐ[μ] fun γ => (configurationSymmetricCost β R a γ).toReal := by
    filter_upwards [hCost] with γ hγ
    rw [← hγ.2, ENNReal.toReal_ofReal hγ.1]
  have hInt := (integrable_congr hReal).2 (integrable_configurationSymmetricCost_toReal hFin)
  rw [symmetric_klDiv_eq_lintegral hmPos hmNeg hACPos hACNeg hInt (hCost.mono fun _ h => h.1),
    lintegral_congr_ae (hCost.mono fun _ h => h.2)]
  exact lintegral_configurationSymmetricCost β R a P

/-- Proposition 2.3 using the paper's exterior specification. -/
theorem proposition_2_3_of_disintegration (β : ℝ) (hβ : 0 < β)
    (hDis : HasPaperDisintegration β (sineBetaLaw β hβ)) :
    UniformLocalizedEntropyBound (sineBetaLaw β hβ) := by
  have hI := (isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ
  have hPair := sineBeta_boundedTwoPointDensity β hβ
  exact uniformLocalizedEntropyBound_of_symmetricIdentity hI hPair
    (localizedSymmetricEntropyIdentity_of_disintegration hβ hI hPair hDis)

/-- The entire DLR-uniqueness branch from the paper's exact exterior product law. -/
theorem theorem_1_1_of_disintegration
    (hDis : ∀ (β : ℝ) (hβ : 0 < β), HasPaperDisintegration β (sineBetaLaw β hβ)) :
    SineBetaTailTriviality.theorem_1_1 :=
  theorem_1_1_of_uniformLocalizedEntropyBound fun β hβ =>
    proposition_2_3_of_disintegration β hβ (hDis β hβ)

end SineBetaTailTriviality

end
