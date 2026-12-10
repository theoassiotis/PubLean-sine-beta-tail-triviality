module

public import SineBetaTailTriviality.DeformationJacobian
public import SineBetaTailTriviality.DeformationSectorSymmetry
public import SineBetaTailTriviality.LipschitzConstant
public import SineBetaTailTriviality.PairedGibbsTransport
public import SineBetaTailTriviality.SymmetricKL
public import SineBetaDLR.MainTheoremFiniteEnergy
import Mathlib.Tactic

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem ae_orderedInteriorLaw_deformationCost {β a : ℝ}
    (hβ : 0 < β) (D : CompactLipschitzDeformation) (ha : |a| * (D.lip : ℝ) < 1)
    {η : Configuration} (hη : η ∈ Configuration.Inside (deformationWindow D).carrierᶜ)
    (hzero : η.measure {0} = 0) (n : ℕ) {ω : ℝ → ℝ}
    (hω : ∀ᵐ x ∂(volume : Measure ℝ).restrict (deformationWindow D).carrier,
      0 < ω x ∧ Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω x)))
    (hZp : 0 < gibbsPartition β (deformationWindow D) n ω)
    (hZt : gibbsPartition β (deformationWindow D) n ω < ⊤) :
    let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * (gibbsPartition β (deformationWindow D) n ω)⁻¹
    ∀ᵐ x ∂orderedInteriorLaw β (deformationWindow D) n ω,
      0 ≤ deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x ∧
      ENNReal.ofReal (deformationSectorLogRatio β ω c D a x +
        deformationSectorLogRatio β ω c D (-a) x) =
        configurationDeformationCost β D a (η.add (Configuration.ofTuple x)) := by
  dsimp only
  let W := deformationWindow D
  have ha' : |(-a)| * (D.lip : ℝ) < 1 := by simpa only [abs_neg] using ha
  have hN : 0 < (n.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos n
  have hc := ENNReal.mul_pos hN.ne' (ENNReal.inv_ne_zero.2 hZt.ne)
  have hct := ENNReal.mul_lt_top (by simp : (n.factorial : ℝ≥0∞) < ⊤)
    (ENNReal.inv_lt_top.2 hZp)
  have h0 := ae_orderedInteriorVolume_coord W n hω
  have hPos := (quasiMeasurePreserving_tupleTransport_deformation D a ha n).tendsto_ae.eventually h0
  have hNeg := (quasiMeasurePreserving_tupleTransport_deformation D (-a) ha' n).tendsto_ae.eventually h0
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_orderedInteriorVolume_mem W n, h0, hPos, hNeg] with x hx h₀ h₁ h₂
  exact deformationSectorLogRatio_add_cost hβ.le ha η hη hzero hx.1.injective hx.2
    (fun i => ⟨(h₀ i).1, (h₁ i).1, (h₂ i).1⟩) (fun i => (h₀ i).2)
    (fun i => (h₁ i).2) (fun i => (h₂ i).2) hc hct

/-- The full, unconditioned configuration identity of v1 equation (13). -/
theorem ae_transportedLLR_add_eq_deformationCost {β a : ℝ} {P : PointProcess}
    (hβ : 0 < β) (D : CompactLipschitzDeformation) (ha : |a| * (D.lip : ℝ) < 1)
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ) :
    let TPos := localizedDeformation D a ha
    let TNeg := localizedDeformation D (-a) (by simpa only [abs_neg] using ha)
    let μ := (P : Measure Configuration)
    let L := fun γ => llr (μ.map TPos) μ (TPos γ) + llr (μ.map TNeg) μ (TNeg γ)
    μ.map TPos ≪ μ ∧ μ.map TNeg ≪ μ ∧
      ∀ᵐ γ ∂μ, 0 ≤ L γ ∧ ENNReal.ofReal (L γ) = configurationDeformationCost β D a γ := by
  dsimp only
  have ha' : |(-a)| * (D.lip : ℝ) < 1 := by simpa only [abs_neg] using ha
  let W := deformationWindow D
  let e : Bool → (ℝ ≃ₜ ℝ) := fun b => if b then deformationHomeomorph D a ha
    else deformationHomeomorph D (-a) ha'
  let d : Bool → ℝ → ℝ := fun b => if b then deformationDerivative D a else deformationDerivative D (-a)
  have hFix (b : Bool) : EqOn (e b) id W.carrierᶜ := by
    cases b
    · exact deformationHomeomorph_eq_id_on_window_compl D (-a) ha'
    · exact deformationHomeomorph_eq_id_on_window_compl D a ha
  have hd (b : Bool) : Measurable (d b) := by
    cases b
    · exact measurable_deformationDerivative D (-a)
    · exact measurable_deformationDerivative D a
  have hdp (b : Bool) (x : ℝ) : 0 < d b x := by
    cases b
    · exact deformationDerivative_pos D ha' x
    · exact deformationDerivative_pos D ha x
  have hJac (b : Bool) (n : ℕ) : ((orderedInteriorVolume W n).withDensity (tupleJacobian (d b))).map
      (tupleTransport (e b) n) = orderedInteriorVolume W n := by
    cases b
    · exact map_orderedInteriorVolume_withDensity_deformationJacobian D (-a) ha' n
    · exact map_orderedInteriorVolume_withDensity_deformationJacobian D a ha n
  refine hDLR.ae_transportedLLR_add_eq_sectorCost W e d hFix hd hdp hJac
    (configurationDeformationCost β D a) (measurable_configurationDeformationCost β D a) ?_
  intro η hη hzero n ω hω hZp hZt
  filter_upwards [ae_orderedInteriorLaw_deformationCost hβ D ha hη hzero n hω hZp hZt] with x hx
  let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞) * (gibbsPartition β W n ω)⁻¹
  have hi : orderedGibbsLogRatio β W ω (e true) (d true) x =
      deformationSectorLogRatio β ω c D a x :=
    (deformationSectorLogRatio_eq_tupleTransport β ω c (D := D) ha x).symm
  have hj : orderedGibbsLogRatio β W ω (e false) (d false) x =
      deformationSectorLogRatio β ω c D (-a) x :=
    (deformationSectorLogRatio_eq_tupleTransport β ω c (D := D) ha' x).symm
  rw [hi, hj]
  exact hx

/-- The symmetric relative entropy of the two signed perturbations in equation (5). -/
noncomputable def deformationEntropy (P : PointProcess) (D : CompactLipschitzDeformation)
    (a : ℝ) (ha : |a| * (D.lip : ℝ) < 1) : ℝ≥0∞ :=
  klDiv ((P : Measure Configuration).map (localizedDeformation D a ha)) P +
    klDiv ((P : Measure Configuration).map
      (localizedDeformation D (-a) (by simpa only [abs_neg] using ha))) P

/-- Integrating (13) yields the symmetric entropy, before the Campbell formulas. -/
theorem deformationEntropy_eq_lintegral {β a : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hI : UnitIntensity P) (hPair : BoundedTwoPointDensity P)
    (hDis : HasPaperDisintegration β P) (D : CompactLipschitzDeformation)
    (ha : |a| * (D.lip : ℝ) < 1) :
    deformationEntropy P D a ha =
      ∫⁻ γ, configurationDeformationCost β D a γ ∂(P : Measure Configuration) := by
  obtain ⟨Γ, hΓ⟩ := hDis
  let μ := (P : Measure Configuration)
  let TPos := localizedDeformation D a ha
  let TNeg := localizedDeformation D (-a) (by simpa only [abs_neg] using ha)
  let L := fun γ => llr (μ.map TPos) μ (TPos γ) + llr (μ.map TNeg) μ (TNeg γ)
  have hmPos : Measurable TPos := measurable_localizedDeformation D a ha
  have hmNeg : Measurable TNeg := measurable_localizedDeformation D (-a) _
  obtain ⟨hACPos, hACNeg, hCost⟩ := ae_transportedLLR_add_eq_deformationCost hβ D ha hΓ
  have hReal : L =ᵐ[μ] fun γ => (configurationDeformationCost β D a γ).toReal := by
    filter_upwards [hCost] with γ hγ
    rw [← hγ.2, ENNReal.toReal_ofReal hγ.1]
  have hInt := (integrable_congr hReal).2 (integrable_configurationDeformationCost_toReal hI hPair β D ha)
  unfold deformationEntropy
  rw [symmetric_klDiv_eq_lintegral hmPos hmNeg hACPos hACNeg hInt (hCost.mono fun _ h => h.1)]
  exact lintegral_congr_ae (hCost.mono fun _ h => h.2)

/-- Lemma 2.1 of v1, equations (5) and (6), for every admissible compact Lipschitz profile.
The second Campbell measure is the ordered factorial measure, whose bounded density is (3). -/
theorem lemma_2_1 (β : ℝ) (hβ : 0 < β) (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) :
    let P := sineBetaLaw β hβ
    deformationEntropy P D a ha = (∫⁻ x, deformationJacobianCost D a x) +
      ENNReal.ofReal (β / 2) * ∫⁻ z, deformationPairCost D a z ∂meanSimpleOrderedPairs P ∧
    deformationEntropy P D a ha < ⊤ ∧
    ∀ M : ℝ≥0∞, meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)) →
      deformationEntropy P D a ha ≤
        deformationEntropyFactor D a * ((∫⁻ x, ENNReal.ofReal (deriv D.toFun x ^ 2)) +
          ENNReal.ofReal (β / 2) * (M * halfSobolevEnergy D.toFun)) := by
  dsimp only
  have hI : UnitIntensity (sineBetaLaw β hβ) := (isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ
  have hPair := sineBeta_boundedTwoPointDensity β hβ
  rw [deformationEntropy_eq_lintegral hβ hI hPair (sineBetaLaw_hasPaperDisintegration β hβ) D ha]
  refine ⟨?_, lintegral_configurationDeformationCost_lt_top hI hPair β D ha, fun M hM => ?_⟩
  · rw [lintegral_configurationDeformationCost, intensityMeasure_eq_volume_of_unitIntensity hI]
  · exact lintegral_configurationDeformationCost_le hI hM β D ha

/-- Equation (6) using the attained least Lipschitz constant of the input function. -/
theorem lemma_2_1_leastLipschitzBound (β : ℝ) (hβ : 0 < β) (φ : ℝ → ℝ)
    {K : ℝ≥0} (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) (a : ℝ)
    (ha : |a| * (leastLipschitzBound φ : ℝ) < 1) :
    let D := CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK
    let hD : |a| * (D.lip : ℝ) < 1 := ha
    let P := sineBetaLaw β hβ
    ∀ M : ℝ≥0∞, meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)) →
      deformationEntropy P D a hD ≤
        ENNReal.ofReal (a ^ 2 / (1 - (|a| * (leastLipschitzBound φ : ℝ)) ^ 2)) *
          ((∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) +
            ENNReal.ofReal (β / 2) * (M * halfSobolevEnergy φ)) := by
  exact (lemma_2_1 β hβ (CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK) a ha).2.2

/-- The Lebesgue-density form of equations (5) and (6), with the same
factorial density in the identity and in the essential-supremum bound. -/
theorem lemma_2_1_with_factorial_density (β : ℝ) (hβ : 0 < β) (φ : ℝ → ℝ)
    {K : ℝ≥0} (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) (a : ℝ)
    (ha : |a| * (leastLipschitzBound φ : ℝ) < 1) :
    let D := CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK
    let P := sineBetaLaw β hβ
    ∃ ρ : ℝ × ℝ → ℝ≥0∞, Measurable ρ ∧
      meanSimpleOrderedPairs P = (volume : Measure (ℝ × ℝ)).withDensity ρ ∧
      essSup ρ volume < ⊤ ∧
      deformationEntropy P D a ha =
        (∫⁻ x, ENNReal.ofReal (-Real.log (1 - (a * deriv φ x) ^ 2))) +
        ENNReal.ofReal (β / 2) * ∫⁻ z : ℝ × ℝ,
          ρ z * ENNReal.ofReal (-Real.log (1 - (a * ((φ z.1 - φ z.2) / (z.1 - z.2))) ^ 2)) ∧
      deformationEntropy P D a ha ≤
        ENNReal.ofReal (a ^ 2 / (1 - (|a| * (leastLipschitzBound φ : ℝ)) ^ 2)) *
          ((∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) +
            ENNReal.ofReal (β / 2) * (essSup ρ volume * halfSobolevEnergy φ)) := by
  dsimp only
  let D := CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK
  obtain ⟨ρ, M, hρ, hM, hBound, hMeasure⟩ := (sineBeta_boundedTwoPointDensity β hβ).2
  refine ⟨ρ, hρ, hMeasure, (essSup_le_of_ae_le M hBound).trans_lt hM, ?_, ?_⟩
  · rw [(lemma_2_1 β hβ D a ha).1, hMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hρ (measurable_deformationPairCost D a)]
    rfl
  · apply lemma_2_1_leastLipschitzBound β hβ φ hφ hK a ha
    rw [hMeasure, ← withDensity_const]
    exact withDensity_mono (ENNReal.ae_le_essSup ρ)

end SineBetaTailTriviality

end
