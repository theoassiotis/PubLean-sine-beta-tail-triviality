module

public import SineBetaMom.HyperbolicBrownianMeasurable
public import SineBetaMom.JacobiGreenReferenceAE

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- Exact positive-tilt Jacobi operator reference for any coupling of the
finite raw rows and the product Brownian path, once the squared resolvent
kernel distance and integral trace converge almost surely. -/
theorem exists_jacobiOperatorReference_of_hyperbolicBrownianCoupling
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n))
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (driver : Ω → OneSidedRealPath × OneSidedRealPath)
    (hDriver : MeasurePreserving driver ν (μB.prod μW))
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (hyperbolicBrownianDiracPath β δ (driver ω)) p‖^2
          ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0))
    (hTrace : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop
          (𝓝 (∫ t, diracTraceIntegrand (hyperbolicBrownianDiracPath β δ (driver ω)) t ∂diracTimeVolume))) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracReciprocalSpectrumValueOrZero (hyperbolicBrownianDiracPath β δ (driver ω))
          (measurable_hyperbolicBrownianDiracPath_x β δ (driver ω))
          (measurable_hyperbolicBrownianDiracPath_y β δ (driver ω))) ∩
            Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let P (ω : Ω) := hyperbolicBrownianDiracPath β δ (driver ω)
  obtain ⟨hX, hY, hQ⟩ := measurable_hyperbolicBrownianDiracPath β δ
  have hJoint : Measurable (fun a : Ω × ℝ => (driver a.1, a.2)) :=
    (hDriver.measurable.comp measurable_fst).prodMk measurable_snd
  exact exists_jacobiOperatorReference_of_jacobiGammaRawDiracArrays_ae
    hβ hδ ν row hRow P (hX.comp hJoint) (hY.comp hJoint) (hQ.comp hDriver.measurable)
    (fun ω => measurable_hyperbolicBrownianDiracPath_x β δ (driver ω))
    (fun ω => measurable_hyperbolicBrownianDiracPath_y β δ (driver ω))
    hKernel hTrace
    (hDriver.quasiMeasurePreserving.ae (ae_hyperbolicBrownianPath_simpleSpectrum hB hW hβ hδ.le))

/-- The rational interval observations of the hyperbolic Brownian Green
spectrum in the normalization of `JacobiOperatorReference`. -/
noncomputable def hyperbolicBrownianRationalCounts (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (reciprocalSpectralPoints (diracReciprocalSpectrumValueOrZero
    (hyperbolicBrownianDiracPath β δ p) (measurable_hyperbolicBrownianDiracPath_x β δ p)
      (measurable_hyperbolicBrownianDiracPath_y β δ p)) ∩
        Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

theorem aemeasurable_hyperbolicBrownianRationalCounts {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    AEMeasurable (hyperbolicBrownianRationalCounts β δ) (μB.prod μW) := by
  classical
  let P := hyperbolicBrownianDiracPath β δ
  let μ := μB.prod μW
  let G : Set (OneSidedRealPath × OneSidedRealPath) := {p |
    Integrable (fun q => ‖diracResolventKernel (P p) q‖^2) (diracTimeVolume.prod diracTimeVolume)}
  have hGood : ∀ᵐ p ∂μ, p ∈ G :=
    (ae_hyperbolicBrownianPath_simpleSpectrum hB hW hβ hδ).mono fun _ h => h.choose
  let S := (toMeasurable μ Gᶜ)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable μ Gᶜ).compl
  have hSG : S ⊆ G := compl_subset_comm.2 (subset_toMeasurable μ Gᶜ)
  have hFull : ∀ᵐ p ∂μ, p ∈ S := by
    have hNull : μ Gᶜ = 0 := ae_iff.1 hGood
    rw [ae_iff]
    change μ Sᶜ = 0
    simpa only [S, compl_compl, measure_toMeasurable] using hNull
  let PS (p : S) := P p
  have hXS (p : S) : Measurable (PS p).x := measurable_hyperbolicBrownianDiracPath_x β δ p.val
  have hYS (p : S) : Measurable (PS p).y := measurable_hyperbolicBrownianDiracPath_y β δ p.val
  have hIS (p : S) : Integrable (fun q => ‖diracResolventKernel (PS p) q‖^2)
      (diracTimeVolume.prod diracTimeVolume) := hSG p.property
  obtain ⟨hX, hY, hQ⟩ := measurable_hyperbolicBrownianDiracPath β δ
  have hLift : Measurable (fun q : S × ℝ => (q.1.val, q.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hK := measurable_diracResolventKernelClass_of_jointlyMeasurable (P := PS)
    (hX.comp hLift) (hY.comp hLift) (hQ.comp measurable_subtype_coe) hXS hYS hIS
  let F (p : S) (ab : ℚ × ℚ) := (reciprocalSpectralPoints
    (diracResolventSpectrum (PS p) (hXS p) (hYS p) (hIS p)).intValue ∩
      Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal
  have hF : Measurable F :=
    Measurable.of_eval fun _ =>
      measurable_reciprocalSpectralPoints_encard
        (measurable_diracResolventSpectrum_intValue hXS hYS hIS hK) measurableSet_Ioo
  have hM : Measurable (fun p => if hp : p ∈ S then F ⟨p, hp⟩ else fun _ => 0) :=
    hF.dite (measurable_const (a := fun _ => (0 : ℝ≥0∞))) hS
  refine hM.aemeasurable.congr ?_
  filter_upwards [hFull] with p hp
  have hI : Integrable (fun q => ‖diracResolventKernel (P p) q‖^2)
      (diracTimeVolume.prod diracTimeVolume) := hSG hp
  rw [dite_eq_left hp]
  funext ab
  unfold hyperbolicBrownianRationalCounts diracReciprocalSpectrumValueOrZero
  rw [dite_eq_left hI]

/-- The reference's rational interval count law is the pushforward of the
original product Brownian measure, independently of the finite-row coupling. -/
theorem exists_jacobiOperatorReference_of_hyperbolicBrownianCoupling_countLaw
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n))
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (driver : Ω → OneSidedRealPath × OneSidedRealPath)
    (hDriver : MeasurePreserving driver ν (μB.prod μW))
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (hyperbolicBrownianDiracPath β δ (driver ω)) p‖^2
          ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0))
    (hTrace : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop
          (𝓝 (∫ t, diracTraceIntegrand (hyperbolicBrownianDiracPath β δ (driver ω)) t ∂diracTimeVolume))) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      (μB.prod μW).map (hyperbolicBrownianRationalCounts β δ) := by
  obtain ⟨R, hR⟩ := exists_jacobiOperatorReference_of_hyperbolicBrownianCoupling
    hβ hδ ν row hRow hB hW driver hDriver hKernel hTrace
  have hM := aemeasurable_hyperbolicBrownianRationalCounts hB hW hβ hδ.le
  rw [← hDriver.map_eq] at hM
  have hEq := hM.map_map_of_aemeasurable hDriver.measurable.aemeasurable
  rw [hDriver.map_eq] at hEq
  exact ⟨R, hR.trans hEq.symm⟩

end SineBetaMom

end
