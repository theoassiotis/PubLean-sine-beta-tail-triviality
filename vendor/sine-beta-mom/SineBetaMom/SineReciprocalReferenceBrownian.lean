module

public import SineBetaMom.SineReciprocalReferenceDirac
public import SineBetaMom.JacobiGreenReferenceAE
public import SineBetaMom.HyperbolicBrownianMeasurable

@[expose] public section

open Filter MeasureTheory Module.End ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem diracOperator_path_congr {P Q : DiracPath} (h : P = Q)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hx' : Measurable Q.x) (hy' : Measurable Q.y)
    (hI' : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    diracResolventOperator P hx hy hI = diracResolventOperator Q hx' hy' hI' := by
  subst Q
  rfl

private theorem diracSlots_path_congr {P Q : DiracPath} (h : P = Q)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hx' : Measurable Q.x) (hy' : Measurable Q.y)
    (hI' : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    (diracResolventSpectrum P hx hy hI).intValue = (diracResolventSpectrum Q hx' hy' hI').intValue := by
  subst Q
  rfl

/-- The circular Jacobi reciprocal operator reference from exact raw rows and a product
Brownian driver. Square-integrability and simplicity of the limiting kernel
are almost-sure consequences of the Brownian path bounds. -/
theorem exists_jacobiReciprocalOperatorReference_of_hyperbolicBrownianCoupling
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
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
          ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0)) :
    ∃ O : ReciprocalOperatorReference (jacobiLaw β δ), O.law.map O.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracReciprocalSpectrumValueOrZero (hyperbolicBrownianDiracPath β δ (driver ω))
          (measurable_hyperbolicBrownianDiracPath_x β δ (driver ω))
          (measurable_hyperbolicBrownianDiracPath_y β δ (driver ω))) ∩
            Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  classical
  let θ (n : ℕ) (ω : Ω) := (row n ω).1
  let w (n : ℕ) (ω : Ω) := (row n ω).2
  have hAngles (n : ℕ) : MeasurePreserving (θ n) ν (jacobiLaw β δ (n+1)) :=
    (measurePreserving_jacobiGammaRaw_angles hβ n).comp (hRow n)
  have hPos (n : ℕ) : ∀ᵐ ω ∂ν, ∀ j, 0 < w n ω j := by
    let : IsProbabilityMeasure (jacobiLaw β δ (n+1)) :=
      jacobiLaw_isProbabilityMeasure hβ.le hδ _
    let : IsProbabilityMeasure (spectralGammaRawWeightLaw (β/2) (n+1)) :=
      spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) _
    have hSnd : MeasurePreserving Prod.snd (jacobiGammaRawSourceLaw β δ n)
        (spectralGammaRawWeightLaw (β/2) (n+1)) := measurePreserving_snd
    have h := (hSnd.comp (hRow n)).quasiMeasurePreserving.ae
      (spectralGammaRawWeightLaw_ae_positive (half_pos hβ) (n+1))
    exact h.mono fun _ hω i => hω i (mem_univ i)
  let P (ω : Ω) := hyperbolicBrownianDiracPath β δ (driver ω)
  let hx (ω : Ω) := measurable_hyperbolicBrownianDiracPath_x β δ (driver ω)
  let hy (ω : Ω) := measurable_hyperbolicBrownianDiracPath_y β δ (driver ω)
  obtain ⟨hX, hY, hQ⟩ := measurable_hyperbolicBrownianDiracPath β δ
  have hJoint : Measurable (fun p : Ω × ℝ => (driver p.1, p.2)) :=
    (hDriver.measurable.comp measurable_fst).prodMk measurable_snd
  have hSimple : ∀ᵐ ω ∂ν, ∃ hI : Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume),
      ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
        (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) hI).toLinearMap a) ≤ 1 :=
    hDriver.quasiMeasurePreserving.ae (ae_hyperbolicBrownianPath_simpleSpectrum hB hW hβ hδ)
  let G : Set Ω := {ω | Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
    (diracTimeVolume.prod diracTimeVolume)}
  let E : Set Ω := (toMeasurable ν Gᶜ)ᶜ
  have hGood : ∀ᵐ ω ∂ν, ω ∈ G := hSimple.mono fun _ h => h.choose
  have hE : MeasurableSet E := (measurableSet_toMeasurable ν Gᶜ).compl
  have hSub : E ⊆ G := compl_subset_comm.2 (subset_toMeasurable ν Gᶜ)
  have hFull : ∀ᵐ ω ∂ν, ω ∈ E := by
    have hNull : ν Gᶜ = 0 := ae_iff.mp hGood
    rw [ae_iff]
    change ν Eᶜ = 0
    simpa only [E, compl_compl, measure_toMeasurable] using hNull
  let P₀ := finiteJacobiDiracPath (fun _ => 0) 1
  let Q (ω : Ω) := if ω ∈ E then P ω else P₀
  have hEq (ω : Ω) (hω : ω ∈ E) : Q ω = P ω := ite_eq_left hω
  have hDom : MeasurableSet {p : Ω × ℝ | p.1 ∈ E} := hE.preimage measurable_fst
  have hX' : Measurable (fun p : Ω × ℝ => (Q p.1).x p.2) := by
    have h : Measurable (fun p : Ω × ℝ => if p.1 ∈ E then (P p.1).x p.2 else P₀.x p.2) :=
      Measurable.ite hDom (hX.comp hJoint)
        ((measurable_finiteJacobiDiracPath_x (fun _ => 0) 1).comp measurable_snd)
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ E <;> simp [Q, P, P₀, hp]
  have hY' : Measurable (fun p : Ω × ℝ => (Q p.1).y p.2) := by
    have h : Measurable (fun p : Ω × ℝ => if p.1 ∈ E then (P p.1).y p.2 else P₀.y p.2) :=
      Measurable.ite hDom (hY.comp hJoint)
        ((measurable_finiteJacobiDiracPath_y (fun _ => 0) 1).comp measurable_snd)
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ E <;> simp [Q, P, P₀, hp]
  have hQ' : Measurable (fun ω => (Q ω).endpoint) := by
    have h : Measurable (fun ω => if ω ∈ E then (P ω).endpoint else P₀.endpoint) :=
      Measurable.ite (p := fun ω => ω ∈ E) hE (hQ.comp hDriver.measurable) measurable_const
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp [Q, P, hω]
  have hx' (ω : Ω) : Measurable (Q ω).x :=
    hX'.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hy' (ω : Ω) : Measurable (Q ω).y :=
    hY'.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hI' (ω : Ω) : Integrable (fun p => ‖diracResolventKernel (Q ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := by
    by_cases h : ω ∈ E
    · rw [hEq ω h]
      exact hSub h
    · simpa only [Q, ite_eq_right h, P₀] using integrable_finiteJacobiDiracPath_kernel_sq (fun _ => 0)
        (N := 1) Nat.one_pos
  have hK' : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (jacobiGreenArrayPath θ w n ω) p -
        diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0) := by
    filter_upwards [hKernel, hFull] with ω hK hω
    rw [hEq ω hω]
    exact hK
  have hSimple' : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (Q ω) (hx' ω) (hy' ω) (hI' ω)).toLinearMap a) ≤ 1 := by
    filter_upwards [hSimple, hFull] with ω h hω
    obtain ⟨hi, hs⟩ := h
    rw [diracOperator_path_congr (hEq ω hω) (hx' ω) (hy' ω) (hI' ω) (hx ω) (hy ω) hi]
    exact hs
  obtain ⟨O, hO⟩ := exists_reciprocalOperatorReference_of_labelledDiracArrays ν θ w
    hAngles (fun n => jacobiLaw_ac β δ (n+1)) hPos Q hX' hY' hQ' hx' hy' hI' hK' hSimple'
  refine ⟨O, hO.trans (Measure.map_congr ?_)⟩
  filter_upwards [hFull] with ω hω
  have hi : Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := hSub hω
  funext ab
  have hFallback : diracReciprocalSpectrumValueOrZero (P ω) (hx ω) (hy ω) =
      (diracResolventSpectrum (P ω) (hx ω) (hy ω) hi).intValue := by
    simp only [diracReciprocalSpectrumValueOrZero, dite_eq_left hi]
  have hSlots := diracSlots_path_congr (hEq ω hω) (hx' ω) (hy' ω) (hI' ω) (hx ω) (hy ω) hi
  exact congrArg (fun v : ℤ → ℝ =>
    (reciprocalSpectralPoints v ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal)
    (hSlots.trans hFallback.symm)

/-- The zero-tilt specialization with exact labelled circular marginals. -/
theorem exists_sineReciprocalOperatorReference_of_hyperbolicBrownianCoupling
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β : ℝ} (hβ : 0 < β) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β 0 n))
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (driver : Ω → OneSidedRealPath × OneSidedRealPath)
    (hDriver : MeasurePreserving driver ν (μB.prod μW))
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (hyperbolicBrownianDiracPath β 0 (driver ω)) p‖^2
          ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0)) :
    ∃ O : SineReciprocalOperatorReference β, O.law.map O.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracReciprocalSpectrumValueOrZero (hyperbolicBrownianDiracPath β 0 (driver ω))
          (measurable_hyperbolicBrownianDiracPath_x β 0 (driver ω))
          (measurable_hyperbolicBrownianDiracPath_y β 0 (driver ω))) ∩
            Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  have h := exists_jacobiReciprocalOperatorReference_of_hyperbolicBrownianCoupling
    hβ le_rfl ν row hRow hB hW driver hDriver hKernel
  have hLaw : jacobiLaw β 0 = circularLaw β := funext (jacobiLaw_zero_eq_circularLaw β)
  rw [hLaw] at h
  obtain ⟨O, hO⟩ := h
  exact ⟨O.toSine, hO⟩

end SineBetaMom

end
