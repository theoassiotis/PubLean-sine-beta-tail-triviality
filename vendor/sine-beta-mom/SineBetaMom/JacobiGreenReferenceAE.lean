module

public import SineBetaMom.JacobiGreenReferenceRawArray
import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

open Filter MeasureTheory Module.End Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The reciprocal spectrum supported on square-integrable Dirac kernels.
The constant zero list extends the values beyond this event. -/
noncomputable def diracReciprocalSpectrumValueOrZero (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y) : ℤ → ℝ :=
  open Classical in
    if hI : Integrable (fun p => ‖diracResolventKernel P p‖^2)
        (diracTimeVolume.prod diracTimeVolume) then
      (diracResolventSpectrum P hx hy hI).intValue
    else 0

private theorem diracResolventOperator_eq_of_path_eq {P Q : DiracPath} (h : P = Q)
    (hxP : Measurable P.x) (hyP : Measurable P.y) (hxQ : Measurable Q.x) (hyQ : Measurable Q.y)
    (hIP : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hIQ : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    diracResolventOperator P hxP hyP hIP = diracResolventOperator Q hxQ hyQ hIQ := by
  subst Q
  rfl

private theorem diracResolventSpectrum_intValue_eq_of_path_eq {P Q : DiracPath} (h : P = Q)
    (hxP : Measurable P.x) (hyP : Measurable P.y) (hxQ : Measurable Q.x) (hyQ : Measurable Q.y)
    (hIP : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hIQ : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    (diracResolventSpectrum P hxP hyP hIP).intValue =
      (diracResolventSpectrum Q hxQ hyQ hIQ).intValue := by
  subst Q
  rfl

/-- It suffices that the limiting kernel is square-integrable and has simple
nonzero spectrum almost surely. The reference law is unchanged by choosing
a fixed finite path on the measurable exceptional set. -/
theorem exists_jacobiOperatorReference_of_jacobiGammaRawDiracArrays_ae
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n))
    (P : Ω → DiracPath)
    (hX : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hY : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hQ : Measurable (fun ω => (P ω).endpoint))
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y)
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (P ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0))
    (hTrace : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop (𝓝 (∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)))
    (hSimple : ∀ᵐ ω ∂ν, ∃ hI : Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume),
      ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
        (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) hI).toLinearMap a) ≤ 1) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracReciprocalSpectrumValueOrZero (P ω) (hx ω) (hy ω)) ∩
          Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  classical
  let G : Set Ω := {ω | Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
    (diracTimeVolume.prod diracTimeVolume)}
  have hGood : ∀ᵐ ω ∂ν, ω ∈ G := hSimple.mono fun _ h => h.choose
  let S : Set Ω := (toMeasurable ν Gᶜ)ᶜ
  have hSub : S ⊆ G := compl_subset_comm.2 (subset_toMeasurable ν Gᶜ)
  have hS : MeasurableSet S := (measurableSet_toMeasurable ν Gᶜ).compl
  have hFull : ∀ᵐ ω ∂ν, ω ∈ S := by
    have hGNull : ν Gᶜ = 0 := ae_iff.1 hGood
    rw [ae_iff]
    change ν Sᶜ = 0
    simpa only [S, compl_compl, measure_toMeasurable] using hGNull
  let P₀ := finiteJacobiDiracPath (fun _ => 0) 1
  let Q (ω : Ω) := if ω ∈ S then P ω else P₀
  have hEQ (ω : Ω) (hω : ω ∈ S) : Q ω = P ω := ite_eq_left hω
  have hDom : MeasurableSet {p : Ω × ℝ | p.1 ∈ S} := hS.preimage measurable_fst
  have hX' : Measurable (fun p : Ω × ℝ => (Q p.1).x p.2) := by
    have hX₀ : Measurable (fun p : Ω × ℝ => P₀.x p.2) :=
      (measurable_finiteJacobiDiracPath_x (fun _ => 0) 1).comp measurable_snd
    have hMX : Measurable (fun p : Ω × ℝ => if p.1 ∈ S then (P p.1).x p.2 else P₀.x p.2) :=
      Measurable.ite hDom hX hX₀
    convert hMX using 1
    funext p
    by_cases h : p.1 ∈ S
    · simp only [Q, ite_eq_left h]
    · simp only [Q, ite_eq_right h]
  have hY' : Measurable (fun p : Ω × ℝ => (Q p.1).y p.2) := by
    have hY₀ : Measurable (fun p : Ω × ℝ => P₀.y p.2) :=
      (measurable_finiteJacobiDiracPath_y (fun _ => 0) 1).comp measurable_snd
    have hMY : Measurable (fun p : Ω × ℝ => if p.1 ∈ S then (P p.1).y p.2 else P₀.y p.2) :=
      Measurable.ite hDom hY hY₀
    convert hMY using 1
    funext p
    by_cases h : p.1 ∈ S
    · simp only [Q, ite_eq_left h]
    · simp only [Q, ite_eq_right h]
  have hQ' : Measurable (fun ω => (Q ω).endpoint) := by
    have hMQ : Measurable (fun ω => if ω ∈ S then (P ω).endpoint else P₀.endpoint) :=
      Measurable.ite (p := fun ω => ω ∈ S) hS hQ measurable_const
    convert hMQ using 1
    funext ω
    by_cases h : ω ∈ S
    · simp only [Q, ite_eq_left h]
    · simp only [Q, ite_eq_right h]
  have hx' (ω : Ω) : Measurable (Q ω).x :=
    hX'.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hy' (ω : Ω) : Measurable (Q ω).y :=
    hY'.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hI' (ω : Ω) : Integrable (fun p => ‖diracResolventKernel (Q ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := by
    by_cases h : ω ∈ S
    · rw [hEQ ω h]
      exact hSub h
    · simpa only [Q, ite_eq_right h, P₀] using integrable_finiteJacobiDiracPath_kernel_sq (fun _ => 0)
        (N := 1) Nat.one_pos
  have hK' : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0) := by
    filter_upwards [hKernel, hFull] with ω h hω
    rwa [hEQ ω hω]
  have hT' : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop (𝓝 (∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume)) := by
    filter_upwards [hTrace, hFull] with ω h hω
    rwa [hEQ ω hω]
  have hSimple' : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (Q ω) (hx' ω) (hy' ω) (hI' ω)).toLinearMap a) ≤ 1 := by
    filter_upwards [hSimple, hFull] with ω h hω
    obtain ⟨hi, hSimpleω⟩ := h
    rw [diracResolventOperator_eq_of_path_eq (hEQ ω hω) (hx' ω) (hy' ω) (hx ω) (hy ω) (hI' ω) hi]
    exact hSimpleω
  obtain ⟨R, hR⟩ := exists_jacobiOperatorReference_of_jacobiGammaRawDiracArrays
    hβ hδ ν row hRow Q hX' hY' hQ' hx' hy' hI' hK' hT' hSimple'
  refine ⟨R, hR.trans (Measure.map_congr ?_)⟩
  filter_upwards [hFull] with ω hω
  have hi : Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := hSub hω
  funext ab
  simp only [diracReciprocalSpectrumValueOrZero, dite_eq_left hi]
  rw [diracResolventSpectrum_intValue_eq_of_path_eq (hEQ ω hω)
    (hx' ω) (hy' ω) (hx ω) (hy ω) (hI' ω) hi]

end SineBetaMom

end
