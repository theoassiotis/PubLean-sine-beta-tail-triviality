module

public import SineBetaMom.JacobiGreenReferenceSpectrum
public import SineBetaMom.FiniteJacobiGreenSpectrum
public import SineBetaMom.JacobiOperatorTransport
public import SineBetaMom.FiniteJacobiDiracLaw

@[expose] public section

open Filter MeasureTheory Module.End ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The finite path constructed from the labelled angles and positive
spectral weights. Array index `n` represents positive rank `n+1`. -/
noncomputable def jacobiGreenArrayPath {Ω : Type*}
    (θ : (n : ℕ) → Ω → Angles (n+1)) (w : (n : ℕ) → Ω → Fin (n+1) → ℝ)
    (n : ℕ) (ω : Ω) : DiracPath :=
  finiteJacobiDiracPath (modifiedVerblunsky
    (finiteVerblunsky (fun j => unitPoint (θ n ω j)) (w n ω))) (n+1)

private def extendPositiveRankAngles {Ω : Type*}
    (θ : (n : ℕ) → Ω → Angles (n+1)) : (N : ℕ) → Ω → Angles N
  | 0 => fun _ => Fin.elim0
  | n+1 => θ n

private theorem tendstoLocallyUniformly_of_succ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly (fun n => F (n+1)) f atTop) :
    TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  have hU := h K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hU ε hε)
  refine eventually_atTop.2 ⟨n₀ + 1, ?_⟩
  intro n hn z hz
  cases n with
  | zero => omega
  | succ n => exact hn₀ n (by omega) z hz

private theorem ae_regular_of_labelledJacobiAngles {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {β δ : ℝ} {N : ℕ} {θ : Ω → Angles N}
    (hθ : MeasurePreserving θ ν (jacobiLaw β δ N)) :
    ∀ᵐ ω ∂ν, Function.Injective (fun j => unitPoint (θ ω j)) ∧
      ∀ j, unitPoint (θ ω j) ≠ 1 := by
  have hAc := (jacobiLaw_ac β δ N).ae_le
  filter_upwards [hθ.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_open_chart N)),
    hθ.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_distinct N)),
    hθ.quasiMeasurePreserving.ae (hAc (characteristic_one_ne_zero_ae N))]
    with ω hAngle hInj hChar
  have hAngle' (j : Fin N) : θ ω j ∈ angleInterval := ⟨(hAngle j).1.le, (hAngle j).2⟩
  refine ⟨fun i j h => hInj (unitPoint_injOn (hAngle' i) (hAngle' j) h), fun j h => ?_⟩
  apply hChar
  unfold characteristic
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [unitPoint_neg, h]

/-- The labelled finite Jacobi laws and a measurable limiting Dirac path
give the operator reference once the squared kernel distance and the
integral trace converge almost surely. The final spectral simplicity
assumption identifies the indexed determinant with the real-point product. -/
theorem exists_jacobiOperatorReference_of_labelledDiracArrays
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (θ : (n : ℕ) → Ω → Angles (n+1)) (w : (n : ℕ) → Ω → Fin (n+1) → ℝ)
    (hLaw : ∀ n, MeasurePreserving (θ n) ν (jacobiLaw β δ (n+1)))
    (hW : ∀ n, ∀ᵐ ω ∂ν, ∀ j, 0 < w n ω j)
    (P : Ω → DiracPath)
    (hX : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hY : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hQ : Measurable (fun ω => (P ω).endpoint))
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y)
    (hI : ∀ ω, Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n =>
      ∫ p, ‖diracResolventKernel (jacobiGreenArrayPath θ w n ω) p -
        diracResolventKernel (P ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0))
    (hTrace : ∀ᵐ ω ∂ν, Tendsto (fun n =>
      ∫ t, diracTraceIntegrand (jacobiGreenArrayPath θ w n ω) t ∂diracTimeVolume) atTop
        (𝓝 (∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)))
    (hSimple : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω)).toLinearMap a) ≤ 1) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue ∩
          Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let r (ω : Ω) : ℤ → ℝ := (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue
  let τ (ω : Ω) := ∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume
  let ξ (ω : Ω) := diracResolventSecular (P ω) (hx ω) (hy ω) (hI ω)
  let points (ω : Ω) := reciprocalSpectralPoints (r ω)
  have hs (ω : Ω) : Summable (fun i => (r ω i)^2) :=
    (hasSum_diracResolventSpectrum_intValue_sq (P ω) (hx ω) (hy ω) (hI ω)).summable
  have hKMeas := measurable_diracResolventKernelClass_of_jointlyMeasurable hX hY hQ hx hy hI
  have hRMeas := measurable_diracResolventSpectrum_intValue hx hy hI hKMeas
  have hTraceMeas := measurable_diracIntegralTrace hX hY hQ
  have hFiniteRegular : ∀ᵐ ω ∂ν, ∀ n,
      Function.Injective (fun j => unitPoint (θ n ω j)) ∧
        (∀ j, unitPoint (θ n ω j) ≠ 1) ∧ (∀ j, 0 < w n ω j) := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [ae_regular_of_labelledJacobiAngles (hLaw n), hW n] with ω hp hw
    exact ⟨hp.1, hp.2, hw⟩
  let θFull := extendPositiveRankAngles θ
  have hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly
      (fun N : ℕ => centredQ (θFull N ω)) (ξ ω) atTop := by
    filter_upwards [hKernel, hTrace, hFiniteRegular] with ω hK hT hReg
    apply tendstoLocallyUniformly_of_succ
    let γ (n : ℕ) := modifiedVerblunsky
      (finiteVerblunsky (fun j => unitPoint (θ n ω j)) (w n ω))
    let Pn (n : ℕ) := finiteJacobiDiracPath (γ n) (n+1)
    have hFX (n : ℕ) : Measurable (Pn n).x := measurable_finiteJacobiDiracPath_x (γ n) (n+1)
    have hFY (n : ℕ) : Measurable (Pn n).y := measurable_finiteJacobiDiracPath_y (γ n) (n+1)
    have hFI (n : ℕ) : Integrable (fun p => ‖diracResolventKernel (Pn n) p‖^2)
        (diracTimeVolume.prod diracTimeVolume) :=
      integrable_finiteJacobiDiracPath_kernel_sq (γ n) (Nat.succ_pos n)
    have hConv := tendstoLocallyUniformly_diracResolventSecular
      (P := Pn) hFX hFY (hx ω) (hy ω) hFI (hI ω) hK hT
    apply hConv.congr
    intro n z
    obtain ⟨hD, hAtOne, hPos⟩ := hReg n
    exact congrFun (centredQ_eq_finiteJacobiDiracResolventSecular_checked
      (Nat.succ_pos n) (θ n ω) hD hAtOne (w n ω) hPos).symm z
  let R : JacobiOperatorReference β δ := {
    Sample := Ω
    space := inferInstance
    standardBorel := inferInstance
    law := ν
    probability := inferInstance
    angles := θFull
    finiteLaw := by
      intro N hN
      cases N with
      | zero => omega
      | succ n => exact hLaw n
    points := points
    rationalCountsMeasurable := fun _ _ => measurable_reciprocalSpectralPoints_encard
      hRMeas measurableSet_Ioo
    locallyFinite := Eventually.of_forall fun ω R => locallyFinite_reciprocalSpectralPoints (hs ω) R
    secular := ξ
    jointlyMeasurable := measurable_uncurry_diracResolventSecular hx hy hI hKMeas hTraceMeas
    entire := Eventually.of_forall fun ω => differentiable_normalizedReciprocalSecular
      (r ω) (hs ω) (τ ω)
    locallyUniform := hLim
    zeros := Eventually.of_forall fun ω => normalizedReciprocalSecular_zeroSet_eq (hs ω) (τ ω)
    determinant := by
      filter_upwards [hSimple] with ω hω
      let S := diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)
      have hInj : Set.InjOn (r ω) {i | r ω i ≠ 0} := by
        intro i hi j hj he
        apply Equiv.intEquivNatSumNat.injective
        exact S.injOn_value_of_finrank_le_one
          (isCompactOperator_diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω))
          (diracResolventOperator_isSymmetric (P ω) (hx ω) (hy ω) (hI ω)) hω hi hj he
      exact ⟨τ ω, normalizedReciprocalSecular_eq_reciprocalSpectralPoints_product hInj (τ ω)⟩ }
  exact ⟨R, rfl⟩

end SineBetaMom

end
