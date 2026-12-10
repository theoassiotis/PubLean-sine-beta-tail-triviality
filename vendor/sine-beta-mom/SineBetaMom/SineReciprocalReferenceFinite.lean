module

public import SineBetaMom.SineReciprocalReference
public import SineBetaMom.FiniteJacobiGreenSpectrum
public import SineBetaMom.ReferenceAngleChart
import SineBetaMom.SpectralWeightGammaOrdered

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- Signed reciprocal slots of the finite Jacobi Green operator. -/
noncomputable def finiteJacobiGreenSlots (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) : ℤ → ℝ :=
  (diracResolventSpectrum (finiteJacobiDiracPath γ N) (measurable_finiteJacobiDiracPath_x γ N)
    (measurable_finiteJacobiDiracPath_y γ N) (integrable_finiteJacobiDiracPath_kernel_sq γ hN)).intValue

theorem finiteJacobiGreenSlots_summable_sq (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    Summable (fun i => (finiteJacobiGreenSlots γ hN i)^2) :=
  (hasSum_diracResolventSpectrum_intValue_sq (finiteJacobiDiracPath γ N)
    (measurable_finiteJacobiDiracPath_x γ N) (measurable_finiteJacobiDiracPath_y γ N)
    (integrable_finiteJacobiDiracPath_kernel_sq γ hN)).summable

/-- Finite Green reciprocal slots are simple away from the zero padding. -/
theorem finiteJacobiGreenSlots_simple (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) :
    Set.InjOn (finiteJacobiGreenSlots γ hN) {i | finiteJacobiGreenSlots γ hN i ≠ 0} := by
  let P := finiteJacobiDiracPath γ N
  let hx := measurable_finiteJacobiDiracPath_x γ N
  let hy := measurable_finiteJacobiDiracPath_y γ N
  let hI := integrable_finiteJacobiDiracPath_kernel_sq γ hN
  let T := diracResolventSpectrum P hx hy hI
  have hSimple := T.injOn_value_of_finrank_le_one
    (isCompactOperator_diracResolventOperator P hx hy hI)
    (diracResolventOperator_isSymmetric P hx hy hI)
    (fun _ ha => finiteJacobiGreenOperator_eigenspace_finrank_le_one γ hN hDisk ha)
  intro i hi j hj hij
  exact Equiv.intEquivNatSumNat.injective (hSimple hi hj hij)

/-- The normalized finite Green product identifies the full periodic
spectrum from the original labelled angles. -/
theorem finiteJacobiGreenSlots_periodic {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hDistinct : Function.Injective (fun j => unitPoint (θ j)))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) :
    let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)
    reciprocalSpectralPoints (finiteJacobiGreenSlots γ hN) =
      {x | ∃ (j : Fin N) (k : ℤ), x = (N : ℝ) * (θ j + (k : ℝ) * radianPeriod)} := by
  intro γ
  let P := finiteJacobiDiracPath γ N
  let hx := measurable_finiteJacobiDiracPath_x γ N
  let hy := measurable_finiteJacobiDiracPath_y γ N
  let hI := integrable_finiteJacobiDiracPath_kernel_sq γ hN
  have hProduct : centredQ θ = diracResolventSecular P hx hy hI :=
    centredQ_eq_finiteJacobiDiracResolventSecular_checked hN θ hDistinct hAtOne w hw
  have hZeros : {x : ℝ | diracResolventSecular P hx hy hI (x : ℂ) = 0} =
      reciprocalSpectralPoints (finiteJacobiGreenSlots γ hN) :=
    normalizedReciprocalSecular_realZeroSet (finiteJacobiGreenSlots_summable_sq γ hN) _
  rw [← hZeros, ← hProduct]
  ext x
  change centredQ θ (x : ℂ) = 0 ↔ _
  rw [← finiteJacobiSecular_eq_centredQ hN θ hDistinct hAtOne w hw,
    finiteJacobiSecular_eq_zero_iff hN θ hDistinct hAtOne w hw]
  constructor
  · rintro ⟨j, k, hk⟩
    have h := Complex.ofReal_injective hk
    refine ⟨j, k, ?_⟩
    rw [h, radianPeriod]
    ring
  · rintro ⟨j, k, hk⟩
    refine ⟨j, k, congrArg Complex.ofReal ?_⟩
    rw [hk, radianPeriod]
    ring

/-- Cutting the finite Green spectrum to the principal chart recovers
exactly the scaled input angles. The statement applies in particular to
the zero-tilt finite Jacobi representation of the circular β-ensemble. -/
theorem finiteJacobiGreenSlots_chart {N : ℕ} (hN : 0 < N) (θ : Angles N)
    (hDistinct : Function.Injective (fun j => unitPoint (θ j)))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j)
    (hChart : ∀ j, θ j ∈ angleInterval) :
    let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)
    Set.range (fun j => (N : ℝ) * θ j) =
      reciprocalSpectralPoints (finiteJacobiGreenSlots γ hN) ∩ spatialInterval N := by
  intro γ
  rw [finiteJacobiGreenSlots_periodic hN θ hDistinct hAtOne w hw]
  have h := range_scaledPrincipalAngles hN θ
  simp_rw [principalAngle_eq_self_of_mem (hChart _)] at h
  exact h

/-- Any absolutely continuous labelled angle row has the finite Green chart
identity and simple nonzero slots almost surely with positive weights. -/
theorem ae_finiteJacobiGreenSlots_chart_of_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ} (hN : 0 < N)
    {θ : Ω → Angles N} {μ : Measure (Angles N)} (hθ : MeasurePreserving θ ν μ)
    (hAc : μ ≪ anglesVolume N)
    {w : Ω → Fin N → ℝ} (hw : ∀ᵐ ω ∂ν, ∀ j, 0 < w ω j) :
    ∀ᵐ ω ∂ν,
      let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ ω j)) (w ω))
      Set.InjOn (finiteJacobiGreenSlots γ hN) {i | finiteJacobiGreenSlots γ hN i ≠ 0} ∧
      Set.range (fun j => (N : ℝ) * θ ω j) =
        reciprocalSpectralPoints (finiteJacobiGreenSlots γ hN) ∩ spatialInterval N := by
  filter_upwards [hθ.quasiMeasurePreserving.ae (hAc.ae_le (ae_anglesVolume_open_chart N)),
    hθ.quasiMeasurePreserving.ae (hAc.ae_le (ae_anglesVolume_distinct N)),
    hθ.quasiMeasurePreserving.ae (hAc.ae_le (characteristic_one_ne_zero_ae N)), hw]
    with ω hAng hReal hChar hW
  have hChart (j : Fin N) : θ ω j ∈ angleInterval := ⟨(hAng j).1.le, (hAng j).2⟩
  have hDistinct : Function.Injective (fun j => unitPoint (θ ω j)) :=
    fun i j h => hReal (unitPoint_injOn (hChart i) (hChart j) h)
  have hAtOne (j : Fin N) : unitPoint (θ ω j) ≠ 1 := by
    intro h
    apply hChar
    unfold characteristic
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [unitPoint_neg, h]
  dsimp only
  refine ⟨finiteJacobiGreenSlots_simple _ hN ?_,
    finiteJacobiGreenSlots_chart hN (θ ω) hDistinct hAtOne (w ω) hW hChart⟩
  intro k hk
  rw [norm_modifiedVerblunsky]
  exact norm_finiteVerblunsky_lt_one (fun j => norm_unitPoint (θ ω j)) hDistinct hW hk

/-- The finite Green chart identity for labelled CβE rows. -/
theorem ae_finiteJacobiGreenSlots_chart_of_circularLaw
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : ℝ} {N : ℕ} (hN : 0 < N)
    {θ : Ω → Angles N} (hθ : MeasurePreserving θ ν (circularLaw β N))
    {w : Ω → Fin N → ℝ} (hw : ∀ᵐ ω ∂ν, ∀ j, 0 < w ω j) :
    ∀ᵐ ω ∂ν,
      let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ ω j)) (w ω))
      Set.InjOn (finiteJacobiGreenSlots γ hN) {i | finiteJacobiGreenSlots γ hN i ≠ 0} ∧
      Set.range (fun j => (N : ℝ) * θ ω j) =
        reciprocalSpectralPoints (finiteJacobiGreenSlots γ hN) ∩ spatialInterval N :=
  ae_finiteJacobiGreenSlots_chart_of_absolutelyContinuous hN hθ (circularLaw_ac β N) hw

/-- Zero real Jacobi tilt is exactly the labelled circular law. -/
theorem jacobiLaw_zero_eq_circularLaw (β : ℝ) (N : ℕ) :
    jacobiLaw β 0 N = circularLaw β N := by
  unfold jacobiLaw circularLaw jacobiZ circularZ jacobiWeight
  simp

end SineBetaMom

end
