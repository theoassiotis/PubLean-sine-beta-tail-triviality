module

public import SineBetaMom.SineReciprocalReferenceFinite
public import SineBetaMom.JacobiGreenReference

@[expose] public section

open Filter MeasureTheory Module.End Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The labelled positive-rank finite Green arrays and the limit kernel
give the padded reciprocal operator reference from squared kernel convergence.
The limiting kernel enters only through measurable reciprocal slots and
simplicity of its nonzero eigenvalues. -/
theorem exists_reciprocalOperatorReference_of_labelledDiracArrays
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {angleLaw : (N : ℕ) → Measure (Angles N)} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (θ : (n : ℕ) → Ω → Angles (n+1)) (w : (n : ℕ) → Ω → Fin (n+1) → ℝ)
    (hLaw : ∀ n, MeasurePreserving (θ n) ν (angleLaw (n+1)))
    (hAc : ∀ n, angleLaw (n+1) ≪ anglesVolume (n+1))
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
    (hSimple : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω)).toLinearMap a) ≤ 1) :
    ∃ O : ReciprocalOperatorReference angleLaw, O.law.map O.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue ∩
          Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let γ (n : ℕ) (ω : Ω) :=
    modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ n ω j)) (w n ω))
  let s (ω : Ω) : ℤ → ℝ := (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue
  let r : ℕ → Ω → ℤ → ℝ
    | 0 => fun _ _ => 0
    | n+1 => fun ω => finiteJacobiGreenSlots (γ n ω) (Nat.succ_pos n)
  let angles : (N : ℕ) → Ω → Angles N
    | 0 => fun _ => Fin.elim0
    | n+1 => θ n
  have hM := measurable_diracResolventSpectrum_intValue hx hy hI
    (measurable_diracResolventKernelClass_of_jointlyMeasurable hX hY hQ hx hy hI)
  have hF : ∀ᵐ ω ∂ν, ∀ n : ℕ,
      Set.InjOn (r (n+1) ω) {i | r (n+1) ω i ≠ 0} ∧
      Set.range (fun j => ((n+1 : ℕ) : ℝ) * θ n ω j) =
        reciprocalSpectralPoints (r (n+1) ω) ∩ spatialInterval (n+1) :=
    ae_all_iff.mpr fun n =>
      ae_finiteJacobiGreenSlots_chart_of_absolutelyContinuous (Nat.succ_pos n) (hLaw n) (hAc n) (hW n)
  let O : ReciprocalOperatorReference angleLaw := {
    Sample := Ω
    space := inferInstance
    standardBorel := inferInstance
    law := ν
    probability := inferInstance
    angles := angles
    finiteLaw := by
      intro N hN
      cases N with
      | zero => omega
      | succ n => exact hLaw n
    limitSlots := s
    finiteSlots := r
    limitMeasurable := hM
    limitSquare := Eventually.of_forall fun ω =>
      (hasSum_diracResolventSpectrum_intValue_sq (P ω) (hx ω) (hy ω) (hI ω)).summable
    finiteSquare := Eventually.of_forall (fun ω N => by
      cases N with
      | zero => simp [r]
      | succ n => exact finiteJacobiGreenSlots_summable_sq (γ n ω) (Nat.succ_pos n))
    limitSimple := hSimple.mono (fun ω hω => by
      intro i hi j hj hij
      apply Equiv.intEquivNatSumNat.injective
      exact (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).injOn_value_of_finrank_le_one
        (isCompactOperator_diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω))
        (diracResolventOperator_isSymmetric (P ω) (hx ω) (hy ω) (hI ω)) hω hi hj hij)
    finiteSimple := hF.mono (fun _ hω N hN => by
      cases N with
      | zero => omega
      | succ n => exact (hω n).1)
    chart := hF.mono (fun _ hω N hN => by
      cases N with
      | zero => omega
      | succ n => exact (hω n).2)
    squareComparison := hKernel.mono (fun ω hK => by
      have hT := tendsto_diracResolventSpectrum_intValue_sq_sub
        (P := fun n => jacobiGreenArrayPath θ w n ω)
        (fun n => measurable_finiteJacobiDiracPath_x (γ n ω) (n+1))
        (fun n => measurable_finiteJacobiDiracPath_y (γ n ω) (n+1))
        (hx ω) (hy ω)
        (fun n => integrable_finiteJacobiDiracPath_kernel_sq (γ n ω) (Nat.succ_pos n))
        (hI ω) hK
      change Tendsto (fun n : ℕ => ∑' k : ℤ, (r (n+1) ω k - s ω k)^2) atTop (𝓝 0) at hT
      exact (tendsto_add_atTop_iff_nat 1).mp hT) }
  exact ⟨O, rfl⟩

/-- The padded operator reference for exact labelled circular rows. -/
theorem exists_sineReciprocalOperatorReference_of_labelledDiracArrays
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β : ℝ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (θ : (n : ℕ) → Ω → Angles (n+1)) (w : (n : ℕ) → Ω → Fin (n+1) → ℝ)
    (hLaw : ∀ n, MeasurePreserving (θ n) ν (circularLaw β (n+1)))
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
    (hSimple : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω)).toLinearMap a) ≤ 1) :
    ∃ O : SineReciprocalOperatorReference β, O.law.map O.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue ∩
          Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  obtain ⟨O, hO⟩ := exists_reciprocalOperatorReference_of_labelledDiracArrays ν θ w hLaw
    (fun n => circularLaw_ac β (n+1)) hW P hX hY hQ hx hy hI hKernel hSimple
  exact ⟨O.toSine, hO⟩

end SineBetaMom

end
