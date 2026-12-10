module

public import SineBetaMom.CompactSpectrumStabilityDirac
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory
open scoped Topology Matrix.Norms.Frobenius

namespace SineBetaMom

private theorem measurable_continuous_subtype_comp
    {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : X → Prop} {f : Subtype p → Y} {g : Ω → X}
    (hf : Continuous f) (hg : @Measurable Ω X _ (borel X) g) (hp : ∀ ω, p (g ω)) :
    Measurable (fun ω => f ⟨g ω, hp ω⟩) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact hf.measurable.comp (hg.subtype_mk (h := hp))

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]

/-- Each fixed slot of the signed spectrum is 1-Lipschitz as a function of
the symmetric kernel in its L² norm. -/
theorem lipschitzWith_realL2KernelSpectrum_value (i : ℕ ⊕ ℕ) :
    LipschitzWith 1 (fun K : {K : Lp ℝ 2 (μ.prod μ) // (realL2KernelOperator K).IsSymmetric} =>
      (realL2KernelSpectrum K.val K.property).value i) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs]
  exact ((realL2KernelSpectrum K.val K.property).abs_sub_le_operatorNorm
    (realL2KernelSpectrum L.val L.property) K.property L.property i).trans
    (norm_realL2KernelOperator_sub_le K.val L.val)

/-- A Borel-measurable random kernel has measurable signed reciprocal slots. -/
theorem measurable_realL2KernelSpectrum_value {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → Lp ℝ 2 (μ.prod μ)}
    (hK : @Measurable Ω _ _ (borel _) K)
    (hSym : ∀ ω, (realL2KernelOperator (K ω)).IsSymmetric) (i : ℕ ⊕ ℕ) :
    Measurable (fun ω => (realL2KernelSpectrum (K ω) (hSym ω)).value i) := by
  exact measurable_continuous_subtype_comp
    (lipschitzWith_realL2KernelSpectrum_value (μ := μ) i).continuous hK hSym

end Kernel

/-- The normalized product evaluation is jointly measurable in the sample
and complex parameter whenever its real slots and trace are measurable. -/
theorem measurable_uncurry_normalizedReciprocalSecular
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {r : Ω → ι → ℝ} {γ : Ω → ℝ}
    (hr : ∀ i, Measurable (fun ω => r ω i)) (hγ : Measurable γ) :
    Measurable (Function.uncurry fun ω => normalizedReciprocalSecular (r ω) (γ ω)) := by
  unfold Function.uncurry normalizedReciprocalSecular
  have hTrace : Measurable (fun p : Ω × ℂ => (γ p.1 : ℂ)) :=
    (Complex.measurable_ofReal.comp hγ).comp measurable_fst
  refine (Complex.continuous_exp.measurable.comp (hTrace.neg.mul measurable_snd)).mul
    (Measurable.tprod fun i => ?_)
  have hSlot : Measurable (fun p : Ω × ℂ => (r p.1 i : ℂ)) :=
    (Complex.measurable_ofReal.comp (hr i)).comp measurable_fst
  have hArg := measurable_snd.mul hSlot
  unfold reciprocalGenusOneFactor
  exact (measurable_const.sub hArg).mul (Complex.continuous_exp.measurable.comp hArg)

/-- The normalized entire function as a continuous map, with the
compact-open topology used for the random secular law. -/
noncomputable def normalizedReciprocalSecularContinuous {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (γ : ℝ) : C(ℂ, ℂ) :=
  ⟨normalizedReciprocalSecular r γ, (differentiable_normalizedReciprocalSecular r hr γ).continuous⟩

theorem measurable_normalizedReciprocalSecularContinuous
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {r : Ω → ι → ℝ} {γ : Ω → ℝ}
    (hr : ∀ i, Measurable (fun ω => r ω i)) (hγ : Measurable γ)
    (hSquare : ∀ ω, Summable (fun i => (r ω i)^2)) :
    Measurable (fun ω => normalizedReciprocalSecularContinuous (hSquare ω) (γ ω)) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  change Measurable (fun ω => normalizedReciprocalSecular (r ω) (γ ω) z)
  exact (measurable_uncurry_normalizedReciprocalSecular hr hγ).comp
    (measurable_id.prodMk (measurable_const (a := z)))

end SineBetaMom

end
