module

public import CollisionNoncollision.ProjectiveKernelStandardBorel
public import CollisionNoncollision.Configuration
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Measurable projective extension of probability kernels. Cylinder
evaluations establish measurability in the initial state. No trajectory
regularity or support on a regular-path subtype is asserted. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

section General

variable {A ι E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]

/-- Pointwise finite-marginal consistency; all finite subsets are retained,
including the empty marginal. -/
def IsProjectiveKernelFamily (K : (I : Finset ι) → Kernel A (I → E)) : Prop :=
  ∀ x : A, IsProjectiveMeasureFamily (α := fun _ : ι => E) (fun I => K I x)

variable (K : (I : Finset ι) → Kernel A (I → E)) [∀ I, IsMarkovKernel (K I)]
    (hK : IsProjectiveKernelFamily K)

def projectiveKernelMeasure (x : A) : Measure (ι → E) :=
  (ProjectiveKernel.exists_standardBorel_projectiveLimit (fun I => K I x) (hK x)).choose

theorem projectiveKernelMeasure_spec (x : A) :
    IsProbabilityMeasure (projectiveKernelMeasure K hK x) ∧
      IsProjectiveLimit (projectiveKernelMeasure K hK x) (fun I => K I x) :=
  (ProjectiveKernel.exists_standardBorel_projectiveLimit (fun I => K I x) (hK x)).choose_spec

instance projectiveKernelMeasure_probability (x : A) :
    IsProbabilityMeasure (projectiveKernelMeasure K hK x) :=
  (projectiveKernelMeasure_spec K hK x).1

theorem measurable_projectiveKernelMeasure : Measurable (projectiveKernelMeasure K hK) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have he : (fun x => projectiveKernelMeasure K hK x (cylinder I S)) = fun x => K I x S :=
    funext fun x => (projectiveKernelMeasure_spec K hK x).2.measure_cylinder I hS
  rw [he]
  exact (K I).measurable_coe hS

/-- The probability kernel on the full coordinate space supplied by a
consistent family of finite-dimensional probability kernels. -/
def projectiveKernel : Kernel A (ι → E) where
  toFun := projectiveKernelMeasure K hK
  measurable' := measurable_projectiveKernelMeasure K hK

instance projectiveKernel_markov : IsMarkovKernel (projectiveKernel K hK) where
  isProbabilityMeasure x := projectiveKernelMeasure_probability K hK x

/-- Every finite marginal agrees exactly, for every starting state. -/
theorem projectiveKernel_isProjectiveLimit (x : A) :
    IsProjectiveLimit (projectiveKernel K hK x) (fun I => K I x) :=
  (projectiveKernelMeasure_spec K hK x).2

theorem projectiveKernel_map_restrict (x : A) (I : Finset ι) :
    (projectiveKernel K hK x).map I.restrict = K I x :=
  projectiveKernel_isProjectiveLimit K hK x I

/-- Kernel uniqueness follows pointwise from finite-marginal uniqueness. -/
theorem projectiveKernel_unique (L : Kernel A (ι → E))
    (hL : ∀ x, IsProjectiveLimit (L x) (fun I => K I x)) : L = projectiveKernel K hK := by
  ext x s hs
  exact congrArg (fun m : Measure (ι → E) => m s)
    ((hL x).unique (projectiveKernel_isProjectiveLimit K hK x))

/-- Existence in a bundled form suitable for finite-dimensional Markov laws. -/
theorem exists_projectiveKernel (hK : IsProjectiveKernelFamily K) :
    ∃ L : Kernel A (ι → E), IsMarkovKernel L ∧
      ∀ x, IsProjectiveLimit (L x) (fun I => K I x) :=
  ⟨projectiveKernel K hK, inferInstance, projectiveKernel_isProjectiveLimit K hK⟩

end General

/-- The rational-time configuration skeleton, measurable in its start. -/
theorem exists_rational_configuration_projectiveKernel
    (K : (I : Finset ℚ) → Kernel Configuration (I → Configuration))
    [∀ I, IsMarkovKernel (K I)] (hK : IsProjectiveKernelFamily K) :
    ∃ L : Kernel Configuration (ℚ → Configuration), IsMarkovKernel L ∧
      ∀ θ I, (L θ).map I.restrict = K I θ := by
  obtain ⟨L, hL, hLim⟩ := exists_projectiveKernel K hK
  exact ⟨L, hL, fun θ I => hLim θ I⟩

end
end CollisionNoncollision
