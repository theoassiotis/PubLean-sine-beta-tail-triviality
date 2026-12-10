module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

/-- Take the product of a family of probability kernels with a common
base point. Finite measurable rectangles determine the measurability of
the resulting kernel. -/
noncomputable def productObservationKernel {A ι : Type*} {W : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (W i)]
    (κ : (i : ι) → Kernel A (W i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel A ((i : ι) → W i) where
  toFun a := Measure.infinitePi (fun i => κ i a)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    rintro _ ⟨I,U,hU,rfl⟩
    have hSet (i : ι) : MeasurableSet (U i) := (mem_univ_pi.mp hU) i
    simp_rw [Measure.infinitePi_pi _ (fun i _ => hSet i)]
    exact I.measurable_prod (fun i _ => (κ i).measurable_coe (hSet i))

instance isMarkovKernel_productObservationKernel {A ι : Type*} {W : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (W i)]
    (κ : (i : ι) → Kernel A (W i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (productObservationKernel κ) :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun i => κ i a)))⟩

theorem map_eval_productObservationKernel {A ι : Type*} {W : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (W i)]
    (κ : (i : ι) → Kernel A (W i)) [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (productObservationKernel κ).map (fun z => z i) = κ i := by
  apply Kernel.ext
  intro a
  rw [Kernel.map_apply _ (measurable_pi_apply i)]
  exact Measure.infinitePi_map_eval (fun j => κ j a) i

end SineBetaMom

end
