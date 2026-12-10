module

public import SineBetaTailTriviality.Dirichlet
public import SineBetaDLR.ConfigurationLaws
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem ofTuple_measure_eq_erase_add {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (Configuration.ofTuple x).measure =
      (∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac (x i) := by
  exact (Finset.sum_erase_add Finset.univ (fun j => Measure.dirac (x j)) (Finset.mem_univ i)).symm

/-- Removing one copy of a labelled particle and inserting a new one updates exactly that
label. This statement also counts coincident labels and exterior particles correctly. -/
theorem removeParticle_add_ofTuple_update {n : ℕ} (η : Configuration)
    (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    (removeParticle (η.add (Configuration.ofTuple x)) (x i)).add
      (Configuration.ofTuple (fun _ : Fin 1 => y)) =
      η.add (Configuration.ofTuple (Function.update x i y)) := by
  have hμ : (η.add (Configuration.ofTuple x)).measure =
      (η.measure + ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac (x i) := by
    change η.measure + (Configuration.ofTuple x).measure = _
    rw [ofTuple_measure_eq_erase_add, add_assoc]
  have hocc : 1 ≤ (η.add (Configuration.ofTuple x)).measure {x i} := by
    rw [hμ, Measure.add_apply]
    simp
  have hup : (Configuration.ofTuple (Function.update x i y)).measure =
      (∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)) + Measure.dirac y := by
    rw [ofTuple_measure_eq_erase_add, Function.update_self]
    apply congrArg (fun ν : Measure ℝ => ν + Measure.dirac y)
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  apply Configuration.ext_measure
  unfold removeParticle
  rw [dite_eq_left hocc]
  change ((η.add (Configuration.ofTuple x)).measure - Measure.dirac (x i)) +
    (Configuration.ofTuple (fun _ : Fin 1 => y)).measure =
      η.measure + (Configuration.ofTuple (Function.update x i y)).measure
  rw [hμ, Measure.add_sub_cancel, hup]
  simp only [Configuration.ofTuple, Fin.sum_univ_one]
  rw [add_assoc]

                                                                                             
theorem particleGradient_eq_sector_deriv {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) (i : Fin n) :
    particleGradient F (η.add (Configuration.ofTuple x)) (x i) =
      deriv (fun y => F (η.add (Configuration.ofTuple (Function.update x i y)))) (x i) := by
  unfold particleGradient
  congr 1
  funext y
  rw [removeParticle_add_ofTuple_update]

/-- The interior gradient energy is a finite part of the full particle counting energy. -/
theorem sector_gradient_energy_le {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) :
    (∑ i, ENNReal.ofReal (|deriv (fun y =>
      F (η.add (Configuration.ofTuple (Function.update x i y)))) (x i)| ^ 2)) ≤
      ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
        ∂(η.add (Configuration.ofTuple x)).measure := by
  simp_rw [← particleGradient_eq_sector_deriv]
  change _ ≤ ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
    ∂(η.measure + (Configuration.ofTuple x).measure)
  rw [lintegral_add_measure]
  change _ ≤ _ + ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
    ∂(∑ i, Measure.dirac (x i))
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
  exact le_add_self

/-- Differentiability in sector coordinates identifies the particle gradient with the
corresponding component of the Fréchet derivative. -/
theorem particleGradient_eq_sector_fderiv {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (x : Fin n → ℝ) (i : Fin n)
    (hF : DifferentiableAt ℝ (fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) x) :
    particleGradient F (η.add (Configuration.ofTuple x)) (x i) =
      fderiv ℝ (fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) x
        (Pi.single i 1) := by
  rw [particleGradient_eq_sector_deriv]
  have hu := hasDerivAt_update x i (x i)
  have hh := hF.hasFDerivAt.comp_hasDerivAt_of_eq (x i) hu (Function.update_eq_self i x).symm
  have hfun : ((fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) ∘
      Function.update x i) = (fun y => F (η.add (Configuration.ofTuple (Function.update x i y)))) := rfl
  rw [hfun] at hh
  exact hh.deriv

/-- Smooth local observables have the asserted coordinate derivative on every interior sector. -/
theorem particleGradient_eq_sector_fderiv_of_smoothLocal {n : ℕ}
    {F : Configuration → ℝ} (hF : SmoothLocal F) {s : ℝ} (hs : 0 < s)
    (η : Configuration) (hη : η ∈ Configuration.Inside (Ioo (-s) s)ᶜ)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Ioo (-s) s) (i : Fin n) :
    particleGradient F (η.add (Configuration.ofTuple x)) (x i) =
      fderiv ℝ (fun z : Fin n → ℝ => F (η.add (Configuration.ofTuple z))) x
        (Pi.single i 1) := by
  apply particleGradient_eq_sector_fderiv
  have hsector := hF.2.2 s hs η hη n
  have hset : {z : Fin n → ℝ | ∀ j, z j ∈ Ioo (-s) s} =
      Set.univ.pi (fun _ : Fin n => Ioo (-s) s) := by
    ext z
    simp
  rw [hset] at hsector
  exact (hsector.differentiableOn (by simp)).differentiableAt
    ((isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).mem_nhds (fun j _ => hx j))

/-- The pointwise counting bound also holds after averaging over any labelled-sector law. -/
theorem lintegral_sector_gradient_energy_le {n : ℕ} (F : Configuration → ℝ)
    (η : Configuration) (ν : Measure (Fin n → ℝ)) :
    (∫⁻ x, ∑ i, ENNReal.ofReal (|deriv (fun y =>
      F (η.add (Configuration.ofTuple (Function.update x i y)))) (x i)| ^ 2) ∂ν) ≤
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal (|particleGradient F (η.add (Configuration.ofTuple x)) u| ^ 2)
        ∂(η.add (Configuration.ofTuple x)).measure ∂ν :=
  lintegral_mono (sector_gradient_energy_le F η)

end SineBetaTailTriviality
end
