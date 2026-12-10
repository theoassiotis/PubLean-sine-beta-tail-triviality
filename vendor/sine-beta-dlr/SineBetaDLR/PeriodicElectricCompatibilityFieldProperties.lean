module

public import SineBetaDLR.PeriodicElectricCompatibility
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology BigOperators Gradient

namespace SineBetaDLR

noncomputable section

theorem periodicPlanarParticleGradient_translate (p u : ℝ) (X : Plane) :
    ∇ (periodicPlanarParticlePotential p u) X =
      ∇ (periodicPlanarParticlePotential p 0) (X - onAxis u) := by
  have h : periodicPlanarParticlePotential p u =
      fun Y => periodicPlanarParticlePotential p 0 (Y + -onAxis u) := by
    funext Y
    simp [periodicPlanarParticlePotential, map_add, map_neg, sub_eq_add_neg]
  rw [h, gradient, fderiv_comp_add_right]
  rfl

/-- The labelled periodic field is jointly Borel in the row and spatial point. -/
theorem measurable_periodicPlanarField (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × Plane => periodicPlanarField p.1 p.2) := by
  have h0 : Measurable (∇ (periodicPlanarParticlePotential (N : ℝ) 0)) := by
    exact (toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have h (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × Plane =>
      ∇ (periodicPlanarParticlePotential (N : ℝ) (p.1 i)) p.2) := by
    rw [show (fun p : (Fin N → ℝ) × Plane =>
      ∇ (periodicPlanarParticlePotential (N : ℝ) (p.1 i)) p.2) =
      (fun p : (Fin N → ℝ) × Plane =>
        ∇ (periodicPlanarParticlePotential (N : ℝ) 0) (p.2 - onAxis (p.1 i))) from
      funext (fun p => periodicPlanarParticleGradient_translate (N : ℝ) (p.1 i) p.2)]
    exact h0.comp (measurable_snd.sub (continuous_onAxis.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)))
  exact (Finset.measurable_fun_sum _ (fun i _ => h i)).add
    (measurable_planarAxisBackgroundField.comp measurable_snd)

theorem measurable_periodicPlanarField_fixed {N : ℕ} (u : Fin N → ℝ) :
    Measurable (periodicPlanarField u) := by
  have h (i : Fin N) : Measurable (∇ (periodicPlanarParticlePotential (N : ℝ) (u i))) :=
    (toDual ℝ Plane).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hSum : Measurable (fun X : Plane => ∑ i, ∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X) :=
    Finset.measurable_fun_sum _ (fun i _ => h i)
  exact hSum.add measurable_planarAxisBackgroundField

/-- Translating every particle and the observation point by the same real
coordinate preserves the vector field. -/
theorem periodicPlanarField_translate {N : ℕ} (u : Fin N → ℝ) (t : ℝ) (X : Plane) :
    periodicPlanarField (fun i => u i + t) (X + onAxis t) = periodicPlanarField u X := by
  have hShift (x : ℝ) : X + onAxis t - onAxis (x + t) = X - onAxis x := by
    apply planeToComplex.injective
    simp only [map_sub, map_add, planeToComplex_onAxis, Complex.ofReal_add]
    ring
  have hBG : planarAxisBackgroundField (X + onAxis t) = planarAxisBackgroundField X := by
    unfold planarAxisBackgroundField
    simp [onAxis]
  unfold periodicPlanarField
  rw [hBG]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [periodicPlanarParticleGradient_translate (N : ℝ) (u i + t), hShift,
    ← periodicPlanarParticleGradient_translate (N : ℝ) (u i)]

/-- Independently changing the chosen representative of each particle in its
periodic orbit leaves the field fixed. -/
theorem periodicPlanarField_add_periods {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ)
    (k : Fin N → ℤ) (X : Plane) :
    periodicPlanarField (fun i => u i + (k i : ℝ) * N) X = periodicPlanarField u X := by
  unfold periodicPlanarField
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hAxis : onAxis (u i + (k i : ℝ) * N) = onAxis (u i) + k i • onAxis (N : ℝ) := by
    apply planeToComplex.injective
    simp only [map_add, map_zsmul, planeToComplex_onAxis, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, zsmul_eq_mul]
  have hSub : X - onAxis (u i + (k i : ℝ) * N) = X - onAxis (u i) - k i • onAxis (N : ℝ) := by
    rw [hAxis]
    abel
  rw [periodicPlanarParticleGradient_translate (N : ℝ) (u i + (k i : ℝ) * N),
    periodicPlanarParticleGradient_translate (N : ℝ) (u i), hSub]
  exact (periodicPlanarParticleGradient_periodic (Nat.cast_pos.mpr hN) 0).sub_zsmul_eq (k i)

@[simp] theorem planeToComplex_im (X : Plane) : (planeToComplex X).im = X 1 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [Complex.mul_im]

private theorem innerSL_planeVerticalVector :
    innerSL ℝ planeVerticalVector = EuclideanSpace.proj (1 : Fin 2) := by
  ext X
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, planeVerticalVector]

private theorem hasFDerivAt_planarAxisBackgroundPotential {X : Plane} (hX : X 1 ≠ 0) :
    HasFDerivAt (fun Y : Plane => Real.pi * |Y 1|)
      (innerSL ℝ (planarAxisBackgroundField X)) X := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hcont : Continuous (fun Y : Plane => Y 1) := L.continuous
  have hL : HasFDerivAt (fun Y : Plane => Y 1) L X := L.hasFDerivAt
  rcases lt_or_gt_of_ne hX with hx | hx
  · rw [planarAxisBackgroundField, ite_eq_right hx.not_gt, map_smul, innerSL_planeVerticalVector]
    apply (hL.const_mul (-Real.pi)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hx] with Y hY
    rw [abs_of_neg hY]
    ring
  · rw [planarAxisBackgroundField, ite_eq_left hx, map_smul, innerSL_planeVerticalVector]
    apply (hL.const_mul Real.pi).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hx] with Y hY
    rw [abs_of_pos hY]

/-- Off the particle axis the periodic field is the ordinary gradient of the
neutral cylinder potential. -/
theorem periodicPlanarField_eq_gradient_of_ne_axis {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ)
    {X : Plane} (hX : X 1 ≠ 0) :
    periodicPlanarField u X = ∇ (fun Y => periodicElectricPotential u (planeToComplex Y)) X := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD (i : Fin N) : DifferentiableAt ℝ (periodicPlanarParticlePotential (N : ℝ) (u i)) X := by
    have hne : periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp (u i) _).mp hz
      apply hX
      simpa only [planeToComplex_im, Complex.ofReal_im] using congrArg Complex.im hk
    have h := harmonicAt_comp_planeToComplex
      (((analyticAt_periodicParticleSineFactor (N : ℝ) (u i) _).harmonicAt_log_norm hne).neg)
    exact h.1.differentiableAt two_ne_zero
  have hParticles := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hD i).hasFDerivAt)
  have hGrad := hParticles.add (hasFDerivAt_planarAxisBackgroundPotential hX)
  have hEq : (fun Y => periodicElectricPotential u (planeToComplex Y)) =
      (∑ i, periodicPlanarParticlePotential (N : ℝ) (u i)) + (fun Y : Plane => Real.pi * |Y 1|) := by
    funext Y
    simp only [Pi.add_apply, Finset.sum_apply, periodicElectricPotential, periodicPlanarParticlePotential,
      planeToComplex_im]
  apply (toDual ℝ Plane).injective
  rw [toDual_gradient, hEq, hGrad.fderiv]
  simp only [periodicPlanarField, map_add, map_sum, toDual_gradient]
  rfl


theorem ae_periodicPlanarField_eq_gradient {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    periodicPlanarField u =ᵐ[volume] ∇ (fun Y => periodicElectricPotential u (planeToComplex Y)) :=
  ae_plane_coordinate_one_ne_zero.mono (fun _ hX => periodicPlanarField_eq_gradient_of_ne_axis hN u hX)

end

end SineBetaDLR

end
