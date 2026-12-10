module

public import SineBetaDLR.PeriodicElectricCompatibilityFieldProperties
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

open Filter Set InnerProductSpace
open scoped Topology Gradient ComplexConjugate

namespace SineBetaDLR

noncomputable section

private theorem hasFDerivAt_neg_log_norm_complex {f : ℂ → ℂ} {d z : ℂ}
    (h : HasDerivAt f d z) (hf : f z ≠ 0) :
    HasFDerivAt (fun w => -Real.log ‖f w‖) (innerSL ℝ (-conj (d / f z))) z := by
  let g : ℂ → ℂ := fun w => f w / f z
  have hg : HasDerivAt g (d / f z) z := h.div_const (f z)
  have hgZ : g z = 1 := div_self hf
  have hSlit : g z ∈ Complex.slitPlane := by rw [hgZ]; exact Complex.one_mem_slitPlane
  have hC : HasDerivAt (fun w => Complex.log (g w)) (d / f z) z := by
    simpa only [hgZ, div_one] using hg.clog hSlit
  have hR := (Complex.reCLM.hasFDerivAt.comp z hC.complexToReal_fderiv).neg.sub_const (Real.log ‖f z‖)
  have hLocal : ∀ᶠ w in 𝓝 z, g w ≠ 0 :=
    hg.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds (by rw [hgZ]; norm_num))
  have hEq : (fun w => -Real.log ‖f w‖) =ᶠ[𝓝 z]
      (fun w => -(Complex.log (g w)).re - Real.log ‖f z‖) := by
    filter_upwards [hLocal] with w hw
    have hw' : f w = g w * f z := by dsimp [g]; exact (div_mul_cancel₀ (f w) hf).symm
    rw [Complex.log_re, hw', norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hf)]
    ring
  have hD := hR.congr_of_eventuallyEq hEq
  convert hD using 1
  ext v
  simp only [innerSL_apply_apply, Complex.inner, map_neg, Complex.conj_conj, neg_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul]
  rw [mul_comm v]

/-- Off its periodic poles, the complex representation of one particle's
planar field is minus the conjugate of the scaled cotangent. -/
theorem periodicPlanarParticleGradient_complex (p u : ℝ) {X : Plane}
    (hX : periodicParticleSineFactor p u (planeToComplex X) ≠ 0) :
    planeToComplex (∇ (periodicPlanarParticlePotential p u) X) =
      -conj ((((Real.pi / p : ℝ) : ℂ)) *
        Complex.cot (((Real.pi / p : ℝ) : ℂ) * (planeToComplex X - (u : ℂ)))) := by
  let z := planeToComplex X
  let c := ((Real.pi / p : ℝ) : ℂ)
  let w := c * (z - (u : ℂ))
  let a := -conj (c * Complex.cot w)
  have hSin : Complex.sin w ≠ 0 := by
    intro hn
    apply hX
    change 2 * Complex.sin w = 0
    rw [hn, mul_zero]
  have hQuot : (2 * (Complex.cos w * c)) / periodicParticleSineFactor p u z = c * Complex.cot w := by
    change (2 * (Complex.cos w * c)) / (2 * Complex.sin w) = _
    rw [Complex.cot]
    field_simp [hSin]
  have hD := hasFDerivAt_neg_log_norm_complex (hasDerivAt_periodicParticleSineFactor p u z) hX
  change HasFDerivAt _ (innerSL ℝ (-conj ((2 * (Complex.cos w * c)) /
    periodicParticleSineFactor p u z))) z at hD
  rw [hQuot] at hD
  have hD' : HasFDerivAt (periodicPlanarParticlePotential p u)
      ((innerSL ℝ a).comp (planeToComplex : Plane →L[ℝ] ℂ)) X := by
    have h := hD.comp X planeToComplex.hasFDerivAt
    exact h
  change planeToComplex (∇ (periodicPlanarParticlePotential p u) X) = a
  have hGrad : ∇ (periodicPlanarParticlePotential p u) X = planeToComplex.symm a := by
    apply (toDual ℝ Plane).injective
    rw [toDual_gradient, hD'.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
    rw [← planeToComplex.inner_map_map (planeToComplex.symm a) v, planeToComplex.apply_symm_apply]
    rfl
  rw [hGrad, planeToComplex.apply_symm_apply]

end

end SineBetaDLR

end
