module

public import SineBetaDLR.AboveTangentTriangularCoordinate
public import SineBetaDLR.CompactDomainTransport
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section

open Filter MeasureTheory Set InformationTheory WithLp
open scoped ENNReal BigOperators Topology RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

private theorem klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : ProbabilityMeasure X) :
    klDiv (μ.map e).toMeasure (ν.map e).toMeasure = klDiv μ.toMeasure ν.toMeasure := by
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  have h := klDiv_map_le (μ.map e).toMeasure (ν.map e).toMeasure e.symm.measurable
  have hId : (e.symm : Y → X) ∘ e = id := funext e.symm_apply_apply
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map e.symm.measurable e.measurable,
    hId, Measure.map_id] using h

private theorem probabilityMeasure_map_symm_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : ProbabilityMeasure X) : (μ.map e).map e.symm = μ := by
  apply Subtype.ext
  change (μ.toMeasure.map e).map e.symm = μ.toMeasure
  rw [Measure.map_map e.symm.measurable e.measurable]
  exact (show (e.symm : Y → X) ∘ e = id from funext e.symm_apply_apply) ▸ Measure.map_id

private theorem orthonormal_repr_update {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    b.repr.symm (toLp 2 (Function.update x i s)) =
      b.repr.symm (toLp 2 x) + (s - x i) • b i := by
  let j := b.toBasis.equivFun.symm
  have hj (y : Fin d → ℝ) : j y = b.repr.symm (toLp 2 y) := by
    rw [show j = b.toBasis.equivFun.symm from rfl, b.coe_toBasis_repr]
    rfl
  have hU : Function.update x i s = x + (s - x i) • (Pi.single i 1 : Fin d → ℝ) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [Function.update_self]
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [← hj, ← hj, hU, map_add, map_smul]
  rw [show j (Pi.single i 1) = b i from Basis.equivFun_symm_single b.toBasis i]

/-- The finite-dimensional above-tangent bound follows from triangular rearrangement.
The stronger exact bound also implies the approximate coupling form. -/
theorem finitePotentialAboveTangent_of_triangular
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] :
    FinitePotentialAboveTangent E := by
  intro W hConvex hW hMoment μ ρ hμ hKL δ hδ
  let d := Module.finrank ℝ E
  let X := Fin d → ℝ
  let b := stdOrthonormalBasis ℝ E
  let u : E ≃ₜ X := b.repr.toHomeomorph.trans (PiLp.homeomorph 2 (fun _ : Fin d => ℝ))
  let e : E ≃ᵐ X := u.toMeasurableEquiv
  have he : MeasurePreserving e (volume : Measure E) (volume : Measure X) :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_repr
  have heC : Continuous e.symm := u.symm.continuous
  let w := fun x : X => W (e.symm x)
  let dw := fun (x : X) (i : Fin d) => ⟪gradient W (e.symm x), b i⟫
  have hw : Continuous w := hW.continuous.comp heC
  have hG : Continuous (gradient W) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hW.continuous_fderiv (by norm_num))
  have hD : Continuous dw := continuous_pi fun i => (hG.comp heC).inner continuous_const
  have hDiff (x : E) : DifferentiableAt ℝ W x := hW.differentiable (by norm_num) x
  have hDderiv (x : X) (i : Fin d) :
      HasDerivAt (fun t => w (Function.update x i t)) (dw x i) (x i) := by
    have hU (t : ℝ) : e.symm (Function.update x i t) = e.symm x + (t - x i) • b i :=
      orthonormal_repr_update b x i t
    have hLine : HasDerivAt (fun t => e.symm x + (t - x i) • b i) (b i) (x i) := by
      simpa only [id_eq, one_smul] using
        ((((hasDerivAt_id (x i)).sub_const (x i)).smul_const (b i)).const_add (e.symm x))
    have hd := (hDiff (e.symm x)).hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (x i) hLine (by simp)
    simp_rw [w, hU]
    change HasDerivAt (W ∘ fun t => e.symm x + (t - x i) • b i) (dw x i) (x i)
    simpa only [dw, InnerProductSpace.toDual_apply_apply] using hd
  have hCoord (x : E) (i : Fin d) : e x i = ⟪b i, x⟫ := b.repr_apply_apply _ _
  let J := fun p : X × X => (e.symm p.1, e.symm p.2)
  have hCostEq (p : X × X) :
      coordinateTangentCost w dw p = aboveTangentCost W (J p) := by
    have hcoord (i : Fin d) : ⟪b i, e.symm p.2 - e.symm p.1⟫ = p.2 i - p.1 i := by
      rw [inner_sub_right, ← hCoord, ← hCoord, e.apply_symm_apply, e.apply_symm_apply]
    change W (e.symm p.2) - W (e.symm p.1) -
      (∑ i, ⟪gradient W (e.symm p.1), b i⟫ * (p.2 i - p.1 i)) =
        W (e.symm p.2) - W (e.symm p.1) -
          ⟪gradient W (e.symm p.1), e.symm p.2 - e.symm p.1⟫
    simp_rw [← hcoord]
    rw [b.sum_inner_mul_inner]
  have hC₀ (p : X × X) : 0 ≤ coordinateTangentCost w dw p := by
    rw [hCostEq]
    exact aboveTangentCost_nonneg hConvex (mem_univ _) (mem_univ _) (hDiff _)
  have hE : Integrable (fun x => Real.exp (-W x)) volume :=
    hMoment.mono' ((Real.continuous_exp.comp hW.continuous.neg).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact le_mul_of_one_le_left (Real.exp_nonneg _)
          (by linarith only [sq_nonneg ‖x‖, sq_nonneg ‖gradient W x‖]))
  have heI : Integrable (fun x => Real.exp (-w x)) volume :=
    he.symm.integrable_comp_of_integrable hE
  let μ' := μ.map e
  let ρ' := ρ.map e
  have hμ' : μ'.toMeasure = realDensityMeasure volume
      (normalizedRealDensity volume (fun x => Real.exp (-w x))) := by
    change μ.toMeasure.map e = _
    rw [hμ]
    let f := normalizedRealDensity volume (fun x => Real.exp (-W x))
    have hf : Continuous f := (Real.continuous_exp.comp hW.continuous.neg).div_const _
    change (realDensityMeasure volume f).map e = _
    rw [map_realDensityMeasure_of_measurableEquiv e he hf.measurable]
    have hNorm : (∫ x, Real.exp (-w x)) = ∫ x, Real.exp (-W x) :=
      he.symm.integral_comp' (fun x => Real.exp (-W x))
    congr 1
    funext x
    change Real.exp (-w x) / (∫ x, Real.exp (-W x)) =
      Real.exp (-w x) / (∫ x, Real.exp (-w x))
    rw [hNorm]
  have hKL' : klDiv ρ'.toMeasure μ'.toMeasure = klDiv ρ.toMeasure μ.toMeasure :=
    klDiv_map_measurableEquiv e ρ μ
  obtain ⟨π', hfst', hsnd', hcost⟩ := exists_coordinate_aboveTangent_coupling hw hD hDderiv hC₀
    heI μ' ρ' hμ' (hKL' ▸ hKL)
  let π := π'.map J
  have hJ : Continuous J := (heC.comp continuous_fst).prodMk (heC.comp continuous_snd)
  have hF : π.map Prod.fst = μ := by
    apply Subtype.ext
    change (π'.toMeasure.map J).map Prod.fst = μ.toMeasure
    rw [Measure.map_map measurable_fst hJ.measurable,
      show Prod.fst ∘ J = e.symm ∘ Prod.fst from rfl,
      ← Measure.map_map e.symm.measurable measurable_fst]
    change ((π'.map Prod.fst).map e.symm).toMeasure = μ.toMeasure
    rw [hfst', probabilityMeasure_map_symm_map]
  have hS : π.map Prod.snd = ρ := by
    apply Subtype.ext
    change (π'.toMeasure.map J).map Prod.snd = ρ.toMeasure
    rw [Measure.map_map measurable_snd hJ.measurable,
      show Prod.snd ∘ J = e.symm ∘ Prod.snd from rfl,
      ← Measure.map_map e.symm.measurable measurable_snd]
    change ((π'.map Prod.snd).map e.symm).toMeasure = ρ.toMeasure
    rw [hsnd', probabilityMeasure_map_symm_map]
  have hC : Continuous (aboveTangentCost W) := by
    unfold aboveTangentCost
    exact ((hW.continuous.comp continuous_snd).sub (hW.continuous.comp continuous_fst)).sub
      ((hG.comp continuous_fst).inner (continuous_snd.sub continuous_fst))
  refine ⟨π, hF, hS, ?_⟩
  change (∫⁻ p, ENNReal.ofReal (aboveTangentCost W p) ∂π'.toMeasure.map J) ≤ _
  rw [lintegral_map hC.measurable.ennreal_ofReal hJ.measurable]
  simp_rw [← hCostEq]
  apply hcost.trans
  rw [hKL']
  calc
    _ = ENNReal.ofReal (klDiv ρ.toMeasure μ.toMeasure).toReal :=
      (ENNReal.ofReal_toReal hKL).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hδ.le)

end

end SineBetaDLR

end
