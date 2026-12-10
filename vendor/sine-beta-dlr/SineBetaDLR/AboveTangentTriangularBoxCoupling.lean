module

public import SineBetaDLR.AboveTangentTriangularConstruction
public import SineBetaDLR.AboveTangentTriangularDefect
public import SineBetaDLR.AboveTangentTriangularMeasures

@[expose] public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR

noncomputable section

/-- Above-tangent cost in an orthonormal coordinate system. -/
def coordinateTangentCost {n : ℕ} (W : (Fin n → ℝ) → ℝ)
    (dW : (Fin n → ℝ) → (Fin n → ℝ)) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  W p.2 - W p.1 - ∑ i, dW p.1 i * (p.2 i - p.1 i)

theorem continuous_coordinateTangentCost {n : ℕ} {W : (Fin n → ℝ) → ℝ}
    {dW : (Fin n → ℝ) → (Fin n → ℝ)} (hW : Continuous W) (hD : Continuous dW) :
    Continuous (coordinateTangentCost W dW) := by
  unfold coordinateTangentCost
  refine ((hW.comp continuous_snd).sub (hW.comp continuous_fst)).sub
    (continuous_finsetSum Finset.univ (fun i _ => ?_))
  exact (((continuous_apply i).comp hD).comp continuous_fst).mul
    (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst))

/-- The compact-box above-tangent inequality for the graph coupling of triangular rearrangement. -/
theorem exists_box_aboveTangent_coupling {n : ℕ} {a b : ℝ} (hab : a < b)
    {W : (Fin n → ℝ) → ℝ} {dW : (Fin n → ℝ) → (Fin n → ℝ)}
    (hW : Continuous W) (hD : Continuous dW)
    (hWd : ∀ x i, HasDerivAt (fun t => W (Function.update x i t)) (dW x i) (x i))
    (hCost₀ : ∀ p, 0 ≤ coordinateTangentCost W dW p)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    (hgMass : (∫ x, g x ∂transportBoxVolume n a b) = 1) :
    let m := transportBoxVolume n a b
    let f := fun x => Real.exp (-W x) / ∫ z, Real.exp (-W z) ∂m
    ∃ π : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)),
      (π.map Prod.fst).toMeasure = realDensityMeasure m f ∧
      (π.map Prod.snd).toMeasure = realDensityMeasure m g ∧
      (∫⁻ p, ENNReal.ofReal (coordinateTangentCost W dW p) ∂π.toMeasure) ≤
        klDiv (realDensityMeasure m g) (realDensityMeasure m f) := by
  let m := transportBoxVolume n a b
  let X := Fin n → ℝ
  let Z := ∫ z : X, Real.exp (-W z) ∂m
  let f := fun x : X => Real.exp (-W x) / Z
  have he : Continuous (fun x => Real.exp (-W x)) := Real.continuous_exp.comp hW.neg
  have hZ : 0 < Z := integral_transportBoxVolume_pos hab he.continuousOn
    (fun _ _ => Real.exp_pos _)
  have hf : Continuous f := he.div_const Z
  have hf₀ (x : X) : 0 < f x := div_pos (Real.exp_pos _) hZ
  have hfMass : (∫ x, f x ∂m) = 1 := by
    rw [show f = _ from rfl, integral_div]
    exact div_self hZ.ne'
  let F := fun (_ : PUnit.{1}) => f
  let G := fun (_ : PUnit.{1}) => g
  obtain ⟨T⟩ := nonempty_boxDensityTriangularTransport (X := PUnit.{1}) (f := F) (g := G) n hab
    (hf.comp continuous_snd) (hg.comp continuous_snd)
    (fun _ x => hf₀ x) (fun _ x => hg₀ x) (fun _ => hfMass.trans hgMass.symm)
  let t := T.toFun PUnit.unit
  let D := T.diagonal PUnit.unit
  have ht : Continuous t := T.continuous_toFun.uncurry_left _
  have hDg : Continuous D := T.continuous_diagonal.uncurry_left _
  let μ := realDensityMeasure m f
  let ν := realDensityMeasure m g
  let hfI := integrable_transportBoxVolume (a := a) (b := b) hf.continuousOn
  let hgI := integrable_transportBoxVolume (a := a) (b := b) hg.continuousOn
  have hfNonneg : ∀ᵐ x ∂m, 0 ≤ f x := ae_of_all _ fun x => (hf₀ x).le
  have hgNonneg : ∀ᵐ x ∂m, 0 ≤ g x := ae_of_all _ fun x => (hg₀ x).le
  have : IsProbabilityMeasure μ := realDensityMeasure_isProbability hfI hfNonneg hfMass
  have : IsProbabilityMeasure ν := realDensityMeasure_isProbability hgI hgNonneg hgMass
  let μP : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let A := fun x : X => (x, t x)
  have hA : Continuous A := continuous_id.prodMk ht
  let π := μP.map A
  have hfst : (π.map Prod.fst).toMeasure = μ := by
    change (μ.map A).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hA.measurable]
    exact Measure.map_id
  have hMap : μ.map t = ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro H
    rw [integral_map ht.measurable.aemeasurable H.continuous.aestronglyMeasurable,
      integral_realDensityMeasure hf.measurable.aemeasurable hfNonneg,
      integral_realDensityMeasure hg.measurable.aemeasurable hgNonneg]
    exact T.integral_transport PUnit.unit H H.continuous
  have hsnd : (π.map Prod.snd).toMeasure = ν := by
    change (μ.map A).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hA.measurable]
    exact hMap
  refine ⟨π, hfst, hsnd, ?_⟩
  let H := fun x : X => Real.log (g x / f x)
  have hH : Continuous H := (hg.div hf (fun x => (hf₀ x).ne')).log
    (fun x => (div_pos (hg₀ x) (hf₀ x)).ne')
  have hLogI : Integrable H ν :=
    (integrable_realDensityMeasure_iff hg.measurable.aemeasurable hgNonneg).mpr
      (integrable_transportBoxVolume (hH.mul hg).continuousOn)
  have hRatio : ν = realDensityMeasure μ (fun x => g x / f x) :=
    realDensityMeasure_ratio hf.measurable hg.measurable hf₀
  have hKL : klDiv ν μ = ENNReal.ofReal (∫ x, H x ∂ν) := by
    rw [hRatio] at hLogI ⊢
    have : IsProbabilityMeasure (realDensityMeasure μ (fun x => g x / f x)) := hRatio ▸ inferInstance
    exact klDiv_realDensityMeasure_eq (hg.measurable.div hf.measurable)
      (ae_of_all _ fun x => (div_pos (hg₀ x) (hf₀ x)).le) hLogI
  let dF := fun (x : X) (i : Fin n) => -dW x i * f x
  have hdF : Continuous dF := continuous_pi fun i => ((continuous_apply i).comp hD).neg.mul hf
  have hdFd (x : X) (i : Fin n) :
      HasDerivAt (fun z => f (Function.update x i z)) (dF x i) (x i) := by
    have h := ((hWd x i).neg.exp).div_const Z
    have h' : -dW x i * Real.exp (-W x) / Z = dF x i := mul_div_assoc _ _ _
    simp only [Pi.neg_apply, Function.update_eq_self] at h
    rw [mul_comm (Real.exp (-W x)) (-dW x i), h'] at h
    exact h
  let B := fun x : X =>
    ∑ i, (Real.log (D x i) * f x + (t x i - x i) * dF x i)
  have hB : ContinuousOn B (transportBox n a b) := by
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    have hd := (continuous_apply i).comp hDg
    have hh : ContinuousOn (fun x : X => Real.log (D x i)) (transportBox n a b) :=
      Real.continuousOn_log.comp hd.continuousOn
        (fun x hx => (T.diagonal_pos PUnit.unit x hx i).ne')
    exact (hh.mul hf.continuousOn).add
      (((((continuous_apply i).comp ht).sub (continuous_apply i)).mul
        ((continuous_apply i).comp hdF)).continuousOn)
  have hBneg : (∫ x, B x ∂m) ≤ 0 :=
    T.integral_log_defect_nonpos hab.le PUnit.unit hf hdF (fun x _ => (hf₀ x).le) hdFd
  let C := coordinateTangentCost W dW
  have hC : Continuous C := continuous_coordinateTangentCost hW hD
  have hWhole (x : X) (hx : x ∈ transportBox n a b) :
      C (A x) * f x = H (t x) * f x + B x := by
    have hz (y : X) : Real.log (f y) = -W y - Real.log Z := by
      rw [show f y = _ from rfl, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    have hJac := T.density_identity PUnit.unit x hx
    change g (t x) * (∏ i, D x i) = f x at hJac
    have hD₀ (i : Fin n) : 0 < D x i := T.diagonal_pos PUnit.unit x hx i
    have hProd : 0 < ∏ i, D x i := Finset.prod_pos fun i _ => hD₀ i
    have hJacLog := congrArg Real.log hJac
    rw [Real.log_mul (hg₀ _).ne' hProd.ne', Real.log_prod (fun i _ => (hD₀ i).ne')] at hJacLog
    have hdiff : W (t x) - W x = H (t x) + ∑ i, Real.log (D x i) := by
      change W (t x) - W x = Real.log (g (t x) / f (t x)) + ∑ i, Real.log (D x i)
      rw [Real.log_div (hg₀ _).ne' (hf₀ _).ne', hz (t x)]
      rw [hz x] at hJacLog
      linarith
    have hTerm (i : Fin n) : (t x i - x i) * dF x i = -(dW x i * (t x i - x i)) * f x := by
      dsimp only [dF]
      ring
    change (W (t x) - W x - ∑ i, dW x i * (t x i - x i)) * f x = H (t x) * f x + B x
    unfold B
    simp_rw [hTerm]
    rw [hdiff, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  have hCostI : Integrable C π.toMeasure := by
    change Integrable C (μ.map A)
    rw [integrable_map_measure hC.aestronglyMeasurable hA.measurable.aemeasurable]
    exact (integrable_realDensityMeasure_iff hf.measurable.aemeasurable hfNonneg).mpr
      (integrable_transportBoxVolume ((hC.comp hA).mul hf).continuousOn)
  change (∫⁻ p, ENNReal.ofReal (C p) ∂π.toMeasure) ≤ klDiv ν μ
  rw [← ofReal_integral_eq_lintegral_ofReal hCostI (ae_of_all _ hCost₀), hKL]
  apply ENNReal.ofReal_le_ofReal
  change (∫ p, C p ∂μ.map A) ≤ ∫ x, H x ∂ν
  rw [integral_map hA.measurable.aemeasurable hC.aestronglyMeasurable,
    integral_realDensityMeasure hf.measurable.aemeasurable hfNonneg,
    integral_realDensityMeasure hg.measurable.aemeasurable hgNonneg]
  calc
    _ = ∫ x, H (t x) * f x + B x ∂m :=
      integral_congr_ae ((ae_restrict_mem (measurableSet_transportBox n a b)).mono hWhole)
    _ = (∫ x, H (t x) * f x ∂m) + ∫ x, B x ∂m := by
      have h₁ : Integrable (fun x => H (t x) * f x) m :=
        integrable_transportBoxVolume ((hH.comp ht).mul hf).continuousOn
      exact integral_add h₁ (integrable_transportBoxVolume hB)
    _ ≤ ∫ x, H (t x) * f x ∂m := add_le_of_nonpos_right hBneg
    _ = _ := T.integral_transport PUnit.unit H hH

end

end SineBetaDLR

end
