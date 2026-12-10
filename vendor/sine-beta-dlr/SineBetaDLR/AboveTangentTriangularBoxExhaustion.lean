module

public import SineBetaDLR.AboveTangentTriangularBoxCoupling
public import SineBetaDLR.AboveTangentCouplingLimit

@[expose] public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR

noncomputable section

private def boxRadius (j : ℕ) : ℝ := j + 1

private theorem boxRadius_pos (j : ℕ) : 0 < boxRadius j := by unfold boxRadius; positivity

private def expandingTransportBox (n j : ℕ) : Set (Fin n → ℝ) :=
  transportBox n (-boxRadius j) (boxRadius j)

private theorem expandingTransportBox_monotone (n : ℕ) : Monotone (expandingTransportBox n) := by
  intro j k hjk x hx
  have hR : boxRadius j ≤ boxRadius k := add_le_add (Nat.cast_le.mpr hjk) le_rfl
  exact mem_transportBox.mpr fun i =>
    ⟨(neg_le_neg hR).trans ((mem_transportBox.mp hx i).1), ((mem_transportBox.mp hx i).2).trans hR⟩

private theorem iUnion_expandingTransportBox (n : ℕ) :
    (⋃ j, expandingTransportBox n j) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := exists_nat_gt (∑ i, |x i|)
  refine mem_iUnion.mpr ⟨j, mem_transportBox.mpr (fun i => ?_)⟩
  apply abs_le.mp
  calc
    |x i| ≤ ∑ i, |x i| := Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)
    _ ≤ boxRadius j := hj.le.trans (le_add_of_nonneg_right zero_le_one)

private theorem tendsto_integral_expandingTransportBox {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun j => ∫ x in expandingTransportBox n j, f x) atTop (𝓝 (∫ x, f x)) := by
  have hI : IntegrableOn f (⋃ j, expandingTransportBox n j) volume := hf.integrableOn
  have h := tendsto_setIntegral_of_monotone
    (fun j => measurableSet_transportBox n (-boxRadius j) (boxRadius j))
    (expandingTransportBox_monotone n) hI
  change Tendsto (fun j => ∫ x in expandingTransportBox n j, f x) atTop
    (𝓝 (∫ x in ⋃ j, expandingTransportBox n j, f x)) at h
  simpa only [iUnion_expandingTransportBox, setIntegral_univ] using h

private theorem integral_expandingTransportBox_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (j : ℕ) :
    0 < ∫ x in expandingTransportBox n j, f x := by
  have hR := boxRadius_pos j
  exact integral_transportBoxVolume_pos (lt_trans (neg_neg_of_pos hR) hR) hf.continuousOn
    (fun x _ => hf₀ x)

theorem integral_positive_continuous_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hfI : Integrable f volume) :
    0 < ∫ x, f x := (integral_expandingTransportBox_pos hf hf₀ 0).trans_le
      (setIntegral_le_integral hfI (ae_of_all _ fun x => (hf₀ x).le))

/-- Normalizing a positive integrable density, on the whole space or on a compact set. -/
def normalizedRealDensity {X : Type*} [MeasurableSpace X]
    (m : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  f x / ∫ y, f y ∂m

theorem integral_normalizedRealDensity {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → ℝ} (hM : (∫ x, f x ∂m) ≠ 0) :
    (∫ x, normalizedRealDensity m f x ∂m) = 1 := by
  change (∫ x, f x / (∫ y, f y ∂m) ∂m) = 1
  rw [integral_div, div_self hM]

private def positiveNormalizedDensityLaw {X : Type*} [MeasurableSpace X]
    (m : Measure X) (f : X → ℝ) (hfI : Integrable f m)
    (hf₀ : ∀ x, 0 < f x) (hM : 0 < ∫ x, f x ∂m) : ProbabilityMeasure X :=
  ⟨realDensityMeasure m (normalizedRealDensity m f),
    realDensityMeasure_isProbability (hfI.div_const _)
      (ae_of_all _ fun x => (div_pos (hf₀ x) hM).le) (integral_normalizedRealDensity hM.ne')⟩

private def transportBoxDensityLaw {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (j : ℕ) : ProbabilityMeasure (Fin n → ℝ) :=
  positiveNormalizedDensityLaw (volume.restrict (expandingTransportBox n j)) f
    (integrable_transportBoxVolume hf.continuousOn) hf₀ (integral_expandingTransportBox_pos hf hf₀ j)

private theorem tendsto_transportBoxDensityLaw {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hfI : Integrable f volume) :
    Tendsto (transportBoxDensityLaw f hf hf₀) atTop
      (𝓝 (positiveNormalizedDensityLaw volume f hfI hf₀ (integral_positive_continuous_pos hf hf₀ hfI))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro H
  have hH : Integrable (fun x => H x * f x) volume :=
    hfI.bdd_mul H.continuous.aestronglyMeasurable (ae_of_all _ H.norm_coe_le_norm)
  have hT := (tendsto_integral_expandingTransportBox hH).div
    (tendsto_integral_expandingTransportBox hfI) (integral_positive_continuous_pos hf hf₀ hfI).ne'
  have hFormula (m : Measure (Fin n → ℝ)) (hM : 0 < ∫ x, f x ∂m) :
      (∫ x, H x ∂realDensityMeasure m (normalizedRealDensity m f)) =
        (∫ x, H x * f x ∂m) / ∫ x, f x ∂m := by
    have hfM : Continuous (normalizedRealDensity m f) := hf.div_const _
    rw [integral_realDensityMeasure hfM.measurable.aemeasurable
      (ae_of_all _ fun x => (div_pos (hf₀ x) hM).le)]
    simp only [normalizedRealDensity, ← mul_div_assoc, integral_div]
  change Tendsto (fun j => ∫ x, H x
      ∂realDensityMeasure (volume.restrict (expandingTransportBox n j))
        (normalizedRealDensity (volume.restrict (expandingTransportBox n j)) f)) atTop
    (𝓝 (∫ x, H x ∂realDensityMeasure volume (normalizedRealDensity volume f)))
  simp_rw [hFormula _ (integral_expandingTransportBox_pos hf hf₀ _),
    hFormula volume (integral_positive_continuous_pos hf hf₀ hfI)]
  exact hT

private theorem klDiv_normalizedDensity_eq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 < f x) (hg₀ : ∀ x, 0 < g x)
    (hfI : Integrable f m) (hgI : Integrable g m)
    (hF : 0 < ∫ x, f x ∂m) (hG : 0 < ∫ x, g x ∂m)
    (hLog : Integrable (fun x => Real.log (g x / f x) * g x) m) :
    klDiv (realDensityMeasure m (normalizedRealDensity m g))
        (realDensityMeasure m (normalizedRealDensity m f)) =
      ENNReal.ofReal ((∫ x, Real.log (g x / f x) * g x ∂m) / (∫ x, g x ∂m)
        + Real.log ((∫ x, f x ∂m) / ∫ x, g x ∂m)) := by
  let F := ∫ x, f x ∂m
  let G := ∫ x, g x ∂m
  let f' := normalizedRealDensity m f
  let g' := normalizedRealDensity m g
  let μ := realDensityMeasure m f'
  let ν := realDensityMeasure m g'
  have hf'p (x : X) : 0 < f' x := div_pos (hf₀ x) hF
  have hg'p (x : X) : 0 < g' x := div_pos (hg₀ x) hG
  have hf'm : Measurable f' := hf.div_const _
  have hg'm : Measurable g' := hg.div_const _
  have hg'I : Integrable g' m := hgI.div_const _
  have hg'Mass : (∫ x, g' x ∂m) = 1 := integral_normalizedRealDensity hG.ne'
  have : IsProbabilityMeasure μ :=
    (positiveNormalizedDensityLaw m f hfI hf₀ hF).prop
  have : IsProbabilityMeasure ν :=
    (positiveNormalizedDensityLaw m g hgI hg₀ hG).prop
  let r := fun x => g' x / f' x
  let L := fun x => Real.log (g x / f x)
  let K := Real.log (F / G)
  have hrm : Measurable r := hg'm.div hf'm
  have hrp (x : X) : 0 < r x := div_pos (hg'p x) (hf'p x)
  have hrEq : ν = realDensityMeasure μ r := realDensityMeasure_ratio hf'm hg'm hf'p
  have hL (x : X) : Real.log (r x) = L x + K := by
    have hEq : r x = (g x / f x) * (F / G) := by
      change g x / G / (f x / F) = _
      field_simp [(hf₀ x).ne', hF.ne', hG.ne']
    rw [hEq, Real.log_mul (div_pos (hg₀ x) (hf₀ x)).ne' (div_pos hF hG).ne']
  have hTerm (x : X) : Real.log (r x) * g' x = (L x * g x) / G + K * g' x := by
    rw [hL, add_mul]
    exact congrArg (fun z => z + K * g' x) (mul_div_assoc _ _ _).symm
  have hOne : Integrable (fun x => (L x * g x) / G) m := hLog.div_const _
  have hTwo : Integrable (fun x => K * g' x) m := hg'I.const_mul _
  have hLogI : Integrable (fun x => Real.log (r x)) ν :=
    (integrable_realDensityMeasure_iff hg'm.aemeasurable (ae_of_all _ fun x => (hg'p x).le)).mpr
      ((hOne.add hTwo).congr (ae_of_all _ fun x => (hTerm x).symm))
  have hEntropy : klDiv ν μ = ENNReal.ofReal (∫ x, Real.log (r x) ∂ν) := by
    rw [hrEq] at hLogI ⊢
    have : IsProbabilityMeasure (realDensityMeasure μ r) := hrEq ▸ inferInstance
    exact klDiv_realDensityMeasure_eq hrm (ae_of_all _ fun x => (hrp x).le) hLogI
  change klDiv ν μ = ENNReal.ofReal ((∫ x, L x * g x ∂m) / G + K)
  rw [hEntropy, integral_realDensityMeasure hg'm.aemeasurable
    (ae_of_all _ fun x => (hg'p x).le)]
  simp_rw [hTerm]
  rw [integral_add hOne hTwo, integral_div, integral_const_mul, hg'Mass, mul_one]

private theorem tendsto_klDiv_transportBoxDensityLaw {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 < f x) (hg₀ : ∀ x, 0 < g x) (hfI : Integrable f volume)
    (hgI : Integrable g volume) (hLog : Integrable (fun x => Real.log (g x / f x) * g x) volume) :
    Tendsto (fun j => klDiv (transportBoxDensityLaw g hg hg₀ j).toMeasure
      (transportBoxDensityLaw f hf hf₀ j).toMeasure) atTop
      (𝓝 (klDiv (realDensityMeasure volume (normalizedRealDensity volume g))
        (realDensityMeasure volume (normalizedRealDensity volume f)))) := by
  have hF := integral_positive_continuous_pos hf hf₀ hfI
  have hG := integral_positive_continuous_pos hg hg₀ hgI
  have hFun (j : ℕ) := klDiv_normalizedDensity_eq hf.measurable hg.measurable hf₀ hg₀
    (hfI.integrableOn (s := expandingTransportBox n j))
    (hgI.integrableOn (s := expandingTransportBox n j))
    (integral_expandingTransportBox_pos hf hf₀ j) (integral_expandingTransportBox_pos hg hg₀ j)
    (hLog.integrableOn (s := expandingTransportBox n j))
  have hRatio := (tendsto_integral_expandingTransportBox hfI).div
    (tendsto_integral_expandingTransportBox hgI) hG.ne'
  have hR := (Real.continuousAt_log (div_pos hF hG).ne').tendsto.comp hRatio
  have hT := ((tendsto_integral_expandingTransportBox hLog).div
    (tendsto_integral_expandingTransportBox hgI) hG.ne').add hR
  have hBound := (ENNReal.continuous_ofReal.tendsto _).comp hT
  rw [klDiv_normalizedDensity_eq hf.measurable hg.measurable hf₀ hg₀ hfI hgI hF hG hLog]
  apply hBound.congr
  exact fun j => (hFun j).symm

/-- Passing to expanding boxes proves the above-tangent bound for positive continuous
densities with integrable mass and log-density ratio. -/
theorem exists_coordinate_aboveTangent_of_positiveDensity {n : ℕ}
    {W : (Fin n → ℝ) → ℝ} {dW : (Fin n → ℝ) → (Fin n → ℝ)}
    (hW : Continuous W) (hD : Continuous dW)
    (hWd : ∀ x i, HasDerivAt (fun t => W (Function.update x i t)) (dW x i) (x i))
    (hCost₀ : ∀ p, 0 ≤ coordinateTangentCost W dW p)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    (heI : Integrable (fun x => Real.exp (-W x)) volume)
    (hgI : Integrable g volume)
    (hLog : Integrable (fun x => Real.log (g x / Real.exp (-W x)) * g x) volume) :
    let e := fun x => Real.exp (-W x)
    let μ := realDensityMeasure volume (normalizedRealDensity volume e)
    let ν := realDensityMeasure volume (normalizedRealDensity volume g)
    ∃ π : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)),
      (π.map Prod.fst).toMeasure = μ ∧ (π.map Prod.snd).toMeasure = ν ∧
      (∫⁻ p, ENNReal.ofReal (coordinateTangentCost W dW p) ∂π.toMeasure) ≤ klDiv ν μ := by
  let X := Fin n → ℝ
  let e : X → ℝ := fun x => Real.exp (-W x)
  have he : Continuous e := Real.continuous_exp.comp hW.neg
  have hep (x : X) : 0 < e x := Real.exp_pos _
  let μ := positiveNormalizedDensityLaw volume e heI hep (integral_positive_continuous_pos he hep heI)
  let ν := positiveNormalizedDensityLaw volume g hgI hg₀ (integral_positive_continuous_pos hg hg₀ hgI)
  have hL (j : ℕ) : ∃ π : ProbabilityMeasure (X × X),
      π.map Prod.fst = transportBoxDensityLaw e he hep j ∧
      π.map Prod.snd = transportBoxDensityLaw g hg hg₀ j ∧
      (∫⁻ p, ENNReal.ofReal (coordinateTangentCost W dW p) ∂π.toMeasure) ≤
        klDiv (transportBoxDensityLaw g hg hg₀ j).toMeasure (transportBoxDensityLaw e he hep j).toMeasure := by
    have hRad := boxRadius_pos j
    have hb := lt_trans (neg_neg_of_pos hRad) hRad
    let m := volume.restrict (expandingTransportBox n j)
    let g' := normalizedRealDensity m g
    have hg' : Continuous g' := hg.div_const _
    have hG := integral_expandingTransportBox_pos hg hg₀ j
    obtain ⟨π, hfst, hsnd, hcost⟩ := exists_box_aboveTangent_coupling hb hW hD hWd hCost₀
      hg' (fun x => div_pos (hg₀ x) hG) (integral_normalizedRealDensity hG.ne')
    exact ⟨π, Subtype.ext hfst, Subtype.ext hsnd, hcost⟩
  choose π hfst hsnd hcost using hL
  have hμ : Tendsto (fun j => (π j).map Prod.fst) atTop (𝓝 μ) := by
    simp_rw [hfst]
    exact tendsto_transportBoxDensityLaw he hep heI
  have hν : Tendsto (fun j => (π j).map Prod.snd) atTop (𝓝 ν) := by
    simp_rw [hsnd]
    exact tendsto_transportBoxDensityLaw hg hg₀ hgI
  let C := coordinateTangentCost W dW
  have hC : Continuous C := continuous_coordinateTangentCost hW hD
  have hEntropyLim := tendsto_klDiv_transportBoxDensityLaw he hg hep hg₀ heI hgI hLog
  obtain ⟨π₀, hm, hn, hc⟩ := exists_coupling_with_limiting_cost_bound hμ hν
    isOpen_univ isOpen_univ (ae_of_all _ fun _ => mem_univ _) (ae_of_all _ fun _ => mem_univ _)
    hC.measurable (fun _ => hC.measurable) hCost₀ (fun _ => hCost₀) hC.continuousOn
    (fun K _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε) hcost hEntropyLim
  exact ⟨π₀, congrArg ProbabilityMeasure.toMeasure hm, congrArg ProbabilityMeasure.toMeasure hn, hc⟩

end

end SineBetaDLR

end
