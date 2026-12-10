module

public import SineBetaDLR.DLRFiniteCircularInteriorLimit
public import SineBetaDLR.DLRFiniteCircularKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Pathwise convergence of resampling tests on a common count fibre -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem finiteCircular_continuous_add_right (η : Configuration) :
    Continuous (fun ξ : Configuration => η.add ξ) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have he : (fun ξ : Configuration => ∫ x, f.val x ∂(η.add ξ).measure) =
      fun ξ => (∫ x, f.val x ∂η.measure) + ∫ x, f.val x ∂ξ.measure := by
    funext ξ
    exact integral_add_measure (f.property.1.integrable_of_hasCompactSupport f.property.2)
      (f.property.1.integrable_of_hasCompactSupport f.property.2)
  change Continuous (fun ξ : Configuration => ∫ x, f.val x ∂(η.add ξ).measure)
  rw [he]
  exact continuous_const.add (Configuration.continuous_integral_test f.val f.property.1 f.property.2)

private theorem integral_toReal_ennrealWeight {μ : Measure Configuration}
    {v : Configuration → ℝ≥0∞} (hv : Measurable v) (hvfin : ∀ η, v η ≠ ⊤) :
    (∫ η, (v η).toReal ∂μ) = (∫⁻ η, v η ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hv.ennreal_toReal.aestronglyMeasurable]
  congr 1
  exact lintegral_congr (fun η => ENNReal.ofReal_toReal (hvfin η))

private theorem integral_normalized_ennrealWeight {μ : Measure Configuration}
    {v : Configuration → ℝ≥0∞} (hv : Measurable v) (hvfin : ∀ η, v η ≠ ⊤)
    (F : Configuration → ℝ) :
    (∫ η, F η ∂((∫⁻ η, v η ∂μ)⁻¹ • μ.withDensity v)) =
      (∫ η, (v η).toReal * F η ∂μ) / (∫ η, (v η).toReal ∂μ) := by
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hv.aemeasurable
    (ae_of_all _ fun η => (hvfin η).lt_top) F, ENNReal.toReal_inv, smul_eq_mul, integral_toReal_ennrealWeight hv hvfin,
    div_eq_inv_mul]
  rfl

private theorem gibbsWeight_ne_top (β : ℝ) (Λ : Window) (G : Configuration → ℝ)
    (η : Configuration) : gibbsWeight β Λ G η ≠ ⊤ := by
  unfold gibbsWeight
  split <;> simp

private theorem finiteCircularWeight_ne_top (β : ℝ) (N : ℕ) (Λ : Window)
    (G : Configuration → ℝ) (η : Configuration) : finiteCircularWeight β N Λ G η ≠ ⊤ := by
  unfold finiteCircularWeight
  split <;> simp

private theorem gibbsWeight_toReal_of_simple (β : ℝ) (Λ : Window) (G : Configuration → ℝ)
    {η : Configuration} (hη : η.Simple) :
    (gibbsWeight β Λ G η).toReal = Real.exp (-β * ((interiorHamiltonian Λ η).toReal + G η)) := by
  have ht : interiorHamiltonian Λ η ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hη]
    exact EReal.coe_ne_top _
  simp [gibbsWeight, ht, ENNReal.toReal_ofReal, Real.exp_nonneg]

/-- On a fixed limiting count, uniform convergence of the exterior moves and
vague convergence of the exterior give convergence of bounded resampling tests.
The circle sizes may be taken along any sequence tending to infinity. -/
theorem tendsto_finiteCircular_resampling_of_uniform_move {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (r : ℕ → Configuration) {size : ℕ → ℕ} (hSize : Tendsto size atTop atTop)
    {γN : ℕ → Configuration} {γ : Configuration} {G : Configuration → ℝ}
    (hG : Measurable G) (hZ₀ : 0 < partition β Λ γ G) (hZTop : partition β Λ γ G < ⊤)
    (hCount : ∀ᶠ n in atTop, (γN n).count Λ.carrier = γ.count Λ.carrier)
    (hExt : Tendsto (fun n => (γN n).restrict Λ.carrierᶜ Λ.measurable.compl) atTop
      (𝓝 (γ.restrict Λ.carrierᶜ Λ.measurable.compl)))
    (hMove : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
        |finiteCircularExteriorMove (size n) Λ r (exteriorCountDatum Λ (γN n)) η - G η| < ε)
    {F : Configuration → ℝ} (hFm : Measurable F) (hF : Continuous F)
    (hBound : Bornology.IsBounded (range F)) :
    Tendsto (fun n => ∫ η,
      F (η.add ((γN n).restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂finiteCircularInteriorKernel β (size n) Λ r (γN n)) atTop
      (𝓝 (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂canonicalGibbs β Λ γ G)) := by
  let j := γ.count Λ.carrier
  let μ := binomial Λ j
  let d (n : ℕ) := exteriorCountDatum Λ (γN n)
  let U (n : ℕ) := finiteCircularExteriorMove (size n) Λ r (d n)
  let c (n : ℕ) := finiteCircularPairShift (size n) j
  let wN (n : ℕ) (η : Configuration) :=
    (finiteCircularWeight β (size n) Λ (fun ζ => U n ζ - c n) η).toReal
  let v (η : Configuration) := (gibbsWeight β Λ G η).toReal
  let EN (n : ℕ) (η : Configuration) := finiteCircularHamiltonian (size n) Λ η + (U n η - c n)
  let E (η : Configuration) := (interiorHamiltonian Λ η).toReal + G η
  let fN (n : ℕ) (η : Configuration) := F (η.add ((γN n).restrict Λ.carrierᶜ Λ.measurable.compl))
  let f (η : Configuration) := F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
  have hFmN (n : ℕ) : Measurable (fN n) := hFm.comp
    (Configuration.measurable_add.comp (measurable_id.prodMk measurable_const))
  have hU (n : ℕ) : Measurable (U n) :=
    (measurable_finiteCircularExteriorMove (size n) Λ r).comp measurable_prodMk_left
  have hwN (n : ℕ) : Measurable (wN n) :=
    (measurable_finiteCircularWeight β (size n) Λ ((hU n).sub_const (c n))).ennreal_toReal
  have hvE := measurable_windowDescentGibbsWeight β Λ hG
  have hvInt : Integrable v μ := integrable_toReal_of_lintegral_ne_top hvE.aemeasurable hZTop.ne
  have hWFormula (n : ℕ) {η : Configuration} (hη : η.Simple) :
      wN n η = Real.exp (-β * EN n η) := by
    simp [wN, EN, finiteCircularWeight, hη, ENNReal.toReal_ofReal, Real.exp_nonneg]
  have hvFormula {η : Configuration} (hη : η.Simple) :
      v η = Real.exp (-β * E η) := gibbsWeight_toReal_of_simple β Λ G hη
  have hEnergy : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ η ∈ Configuration.fibre Λ.carrier j, η.Simple → |EN n η - E η| < ε := by
    intro ε hε
    filter_upwards [hSize.eventually (finiteCircularHamiltonian_uniform_to_log Λ j (ε / 2) (half_pos hε)),
      hMove (ε / 2) (half_pos hε)] with n hH hM η hη hηs
    have hEq : EN n η - E η = (finiteCircularHamiltonian (size n) Λ η - c n -
        (interiorHamiltonian Λ η).toReal) + (U n η - G η) := by dsimp [EN, E]; ring
    rw [hEq]
    have hlt := add_lt_add (hH η hη hηs) (hM η hη)
    rw [add_halves] at hlt
    exact (abs_add_le _ _).trans_lt hlt
  have hwPt : ∀ᵐ η ∂μ, Tendsto (fun n => wN n η) atTop (𝓝 (v η)) := by
    filter_upwards [ae_binomial_mem_fibre Λ j, ae_binomial_simple Λ j] with η hη hs
    have hE : Tendsto (fun n => EN n η) atTop (𝓝 (E η)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hEnergy ε hε] with n hn
      simpa only [Real.dist_eq] using hn η hη hs
    have hExp : Tendsto (fun n => Real.exp (-β * EN n η)) atTop (𝓝 (Real.exp (-β * E η))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hE.const_mul (-β))
    simpa only [hWFormula _ hs, hvFormula hs] using hExp
  have hExpBound : ∀ᶠ n in atTop, ∀ᵐ η ∂μ, ‖wN n η‖ ≤ Real.exp β * v η := by
    filter_upwards [hEnergy 1 zero_lt_one] with n hn
    filter_upwards [ae_binomial_mem_fibre Λ j, ae_binomial_simple Λ j] with η hη hs
    rw [hWFormula n hs, hvFormula hs, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hErr := (abs_lt.mp (hn η hη hs)).1
    have hMul := mul_le_mul_of_nonneg_left hErr.le hβ.le
    linarith
  have hDen := tendsto_integral_filter_of_dominated_convergence (fun η => Real.exp β * v η)
    (Eventually.of_forall fun n => (hwN n).aestronglyMeasurable) hExpBound
    (hvInt.const_mul _) hwPt
  have hfPt (η : Configuration) : Tendsto (fun n => fN n η) atTop (𝓝 (f η)) :=
    (hF.comp (finiteCircular_continuous_add_right η)).continuousAt.tendsto.comp hExt
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hBound
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem_range_self γ))
  have hNum : Tendsto (fun n => ∫ η, wN n η * fN n η ∂μ) atTop
      (𝓝 (∫ η, v η * f η ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun η => B * (Real.exp β * v η))
    · exact Eventually.of_forall (fun n => ((hwN n).mul (hFmN n)).aestronglyMeasurable)
    · filter_upwards [hExpBound] with n hn
      filter_upwards [hn] with η hη
      rw [norm_mul, mul_comm B]
      exact mul_le_mul hη (hB _ (mem_range_self _)) (norm_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
    · exact (hvInt.const_mul (Real.exp β)).const_mul B
    · filter_upwards [hwPt] with η hwη
      exact hwη.mul (hfPt η)
  have hD₀ : (∫ η, v η ∂μ) ≠ 0 := by
    rw [integral_toReal_ennrealWeight hvE (gibbsWeight_ne_top β Λ G)]
    exact (ENNReal.toReal_pos hZ₀.ne' hZTop.ne).ne'
  have hTarget : (∫ η, f η ∂canonicalGibbs β Λ γ G) =
      (∫ η, v η * f η ∂μ) / (∫ η, v η ∂μ) :=
    integral_normalized_ennrealWeight hvE (gibbsWeight_ne_top β Λ G) f
  change Tendsto (fun n => ∫ η, fN n η ∂finiteCircularInteriorKernel β (size n) Λ r (γN n)) atTop
    (𝓝 (∫ η, f η ∂canonicalGibbs β Λ γ G))
  rw [hTarget]
  refine (hNum.div hDen hD₀).congr' ?_
  filter_upwards [hCount] with n hn
  let raw := finiteCircularExteriorWeight β (size n) Λ r (d n)
  let a := Real.exp (β * c n)
  have hRaw : Measurable raw :=
    (measurable_finiteCircularExteriorWeight β (size n) Λ r).comp measurable_prodMk_left
  have hK : finiteCircularInteriorKernel β (size n) Λ r (γN n) =
      (∫⁻ η, raw η ∂μ)⁻¹ • μ.withDensity raw := by
    change finiteCircularMarkedKernel β (size n) Λ r (d n) = _
    have hC : (d n).2 = j := hn
    rw [finiteCircularMarkedKernel_apply, finiteCircularExteriorPartition, hC]
  have hScale (η : Configuration) : wN n η = a * (raw η).toReal := by
    by_cases hη : η.Simple
    · rw [hWFormula n hη]
      simp only [a, raw, finiteCircularExteriorWeight, finiteCircularWeight, ite_eq_left hη,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add]
      congr 1
      dsimp [EN, U]
      ring
    · simp [wN, raw, finiteCircularExteriorWeight, finiteCircularWeight, hη]
  change (∫ η, wN n η * fN n η ∂μ) / (∫ η, wN n η ∂μ) =
    ∫ η, fN n η ∂finiteCircularInteriorKernel β (size n) Λ r (γN n)
  have hNumEq : (∫ η, wN n η * fN n η ∂μ) = a * ∫ η, (raw η).toReal * fN n η ∂μ := by
    simp_rw [hScale, mul_assoc, integral_const_mul]
  have hDenEq : (∫ η, wN n η ∂μ) = a * ∫ η, (raw η).toReal ∂μ := by
    simp_rw [hScale, integral_const_mul]
  rw [hNumEq, hDenEq, hK, integral_normalized_ennrealWeight hRaw
    (finiteCircularWeight_ne_top β (size n) Λ (U n))]
  exact mul_div_mul_left _ _ (show a ≠ 0 from Real.exp_ne_zero _)


/-- The anchored exterior limit gives the actual Borel canonical Gibbs
resampling kernel, using the same reference on every observed count. -/
theorem tendsto_finiteCircular_resampling_of_canonical_move {β : ℝ} (hβ : 0 < β)
    (Λ : Window) {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {size : ℕ → ℕ} (hSize : Tendsto size atTop atTop) {γN : ℕ → Configuration}
    {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    (hCount : ∀ᶠ n in atTop, (γN n).count Λ.carrier = γ.count Λ.carrier)
    (hExt : Tendsto (fun n => (γN n).restrict Λ.carrierᶜ Λ.measurable.compl) atTop
      (𝓝 (γ.restrict Λ.carrierᶜ Λ.measurable.compl)))
    (hMove : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
        |finiteCircularExteriorMove (size n) Λ r (exteriorCountDatum Λ (γN n)) η -
          (M η - M (r (γ.count Λ.carrier)))| < ε)
    {F : Configuration → ℝ} (hFm : Measurable F) (hF : Continuous F)
    (hBound : Bornology.IsBounded (range F)) :
    Tendsto (fun n => ∫ η, F (η.add ((γN n).restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂finiteCircularInteriorKernel β (size n) Λ r (γN n)) atTop
      (𝓝 (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂windowDescentInteriorKernel β Λ r γ)) := by
  let j := γ.count Λ.carrier
  let G := fun η => windowDescentBorelMove Λ γ η - windowDescentBorelMove Λ γ (r j)
  have hG : Measurable G := (measurable_windowDescentBorelMove Λ γ).sub_const _
  have hG_eq (η : Configuration) (hη : η ∈ Configuration.fibre Λ.carrier j) :
      G η = M η - M (r j) := by
    unfold G
    rw [hM.windowDescentBorelMove_eq hη, hM.windowDescentBorelMove_eq (hr j)]
  obtain ⟨hK, hZ⟩ := canonicalGibbs_gauge β Λ γ M G (-M (r j))
    (fun η hη => by rw [hG_eq η hη, sub_eq_add_neg])
  obtain ⟨hZ₀, hZTop⟩ := hM.windowDescent_partition_pos_lt_top hβ
  have hK' : windowDescentInteriorKernel β Λ r γ = canonicalGibbs β Λ γ G :=
    (hM.windowDescentInteriorKernel_eq hZ₀ hZTop hr).trans hK.symm
  have hZG₀ : 0 < partition β Λ γ G := by
    rw [hZ]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hZ₀.ne'
  have hZGTop : partition β Λ γ G < ⊤ := by
    rw [hZ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZTop
  rw [hK']
  apply tendsto_finiteCircular_resampling_of_uniform_move hβ Λ r hSize hG hZG₀ hZGTop
    hCount hExt _ hFm hF hBound
  intro ε hε
  filter_upwards [hMove ε hε] with n hn η hη
  rw [hG_eq η hη]
  exact hn η hη

end
end SineBetaDLR
end
