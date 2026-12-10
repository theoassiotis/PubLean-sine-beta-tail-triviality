module

public import SineBetaTailTriviality.CompactDeformation
public import SineBetaTailTriviality.SymmetricCost
public import SineBetaTailTriviality.PairDensity
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- A compactly supported Lipschitz function has a square-integrable derivative.
The derivative is the usual Borel representative taking value zero where the
function is not differentiable. -/
theorem integrable_sq_deriv_of_compactSupport_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) :
    Integrable (fun x => deriv φ x ^ 2) := by
  have hSupport : HasCompactSupport (fun x => deriv φ x ^ 2) := by
    apply hφ.deriv.mono'
    intro x hx
    apply subset_tsupport _
    intro h
    exact hx (by simp [h])
  refine memLp_one_iff_integrable.mp (hSupport.memLp_of_bound
    ((measurable_deriv φ).pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2) ?_)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (deriv φ x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := x) hK) 2

theorem lintegral_sq_deriv_lt_top_of_compactSupport_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) :
    (∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_sq_deriv_of_compactSupport_lipschitz hφ hK) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private theorem squaredDifferenceQuotient_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (x y : ℝ) :
    (φ x - φ y) ^ 2 / (x - y) ^ 2 ≤
      ((K : ℝ) ^ 2 + (2 * M) ^ 2) / (1 + (x - y) ^ 2) := by
  have hDist : |φ x - φ y| ≤ (K : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hK.dist_le_mul x y
  have hAbs : |φ x - φ y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM x, hM y])
  have hLipschitz : (φ x - φ y) ^ 2 ≤ (K : ℝ) ^ 2 * (x - y) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hDist 2
    simpa only [sq_abs, mul_pow] using h
  have hBounded : (φ x - φ y) ^ 2 ≤ (2 * M) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, div_one]
    positivity
  · apply (div_le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)) (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hBounded (sq_nonneg (x - y))
    nlinarith only [hLipschitz, h]

/-- Finiteness of the homogeneous seminorm, equation (8).
The compact support localizes at least one variable, while a rational kernel
majorizes the difference quotient using the Lipschitz and boundedness estimates. -/
theorem halfSobolevEnergy_lt_top_of_compactSupport_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) :
    halfSobolevEnergy φ < ⊤ := by
  obtain ⟨M, hM⟩ := hφ.exists_bound_of_continuous hK.continuous
  have hM' (x : ℝ) : |φ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
  let S := tsupport φ
  let C : ℝ := (K : ℝ) ^ 2 + (2 * M) ^ 2
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (C / (1 + t ^ 2))
  let G : ℝ → ℝ → ℝ≥0∞ := fun x y => S.indicator (fun _ => (1 : ℝ≥0∞)) x * g (x - y)
  have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have hg : Measurable g := by unfold g; fun_prop
  have hG : Measurable (fun z : ℝ × ℝ => G z.1 z.2) :=
    ((measurable_const.indicator hS).comp measurable_fst).mul
      (hg.comp (measurable_fst.sub measurable_snd))
  have hSymm (x y : ℝ) : g (y - x) = g (x - y) := by
    unfold g
    rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  have hKernel (x y : ℝ) :
      ENNReal.ofReal ((φ x - φ y) ^ 2 / (x - y) ^ 2) ≤ G x y + G y x := by
    have hq : ENNReal.ofReal ((φ x - φ y) ^ 2 / (x - y) ^ 2) ≤ g (x - y) :=
      ENNReal.ofReal_le_ofReal (squaredDifferenceQuotient_le hK hM' x y)
    by_cases hx : x ∈ S
    · apply hq.trans
      simp only [G, indicator_of_mem hx, one_mul, le_self_add]
    · by_cases hy : y ∈ S
      · apply hq.trans
        simp only [G, indicator_of_mem hy, indicator_of_notMem hx, one_mul, zero_mul, zero_add, hSymm]
        exact le_rfl
      · have hx₀ : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hy₀ : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hx₀, hy₀]
  have hgInt : (∫⁻ t : ℝ, g t) = ENNReal.ofReal (C * Real.pi) := by
    simp only [g, div_eq_mul_inv]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_sq.const_mul C) (ae_of_all _ fun t => by dsimp [C]; positivity)]
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hGInt (x : ℝ) : (∫⁻ y : ℝ, G x y) =
      S.indicator (fun _ => ENNReal.ofReal (C * Real.pi)) x := by
    by_cases hx : x ∈ S
    · simp only [G, indicator_of_mem hx, one_mul]
      rw [lintegral_sub_left_eq_self g x, hgInt]
    · simp [G, hx]
  have hGFinite : (∫⁻ x : ℝ, ∫⁻ y : ℝ, G x y) < ⊤ := by
    simp_rw [hGInt]
    rw [lintegral_indicator_const hS]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.measure_lt_top
  have hSwap : (∫⁻ x : ℝ, ∫⁻ y : ℝ, G y x) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, G x y :=
    (lintegral_lintegral_swap hG.aemeasurable).symm
  unfold halfSobolevEnergy
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, G x y + G y x :=
      lintegral_mono fun x => lintegral_mono (hKernel x)
    _ = (∫⁻ x : ℝ, ∫⁻ y : ℝ, G x y) + ∫⁻ x : ℝ, ∫⁻ y : ℝ, G x y := by
      have hGx (x : ℝ) : Measurable (G x) :=
        hG.comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_add_left (hGx _)]
      rw [lintegral_add_left (hG.lintegral_prod_right' (ν := volume)), hSwap]
    _ < _ := ENNReal.add_lt_top.2 ⟨hGFinite, hGFinite⟩

/-- First and second counting integrals for the two nonnegative symmetric costs. -/
noncomputable def configurationCostWith (β : ℝ) (J : ℝ → ℝ≥0∞)
    (V : ℝ × ℝ → ℝ≥0∞) (γ : Configuration) : ℝ≥0∞ :=
  (∫⁻ x, J x ∂γ.measure) + ENNReal.ofReal (β / 2) * ∫⁻ z, V z ∂(γ.measure.prod γ.measure)

private theorem measurable_countingProd :
    Measurable (fun γ : Configuration => γ.measure.prod γ.measure) := by
  convert (countingKernel.prod countingKernel).measurable using 1
  funext γ
  rw [ProbabilityTheory.Kernel.prod_apply]
  rfl

theorem measurable_configurationCostWith (β : ℝ) {J : ℝ → ℝ≥0∞}
    {V : ℝ × ℝ → ℝ≥0∞} (hJ : Measurable J) (hV : Measurable V) :
    Measurable (configurationCostWith β J V) :=
  ((Measure.measurable_lintegral hJ).comp Configuration.measurable_measure).add
    (((Measure.measurable_lintegral hV).comp measurable_countingProd).const_mul _)

private theorem lintegral_apply_ofTuple {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u, f u ∂(Configuration.ofTuple x).measure) = ∑ i, f (x i) := by
  change (∫⁻ u, f u ∂(∑ i, Measure.dirac (x i))) = _
  simp only [lintegral_finsetSum_measure, lintegral_dirac]

private theorem sum_pairCostWith_ordered {n : ℕ} (V : ℝ × ℝ → ℝ≥0∞)
    (hDiag : ∀ x, V (x,x) = 0) (hSymm : ∀ x y, V (x,y) = V (y,x)) (x : Fin n → ℝ) :
    (∑ i, ∑ j, V (x i,x j)) = 2 * ∑ i, ∑ j, if i < j then V (x i,x j) else 0 := by
  let f : Fin n → Fin n → ℝ≥0∞ := fun i j => if i < j then V (x i,x j) else 0
  have hpair (i j : Fin n) : V (x i,x j) = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f, hij, not_lt_of_ge hij.le]
    · simp [f, hDiag]
    · simp [f, hji, not_lt_of_ge hji.le, hSymm (x i) (x j)]
  change (∑ i, ∑ j, V (x i,x j)) = 2 * ∑ i, ∑ j, f i j
  calc
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by
      simp_rw [← Finset.sum_add_distrib, ← hpair]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i), two_mul]

/-- For the costs in (13), the two orientations of each unordered pair
give the factor of two that cancels the prefactor of one half. -/
theorem configurationCostWith_add_ofTuple {β : ℝ} (hβ : 0 ≤ β) {J : ℝ → ℝ≥0∞}
    {V : ℝ × ℝ → ℝ≥0∞} (hV : Measurable V) (hDiag : ∀ x, V (x,x) = 0)
    (hSymm : ∀ x y, V (x,y) = V (y,x)) (η : Configuration)
    (hJZero : ∀ᵐ u ∂η.measure, J u = 0)
    (hVZero : ∀ᵐ u ∂η.measure, ∀ᵐ v ∂η.measure, V (u,v) = 0) {n : ℕ} (x : Fin n → ℝ) :
    configurationCostWith β J V (η.add (Configuration.ofTuple x)) =
      (∑ i, J (x i)) + ENNReal.ofReal β * ((∑ i, ∑ j, if i < j then V (x i,x j) else 0) +
        ∑ i, ∫⁻ u, V (x i,u) ∂η.measure) := by
  let μ := η.measure
  let ν := (Configuration.ofTuple x).measure
  have hJ : (∫⁻ u, J u ∂μ) = 0 :=
    (lintegral_congr_ae hJZero).trans lintegral_zero
  have h₀ : (∫⁻ z, V z ∂(μ.prod μ)) = 0 := by
    rw [lintegral_prod _ hV.aemeasurable]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hVZero] with u hu
    exact (lintegral_congr_ae hu).trans lintegral_zero
  have hνμ : (∫⁻ z, V z ∂(ν.prod μ)) = ∑ i, ∫⁻ u, V (x i,u) ∂μ := by
    rw [lintegral_prod _ hV.aemeasurable, lintegral_apply_ofTuple]
  have hμν : (∫⁻ z, V z ∂(μ.prod ν)) = ∑ i, ∫⁻ u, V (x i,u) ∂μ := by
    rw [lintegral_prod_symm' _ hV, lintegral_apply_ofTuple]
    apply Finset.sum_congr rfl
    intro i _
    exact lintegral_congr fun u => hSymm u (x i)
  have hνν : (∫⁻ z, V z ∂(ν.prod ν)) =
      2 * ∑ i, ∑ j, if i < j then V (x i,x j) else 0 := by
    rw [lintegral_prod _ hV.aemeasurable]
    dsimp only [ν]
    simp_rw [lintegral_apply_ofTuple]
    exact sum_pairCostWith_ordered V hDiag hSymm x
  have hhalf : ENNReal.ofReal β = ENNReal.ofReal (β / 2) * 2 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  change (∫⁻ u, J u ∂(μ + ν)) + ENNReal.ofReal (β / 2) *
    (∫⁻ z, V z ∂((μ + ν).prod (μ + ν))) = _
  rw [lintegral_add_measure, hJ, zero_add, lintegral_apply_ofTuple,
    Measure.prod_add, Measure.add_prod, Measure.add_prod]
  simp_rw [lintegral_add_measure]
  rw [h₀, hμν, hνμ, hνν, hhalf]
  ring

/-- A cost which vanishes on the diagonal may integrate against the factorial
pair measure using its full product-counting-measure integral. -/
theorem lintegral_restrict_offDiagonal_of_diag_zero {V : ℝ × ℝ → ℝ≥0∞}
    (hDiag : ∀ x, V (x,x) = 0) (ν : Measure (ℝ × ℝ)) :
    (∫⁻ z, V z ∂ν.restrict {z : ℝ × ℝ | z.1 ≠ z.2}) = ∫⁻ z, V z ∂ν := by
  have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [← lintegral_indicator hdiag]
  congr 1
  funext z
  by_cases hz : z.1 ≠ z.2
  · exact indicator_of_mem hz _
  · have heq : z = (z.1,z.1) := Prod.ext rfl (not_ne_iff.mp hz).symm
    rw [indicator_of_notMem hz, heq, hDiag]

theorem lintegral_configurationCostWith (β : ℝ) (P : PointProcess)
    {J : ℝ → ℝ≥0∞} {V : ℝ × ℝ → ℝ≥0∞} (hJ : Measurable J) (hV : Measurable V)
    (hDiag : ∀ x, V (x,x) = 0) :
    (∫⁻ γ, configurationCostWith β J V γ ∂(P : Measure Configuration)) =
      (∫⁻ x, J x ∂intensityMeasure P) + ENNReal.ofReal (β / 2) *
        ∫⁻ z, V z ∂meanSimpleOrderedPairs P := by
  have hJm : Measurable (fun γ : Configuration => ∫⁻ x, J x ∂γ.measure) :=
    (Measure.measurable_lintegral hJ).comp Configuration.measurable_measure
  have hVm : Measurable (fun γ : Configuration => ∫⁻ z, V z ∂(γ.measure.prod γ.measure)) :=
    (Measure.measurable_lintegral hV).comp measurable_countingProd
  unfold configurationCostWith
  rw [lintegral_add_left hJm, lintegral_const_mul _ hVm, intensityMeasure,
    Measure.lintegral_bind Configuration.measurable_measure.aemeasurable hJ.aemeasurable,
    meanSimpleOrderedPairs,
    Measure.lintegral_bind measurable_orderedPairMeasure.aemeasurable hV.aemeasurable]
  simp only [lintegral_restrict_offDiagonal_of_diag_zero hDiag]

/-- The first cost in equation (13) for a compactly supported deformation. -/
noncomputable def deformationJacobianCost (D : CompactLipschitzDeformation) (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (symmetricLogCost (a * deriv D.toFun x))

/-- The second cost in equation (13) for a compactly supported deformation. -/
noncomputable def deformationPairCost (D : CompactLipschitzDeformation) (a : ℝ)
    (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (symmetricLogCost (a * deformationQuotient D z.1 z.2))

theorem measurable_deformationJacobianCost (D : CompactLipschitzDeformation) (a : ℝ) :
    Measurable (deformationJacobianCost D a) :=
  (measurable_symmetricLogCost.comp ((measurable_deriv_deformation D).const_mul a)).ennreal_ofReal

theorem measurable_deformationPairCost (D : CompactLipschitzDeformation) (a : ℝ) :
    Measurable (deformationPairCost D a) :=
  (measurable_symmetricLogCost.comp ((measurable_deformationQuotient D).const_mul a)).ennreal_ofReal

@[simp] theorem deformationPairCost_diag (D : CompactLipschitzDeformation) (a x : ℝ) :
    deformationPairCost D a (x,x) = 0 := by
  simp [deformationPairCost, deformationQuotient, symmetricLogCost]

theorem deformationPairCost_symm (D : CompactLipschitzDeformation) (a x y : ℝ) :
    deformationPairCost D a (x,y) = deformationPairCost D a (y,x) := by
  have h : deformationQuotient D x y = deformationQuotient D y x := by
    unfold deformationQuotient
    rw [← neg_sub, ← neg_sub y x, neg_div_neg_eq]
  simp only [deformationPairCost, h]

theorem deformationJacobianCost_eq_zero_of_outside (D : CompactLipschitzDeformation) (a : ℝ)
    {x : ℝ} (hx : D.radius < |x|) : deformationJacobianCost D a x = 0 := by
  simp [deformationJacobianCost, deriv_deformation_eq_zero D hx, symmetricLogCost]

theorem deformationPairCost_eq_zero_of_outside (D : CompactLipschitzDeformation) (a : ℝ)
    {x y : ℝ} (hx : D.radius ≤ |x|) (hy : D.radius ≤ |y|) :
    deformationPairCost D a (x,y) = 0 := by
  simp [deformationPairCost, deformationQuotient, symmetricLogCost,
    D.zero_off_radius x hx, D.zero_off_radius y hy]

noncomputable def configurationDeformationCost (β : ℝ) (D : CompactLipschitzDeformation)
    (a : ℝ) : Configuration → ℝ≥0∞ :=
  configurationCostWith β (deformationJacobianCost D a) (deformationPairCost D a)

theorem measurable_configurationDeformationCost (β : ℝ) (D : CompactLipschitzDeformation) (a : ℝ) :
    Measurable (configurationDeformationCost β D a) :=
  measurable_configurationCostWith β (measurable_deformationJacobianCost D a)
    (measurable_deformationPairCost D a)

theorem configurationDeformationCost_add_ofTuple {β : ℝ} (hβ : 0 ≤ β)
    {D : CompactLipschitzDeformation} {a : ℝ} (η : Configuration)
    (hη : ∀ᵐ u ∂η.measure, D.radius < |u|) {n : ℕ} (x : Fin n → ℝ) :
    configurationDeformationCost β D a (η.add (Configuration.ofTuple x)) =
      (∑ i, deformationJacobianCost D a (x i)) + ENNReal.ofReal β *
        ((∑ i, ∑ j, if i < j then deformationPairCost D a (x i,x j) else 0) +
          ∑ i, ∫⁻ u, deformationPairCost D a (x i,u) ∂η.measure) := by
  apply configurationCostWith_add_ofTuple hβ (measurable_deformationPairCost D a)
    (deformationPairCost_diag D a) (deformationPairCost_symm D a)
  · exact hη.mono fun _ hu => deformationJacobianCost_eq_zero_of_outside D a hu
  · exact hη.mono fun _ hu =>
      hη.mono fun _ hv => deformationPairCost_eq_zero_of_outside D a hu.le hv.le

theorem lintegral_configurationDeformationCost (β : ℝ) (D : CompactLipschitzDeformation)
    (a : ℝ) (P : PointProcess) :
    (∫⁻ γ, configurationDeformationCost β D a γ ∂(P : Measure Configuration)) =
      (∫⁻ x, deformationJacobianCost D a x ∂intensityMeasure P) +
        ENNReal.ofReal (β / 2) * ∫⁻ z, deformationPairCost D a z ∂meanSimpleOrderedPairs P :=
  lintegral_configurationCostWith β P (measurable_deformationJacobianCost D a)
    (measurable_deformationPairCost D a) (deformationPairCost_diag D a)

theorem symmetricLogCost_le_of_abs_le {u δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hu : |u| ≤ δ) :
    symmetricLogCost u ≤ u ^ 2 / (1 - δ ^ 2) := by
  have hSq : u ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hPos : 0 < 1 - δ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hδ₁) (by linarith only [hδ] : 0 < 1 + δ)]
  have hSub : 1 - δ ^ 2 ≤ 1 - u ^ 2 := by linarith only [hSq]
  have huPos : 0 < 1 - u ^ 2 := hPos.trans_le hSub
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.2 huPos)
  rw [Real.log_inv] at hLog
  calc
    symmetricLogCost u ≤ (1 - u ^ 2)⁻¹ - 1 := hLog
    _ = u ^ 2 / (1 - u ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg u) hPos hSub

theorem ofReal_symmetricLogCost_mul_le {a d L : ℝ} (ha : |a| * L < 1) (hd : |d| ≤ L) :
    ENNReal.ofReal (symmetricLogCost (a * d)) ≤
      ENNReal.ofReal (a ^ 2 / (1 - (|a| * L) ^ 2)) * ENNReal.ofReal (d ^ 2) := by
  have hδ : 0 ≤ |a| * L := mul_nonneg (abs_nonneg a) ((abs_nonneg d).trans hd)
  have hPos : 0 < 1 - (|a| * L) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (by linarith only [hδ] : 0 < 1 + |a| * L)]
  have hMul : |a * d| ≤ |a| * L := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg a)
  have hCoef : 0 ≤ a ^ 2 / (1 - (|a| * L) ^ 2) := div_nonneg (sq_nonneg a) hPos.le
  rw [← ENNReal.ofReal_mul hCoef]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (a * d) ^ 2 / (1 - (|a| * L) ^ 2) := symmetricLogCost_le_of_abs_le hδ ha hMul
    _ = _ := by rw [mul_pow]; ring

/-- The coefficient of the two squared seminorms in equations (6)–(8). -/
noncomputable def deformationEntropyFactor (D : CompactLipschitzDeformation) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ 2 / (1 - (|a| * (D.lip : ℝ)) ^ 2))

theorem deformationJacobianCost_le (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) (x : ℝ) :
    deformationJacobianCost D a x ≤ deformationEntropyFactor D a *
      ENNReal.ofReal (deriv D.toFun x ^ 2) :=
  ofReal_symmetricLogCost_mul_le ha (abs_deriv_deformation_le D x)

theorem deformationPairCost_le (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) (z : ℝ × ℝ) :
    deformationPairCost D a z ≤ deformationEntropyFactor D a *
      ENNReal.ofReal (deformationQuotient D z.1 z.2 ^ 2) :=
  ofReal_symmetricLogCost_mul_le ha (abs_deformationQuotient_le D z.1 z.2)

/-- Apply the Campbell identities, domination by volume and a common scalar estimate. -/
theorem lintegral_configurationCostWith_le {P : PointProcess} (hI : UnitIntensity P)
    {M : ℝ≥0∞} (hPair : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)))
    (β : ℝ) {J j : ℝ → ℝ≥0∞} {V v : ℝ × ℝ → ℝ≥0∞}
    (hJ : Measurable J) (hV : Measurable V) (hDiag : ∀ x, V (x,x) = 0)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hJBound : ∀ x, J x ≤ C * j x) (hVBound : ∀ z, V z ≤ C * v z) :
    (∫⁻ γ, configurationCostWith β J V γ ∂(P : Measure Configuration)) ≤
      C * ((∫⁻ x, j x) + ENNReal.ofReal (β / 2) * (M * ∫⁻ z, v z ∂volume)) := by
  have hJB : (∫⁻ x, J x ∂intensityMeasure P) ≤ C * ∫⁻ x, j x ∂volume := by
    rw [intensityMeasure_eq_volume_of_unitIntensity hI, ← lintegral_const_mul' _ _ hC]
    exact lintegral_mono hJBound
  have hVB : (∫⁻ z, V z ∂meanSimpleOrderedPairs P) ≤ M * (C * ∫⁻ z, v z ∂volume) := by
    apply (lintegral_mono' hPair le_rfl).trans
    rw [lintegral_smul_measure]
    apply mul_le_mul_right
    rw [← lintegral_const_mul' _ _ hC]
    exact lintegral_mono hVBound
  rw [lintegral_configurationCostWith β P hJ hV hDiag]
  calc
    _ ≤ C * (∫⁻ x, j x) + ENNReal.ofReal (β / 2) * (M * (C * ∫⁻ z, v z ∂volume)) :=
      add_le_add hJB (mul_le_mul_right hVB _)
    _ = _ := by ring

theorem lintegral_sq_differenceQuotient {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((φ z.1 - φ z.2) / (z.1 - z.2)) ^ 2)) =
      halfSobolevEnergy φ := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (((φ z.1 - φ z.2) / (z.1 - z.2)) ^ 2)) :=
    ((((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).div
      (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hm.aemeasurable]
  simp only [halfSobolevEnergy, div_pow]

/-- Equation (6) for any compactly supported Lipschitz deformation. -/
theorem lintegral_configurationDeformationCost_le {P : PointProcess} (hI : UnitIntensity P)
    {M : ℝ≥0∞} (hPair : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)))
    (β : ℝ) (D : CompactLipschitzDeformation) {a : ℝ} (ha : |a| * (D.lip : ℝ) < 1) :
    (∫⁻ γ, configurationDeformationCost β D a γ ∂(P : Measure Configuration)) ≤
      deformationEntropyFactor D a * ((∫⁻ x, ENNReal.ofReal (deriv D.toFun x ^ 2)) +
        ENNReal.ofReal (β / 2) * (M * halfSobolevEnergy D.toFun)) := by
  have h := lintegral_configurationCostWith_le hI hPair β
    (measurable_deformationJacobianCost D a) (measurable_deformationPairCost D a)
    (deformationPairCost_diag D a) (C := deformationEntropyFactor D a) ENNReal.ofReal_ne_top
    (deformationJacobianCost_le D ha) (deformationPairCost_le D ha)
  simpa only [deformationQuotient, lintegral_sq_differenceQuotient D.measurable,
    configurationDeformationCost] using h

theorem lintegral_configurationDeformationCost_lt_top {P : PointProcess} (hI : UnitIntensity P)
    (hPair : BoundedTwoPointDensity P) (β : ℝ) (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) :
    (∫⁻ γ, configurationDeformationCost β D a γ ∂(P : Measure Configuration)) < ⊤ := by
  obtain ⟨M, hM, hMBound⟩ := hPair.exists_le_volume
  apply (lintegral_configurationDeformationCost_le hI hMBound β D ha).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨lintegral_sq_deriv_lt_top_of_compactSupport_lipschitz D.hasCompactSupport D.lipschitz,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hM
        (halfSobolevEnergy_lt_top_of_compactSupport_lipschitz D.hasCompactSupport D.lipschitz))⟩)

theorem ae_configurationDeformationCost_lt_top {P : PointProcess} (hI : UnitIntensity P)
    (hPair : BoundedTwoPointDensity P) (β : ℝ) (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) :
    ∀ᵐ γ ∂(P : Measure Configuration), configurationDeformationCost β D a γ < ⊤ :=
  ae_lt_top (measurable_configurationDeformationCost β D a)
    (lintegral_configurationDeformationCost_lt_top hI hPair β D ha).ne

theorem integrable_configurationDeformationCost_toReal {P : PointProcess} (hI : UnitIntensity P)
    (hPair : BoundedTwoPointDensity P) (β : ℝ) (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) :
    Integrable (fun γ => (configurationDeformationCost β D a γ).toReal) (P : Measure Configuration) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_configurationDeformationCost β D a).aemeasurable
    (lintegral_configurationDeformationCost_lt_top hI hPair β D ha).ne

end SineBetaTailTriviality

end
