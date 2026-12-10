module

public import SineBetaTailTriviality.SectorLogRatio
public import SineBetaTailTriviality.CompactDeformation
public import SineBetaTailTriviality.ExteriorCancellation
public import SineBetaTailTriviality.DeformationCost
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

theorem abs_mul_deformationQuotient_lt_one {D : CompactLipschitzDeformation}
    {a : ℝ} (ha : |a| * (D.lip : ℝ) < 1) (x y : ℝ) :
    |a * deformationQuotient D x y| < 1 := by
  calc
    _ ≤ |a| * (D.lip : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_deformationQuotient_le D x y) (abs_nonneg a)
    _ < 1 := ha

/-- Each signed pair-distance ratio is the reciprocal of its difference factor. -/
theorem log_deformation_pair_ratio {D : CompactLipschitzDeformation} {a x y : ℝ} (ha : |a| * (D.lip : ℝ) < 1) (hxy : x ≠ y) :
    Real.log (|x - y| / |deformationMap D a x - deformationMap D a y|) =
      -Real.log (1 + a * deformationQuotient D x y) := by
  have hpos : 0 < 1 + a * deformationQuotient D x y := by
    linarith [(abs_lt.mp (abs_mul_deformationQuotient_lt_one ha x y)).1]
  have hfactor : deformationMap D a x - deformationMap D a y =
      (x - y) * (1 + a * deformationQuotient D x y) := by
    unfold deformationMap deformationQuotient
    field_simp
    ring
  rw [hfactor, abs_mul, abs_of_pos hpos]
  have he : |x - y| / (|x - y| * (1 + a * deformationQuotient D x y)) =
      (1 + a * deformationQuotient D x y)⁻¹ := by
    field_simp [(abs_pos.mpr (sub_ne_zero.mpr hxy)).ne', hpos.ne']
  rw [he, Real.log_inv]

/-- Pair the signs before taking estimates. -/
theorem log_deformation_pair_ratio_add {D : CompactLipschitzDeformation} {a x y : ℝ} (ha : |a| * (D.lip : ℝ) < 1) (hxy : x ≠ y) :
    Real.log (|x - y| / |deformationMap D a x - deformationMap D a y|) +
      Real.log (|x - y| / |deformationMap D (-a) x - deformationMap D (-a) y|) =
        symmetricLogCost (a * deformationQuotient D x y) := by
  rw [log_deformation_pair_ratio ha hxy,
    log_deformation_pair_ratio ((by simpa only [abs_neg] using ha)) hxy,
    symmetricLogCost_eq_neg_log_add_neg_log (abs_mul_deformationQuotient_lt_one ha x y)]
  simp only [neg_mul, ← sub_eq_add_neg]

/-- The exact sector log ratio at the original tuple and its signed image. -/
noncomputable def deformationSectorLogRatio {n : ℕ} (β : ℝ) (ω : ℝ → ℝ) (c : ℝ≥0∞)
    (D : CompactLipschitzDeformation) (a : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (((c * labelledGibbsWeight β ω x / tupleJacobian (deformationDerivative D a) x) /
    (c * labelledGibbsWeight β ω (fun i => deformationMap D a (x i)))).toReal)

/-- The same exact ratio written with the measurable tuple transport. -/
theorem deformationSectorLogRatio_eq_tupleTransport {n : ℕ} (β : ℝ) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) {D : CompactLipschitzDeformation} {a : ℝ} (ha : |a| * (D.lip : ℝ) < 1) (x : Fin n → ℝ) :
    deformationSectorLogRatio β ω c D a x =
      Real.log (((c * labelledGibbsWeight β ω x / tupleJacobian (deformationDerivative D a) x) /
        (c * labelledGibbsWeight β ω (tupleTransport (deformationHomeomorph D a ha) n x))).toReal) := by
  have he : tupleTransport (deformationHomeomorph D a ha) n x = fun i => deformationMap D a (x i) := by
    funext i
    simp only [tupleTransport_apply, deformationHomeomorph_apply]
  rw [he]
  rfl

/-- The one-body part left after the two signed sector logarithms are added. -/
noncomputable def deformationSectorExteriorSymmetricLog (ω : ℝ → ℝ) (D : CompactLipschitzDeformation) (a z : ℝ) : ℝ :=
  -Real.log (ω (deformationMap D a z) / ω z) - Real.log (ω (deformationMap D (-a) z) / ω z)

/-- The finite algebraic cancellation in v1 equations (12)--(13). -/
theorem deformationSectorLogRatio_add {n : ℕ} {D : CompactLipschitzDeformation} {β a : ℝ} (ha : |a| * (D.lip : ℝ) < 1)
    {ω : ℝ → ℝ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (deformationMap D a (x i)) ∧
      0 < ω (deformationMap D (-a) (x i)))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x =
      (∑ i, symmetricLogCost (a * deriv D.toFun (x i))) +
        β * (∑ i, ∑ j, if i < j then symmetricLogCost (a * deformationQuotient D (x i) (x j)) else 0) +
        ∑ i, deformationSectorExteriorSymmetricLog ω D a (x i) := by
  have haMinus : |-a| * (D.lip : ℝ) < 1 := (by simpa only [abs_neg] using ha)
  have hPlus := log_sector_density_ratio (y := fun i => deformationMap D a (x i)) β hx ((strictMono_deformationMap D ha).injective.comp hx)
    (fun i => (hω i).1) (fun i => (hω i).2.1) (fun i => deformationDerivative_pos D ha (x i)) hc hctop
  have hMinus := log_sector_density_ratio (y := fun i => deformationMap D (-a) (x i)) β hx ((strictMono_deformationMap D haMinus).injective.comp hx)
    (fun i => (hω i).1) (fun i => (hω i).2.2) (fun i => deformationDerivative_pos D haMinus (x i)) hc hctop
  have hJ : -(∑ i, Real.log (deformationDerivative D a (x i))) -
      (∑ i, Real.log (deformationDerivative D (-a) (x i))) =
      ∑ i, symmetricLogCost (a * deriv D.toFun (x i)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [symmetricLogCost_eq_neg_log_add_neg_log (abs_mul_deriv_deformation_lt_one D ha (x i))]
    simp only [deformationDerivative, neg_mul, ← sub_eq_add_neg]
  have hP : (∑ i, ∑ j, if i < j then
      Real.log (|x i - x j| / |deformationMap D a (x i) - deformationMap D a (x j)|) else 0) +
      (∑ i, ∑ j, if i < j then
      Real.log (|x i - x j| / |deformationMap D (-a) (x i) - deformationMap D (-a) (x j)|) else 0) =
      ∑ i, ∑ j, if i < j then symmetricLogCost (a * deformationQuotient D (x i) (x j)) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact log_deformation_pair_ratio_add ha (hx.ne hij.ne)
    · simp
  have hW : (∑ i, Real.log (ω (x i) / ω (deformationMap D a (x i)))) +
      (∑ i, Real.log (ω (x i) / ω (deformationMap D (-a) (x i)))) =
      ∑ i, deformationSectorExteriorSymmetricLog ω D a (x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [deformationSectorExteriorSymmetricLog, Real.log_div (hω i).1.ne' (hω i).2.1.ne',
      Real.log_div (hω i).1.ne' (hω i).2.2.ne',
      Real.log_div (hω i).2.1.ne' (hω i).1.ne',
      Real.log_div (hω i).2.2.ne' (hω i).1.ne']
    ring
  change _ + _ = _
  rw [show deformationSectorLogRatio β ω c D a x = _ from hPlus,
    show deformationSectorLogRatio β ω c D (-a) x = _ from hMinus]
  linear_combination hJ + β * hP + hW

/-- Combine the finite paired algebra with the exterior cancellation identities. -/
theorem deformationSectorLogRatio_add_cost_of_exterior {n : ℕ} {D : CompactLipschitzDeformation} {β a : ℝ}
    (hβ : 0 ≤ β) (ha : |a| * (D.lip : ℝ) < 1) {ω : ℝ → ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (deformationMap D a (x i)) ∧
      0 < ω (deformationMap D (-a) (x i)))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞)
    (η : Configuration) (hη : ∀ᵐ u ∂η.measure, D.radius < |u|)
    (hExt : ∀ i, 0 ≤ deformationSectorExteriorSymmetricLog ω D a (x i) ∧
      ENNReal.ofReal (deformationSectorExteriorSymmetricLog ω D a (x i)) =
        ENNReal.ofReal β * ∫⁻ u, deformationPairCost D a (x i,u) ∂η.measure) :
    0 ≤ deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x ∧
      ENNReal.ofReal (deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x) =
        configurationDeformationCost β D a (η.add (Configuration.ofTuple x)) := by
  have hJ (i : Fin n) : 0 ≤ symmetricLogCost (a * deriv D.toFun (x i)) :=
    symmetricLogCost_nonneg (abs_mul_deriv_deformation_lt_one D ha (x i))
  have hP (i j : Fin n) :
      0 ≤ (if i < j then symmetricLogCost (a * deformationQuotient D (x i) (x j)) else 0) := by
    split_ifs
    · exact symmetricLogCost_nonneg (abs_mul_deformationQuotient_lt_one ha _ _)
    · exact le_rfl
  have hJs : 0 ≤ ∑ i, symmetricLogCost (a * deriv D.toFun (x i)) :=
    Finset.sum_nonneg fun i _ => hJ i
  have hPs : 0 ≤ ∑ i, ∑ j,
      if i < j then symmetricLogCost (a * deformationQuotient D (x i) (x j)) else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP i j
  have hEs : 0 ≤ ∑ i, deformationSectorExteriorSymmetricLog ω D a (x i) :=
    Finset.sum_nonneg fun i _ => (hExt i).1
  rw [deformationSectorLogRatio_add ha hx hω hc hctop]
  refine ⟨add_nonneg (add_nonneg hJs (mul_nonneg hβ hPs)) hEs, ?_⟩
  have hJe : ENNReal.ofReal (∑ i, symmetricLogCost (a * deriv D.toFun (x i))) =
      ∑ i, deformationJacobianCost D a (x i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hJ i)
  have hPe : ENNReal.ofReal (∑ i, ∑ j,
      if i < j then symmetricLogCost (a * deformationQuotient D (x i) (x j)) else 0) =
      ∑ i, ∑ j, if i < j then deformationPairCost D a (x i,x j) else 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hP i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hP i j)]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [deformationPairCost, ENNReal.ofReal_zero]
  have hEe : ENNReal.ofReal (∑ i, deformationSectorExteriorSymmetricLog ω D a (x i)) =
      ENNReal.ofReal β * ∑ i, ∫⁻ u, deformationPairCost D a (x i,u) ∂η.measure := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hExt i).1)]
    simp_rw [(hExt _).2]
    rw [Finset.mul_sum]
  rw [ENNReal.ofReal_add (add_nonneg hJs (mul_nonneg hβ hPs)) hEs,
    ENNReal.ofReal_add hJs (mul_nonneg hβ hPs), ENNReal.ofReal_mul hβ,
    hJe, hPe, hEe, configurationDeformationCost_add_ofTuple hβ η hη x]
  ring

/-- The local nonnegative paired logarithmic identity, v1 equations (12)--(13),
with every exterior cutoff-limit and positivity hypothesis explicit. -/
theorem deformationSectorLogRatio_add_cost {n : ℕ} {D : CompactLipschitzDeformation} {β a : ℝ}
    (hβ : 0 ≤ β) (ha : |a| * (D.lip : ℝ) < 1) (η : Configuration)
    (hη : η ∈ Configuration.Inside (deformationWindow D).carrierᶜ)
    (hzero : η.measure {0} = 0) {ω : ℝ → ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hxW : ∀ i, x i ∈ (deformationWindow D).carrier)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (deformationMap D a (x i)) ∧
      0 < ω (deformationMap D (-a) (x i)))
    (hlim₀ : ∀ i, Tendsto (exteriorWeightCutoff β η (x i)) atTop (𝓝 (ω (x i))))
    (hlimPlus : ∀ i, Tendsto (exteriorWeightCutoff β η (deformationMap D a (x i))) atTop
      (𝓝 (ω (deformationMap D a (x i)))))
    (hlimMinus : ∀ i, Tendsto (exteriorWeightCutoff β η (deformationMap D (-a) (x i))) atTop
      (𝓝 (ω (deformationMap D (-a) (x i)))))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    0 ≤ deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x ∧
      ENNReal.ofReal (deformationSectorLogRatio β ω c D a x + deformationSectorLogRatio β ω c D (-a) x) =
        configurationDeformationCost β D a (η.add (Configuration.ofTuple x)) := by
  have hηzero : η.measure (deformationWindow D).carrier = 0 := by
    simpa only [Configuration.Inside, mem_ofPred_eq, compl_compl] using hη
  have hηout : ∀ᵐ u ∂η.measure, u ∉ (deformationWindow D).carrier := by
    exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hηzero)
  have hηfar : ∀ᵐ u ∂η.measure, D.radius < |u| := by
    filter_upwards [hηout] with u hu
    by_contra hn
    have hu' := abs_le.mp (le_of_not_gt hn)
    exact hu ⟨by change -(D.radius + 1) < u; linarith [hu'.1],
      by change u < D.radius + 1; linarith [hu'.2]⟩
  have hφ : ∀ᵐ u ∂η.measure, D.toFun u = 0 :=
    hηfar.mono fun u hu => D.zero_off_radius u hu.le
  have hxnull (i : Fin n) : η.measure {x i} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (hxW i)) hηzero
  apply deformationSectorLogRatio_add_cost_of_exterior hβ ha hx hω hc hctop η hηfar
  intro i
  have hq : ∀ᵐ u ∂η.measure, |a * ((D.toFun (x i) - D.toFun u)/(x i-u))| < 1 :=
    ae_of_all _ fun u => abs_mul_deformationQuotient_lt_one ha (x i) u
  have he := exterior_log_ratio_cancellation hβ η D.toFun ω a (x i) hzero (hxnull i) hφ hq
    (hω i).1 (hω i).2.1 (by simpa only [deformationMap, neg_mul, ← sub_eq_add_neg] using (hω i).2.2)
    (hlim₀ i) (hlimPlus i) (by simpa only [deformationMap, neg_mul, ← sub_eq_add_neg] using hlimMinus i)
  simpa only [deformationSectorExteriorSymmetricLog, deformationMap, neg_mul, ← sub_eq_add_neg,
    deformationPairCost, deformationQuotient] using he

end SineBetaTailTriviality
end
