module

public import SineBetaTailTriviality.SectorLogRatio
public import SineBetaTailTriviality.ShiftJacobian
public import SineBetaTailTriviality.ExteriorCancellation
public import SineBetaTailTriviality.CampbellCost
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

theorem abs_mul_cutoffQuotient_lt_one {R a : ℝ} (ha : |a| < R) (x y : ℝ) :
    |a * cutoffQuotient R x y| < 1 := by
  have hR := (abs_nonneg a).trans_lt ha
  calc
    _ ≤ |a| * (1 / R) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_cutoffQuotient_le hR x y) (abs_nonneg a)
    _ < 1 := by rw [mul_one_div, div_lt_one hR]; exact ha

/-- Each signed pair-distance ratio is the reciprocal of its difference factor. -/
theorem log_shift_pair_ratio {R a x y : ℝ} (ha : |a| < R) (hxy : x ≠ y) :
    Real.log (|x - y| / |shiftMap R a x - shiftMap R a y|) =
      -Real.log (1 + a * cutoffQuotient R x y) := by
  have hpos : 0 < 1 + a * cutoffQuotient R x y := by
    linarith [(abs_lt.mp (abs_mul_cutoffQuotient_lt_one ha x y)).1]
  have hfactor : shiftMap R a x - shiftMap R a y =
      (x - y) * (1 + a * cutoffQuotient R x y) := by
    unfold shiftMap cutoffQuotient
    field_simp
    ring
  rw [hfactor, abs_mul, abs_of_pos hpos]
  have he : |x - y| / (|x - y| * (1 + a * cutoffQuotient R x y)) =
      (1 + a * cutoffQuotient R x y)⁻¹ := by
    field_simp [(abs_pos.mpr (sub_ne_zero.mpr hxy)).ne', hpos.ne']
  rw [he, Real.log_inv]

/-- Pair the signs before taking estimates. -/
theorem log_shift_pair_ratio_add {R a x y : ℝ} (ha : |a| < R) (hxy : x ≠ y) :
    Real.log (|x - y| / |shiftMap R a x - shiftMap R a y|) +
      Real.log (|x - y| / |shiftMap R (-a) x - shiftMap R (-a) y|) =
        symmetricLogCost (a * cutoffQuotient R x y) := by
  rw [log_shift_pair_ratio ha hxy,
    log_shift_pair_ratio ((abs_neg a).trans_lt ha) hxy,
    symmetricLogCost_eq_neg_log_add_neg_log (abs_mul_cutoffQuotient_lt_one ha x y)]
  simp only [neg_mul, ← sub_eq_add_neg]

/-- The exact sector log ratio at the original tuple and its signed image. -/
noncomputable def sectorShiftLogRatio {n : ℕ} (β : ℝ) (ω : ℝ → ℝ) (c : ℝ≥0∞)
    (R a : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (((c * labelledGibbsWeight β ω x / tupleJacobian (shiftDerivative R a) x) /
    (c * labelledGibbsWeight β ω (fun i => shiftMap R a (x i)))).toReal)

/-- The same exact ratio written with the measurable tuple transport. -/
theorem sectorShiftLogRatio_eq_tupleTransport {n : ℕ} (β : ℝ) (ω : ℝ → ℝ)
    (c : ℝ≥0∞) {R a : ℝ} (ha : |a| < R) (x : Fin n → ℝ) :
    sectorShiftLogRatio β ω c R a x =
      Real.log (((c * labelledGibbsWeight β ω x / tupleJacobian (shiftDerivative R a) x) /
        (c * labelledGibbsWeight β ω (tupleTransport (shiftHomeomorph R a ha) n x))).toReal) := by
  have he : tupleTransport (shiftHomeomorph R a ha) n x = fun i => shiftMap R a (x i) := by
    funext i
    simp only [tupleTransport_apply, shiftHomeomorph_apply]
  rw [he]
  rfl

/-- The one-body part left after the two signed sector logarithms are added. -/
noncomputable def sectorExteriorSymmetricLog (ω : ℝ → ℝ) (R a z : ℝ) : ℝ :=
  -Real.log (ω (shiftMap R a z) / ω z) - Real.log (ω (shiftMap R (-a) z) / ω z)

/-- The finite algebraic cancellation in v1 equations (12)--(13). -/
theorem sectorShiftLogRatio_add {n : ℕ} {β R a : ℝ} (ha : |a| < R)
    {ω : ℝ → ℝ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (shiftMap R a (x i)) ∧
      0 < ω (shiftMap R (-a) (x i)))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x =
      (∑ i, symmetricLogCost (a * cutoffDerivative R (x i))) +
        β * (∑ i, ∑ j, if i < j then symmetricLogCost (a * cutoffQuotient R (x i) (x j)) else 0) +
        ∑ i, sectorExteriorSymmetricLog ω R a (x i) := by
  have haMinus : |-a| < R := (abs_neg a).trans_lt ha
  have hPlus := log_sector_density_ratio (y := fun i => shiftMap R a (x i)) β hx ((strictMono_shiftMap ha).injective.comp hx)
    (fun i => (hω i).1) (fun i => (hω i).2.1) (fun i => shiftDerivative_pos ha (x i)) hc hctop
  have hMinus := log_sector_density_ratio (y := fun i => shiftMap R (-a) (x i)) β hx ((strictMono_shiftMap haMinus).injective.comp hx)
    (fun i => (hω i).1) (fun i => (hω i).2.2) (fun i => shiftDerivative_pos haMinus (x i)) hc hctop
  have hJ : -(∑ i, Real.log (shiftDerivative R a (x i))) -
      (∑ i, Real.log (shiftDerivative R (-a) (x i))) =
      ∑ i, symmetricLogCost (a * cutoffDerivative R (x i)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [symmetricLogCost_eq_neg_log_add_neg_log (abs_mul_cutoffDerivative_lt_one ha (x i))]
    simp only [shiftDerivative, neg_mul, ← sub_eq_add_neg]
  have hP : (∑ i, ∑ j, if i < j then
      Real.log (|x i - x j| / |shiftMap R a (x i) - shiftMap R a (x j)|) else 0) +
      (∑ i, ∑ j, if i < j then
      Real.log (|x i - x j| / |shiftMap R (-a) (x i) - shiftMap R (-a) (x j)|) else 0) =
      ∑ i, ∑ j, if i < j then symmetricLogCost (a * cutoffQuotient R (x i) (x j)) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact log_shift_pair_ratio_add ha (hx.ne hij.ne)
    · simp
  have hW : (∑ i, Real.log (ω (x i) / ω (shiftMap R a (x i)))) +
      (∑ i, Real.log (ω (x i) / ω (shiftMap R (-a) (x i)))) =
      ∑ i, sectorExteriorSymmetricLog ω R a (x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sectorExteriorSymmetricLog, Real.log_div (hω i).1.ne' (hω i).2.1.ne',
      Real.log_div (hω i).1.ne' (hω i).2.2.ne',
      Real.log_div (hω i).2.1.ne' (hω i).1.ne',
      Real.log_div (hω i).2.2.ne' (hω i).1.ne']
    ring
  change _ + _ = _
  rw [show sectorShiftLogRatio β ω c R a x = _ from hPlus,
    show sectorShiftLogRatio β ω c R (-a) x = _ from hMinus]
  linear_combination hJ + β * hP + hW

/-- Combine the finite paired algebra with the exterior cancellation identities. -/
theorem sectorShiftLogRatio_add_cost_of_exterior {n : ℕ} {β R a : ℝ}
    (hβ : 0 ≤ β) (ha : |a| < R) {ω : ℝ → ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (shiftMap R a (x i)) ∧
      0 < ω (shiftMap R (-a) (x i)))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞)
    (η : Configuration) (hη : ∀ᵐ u ∂η.measure, 2 * R ≤ |u|)
    (hExt : ∀ i, 0 ≤ sectorExteriorSymmetricLog ω R a (x i) ∧
      ENNReal.ofReal (sectorExteriorSymmetricLog ω R a (x i)) =
        ENNReal.ofReal β * ∫⁻ u, pairCost R a (x i,u) ∂η.measure) :
    0 ≤ sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x ∧
      ENNReal.ofReal (sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x) =
        configurationSymmetricCost β R a (η.add (Configuration.ofTuple x)) := by
  have hR := (abs_nonneg a).trans_lt ha
  have hJ (i : Fin n) : 0 ≤ symmetricLogCost (a * cutoffDerivative R (x i)) :=
    symmetricLogCost_nonneg (abs_mul_cutoffDerivative_lt_one ha (x i))
  have hP (i j : Fin n) :
      0 ≤ (if i < j then symmetricLogCost (a * cutoffQuotient R (x i) (x j)) else 0) := by
    split_ifs
    · exact symmetricLogCost_nonneg (abs_mul_cutoffQuotient_lt_one ha _ _)
    · exact le_rfl
  have hJs : 0 ≤ ∑ i, symmetricLogCost (a * cutoffDerivative R (x i)) :=
    Finset.sum_nonneg fun i _ => hJ i
  have hPs : 0 ≤ ∑ i, ∑ j,
      if i < j then symmetricLogCost (a * cutoffQuotient R (x i) (x j)) else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP i j
  have hEs : 0 ≤ ∑ i, sectorExteriorSymmetricLog ω R a (x i) :=
    Finset.sum_nonneg fun i _ => (hExt i).1
  rw [sectorShiftLogRatio_add ha hx hω hc hctop]
  refine ⟨add_nonneg (add_nonneg hJs (mul_nonneg hβ hPs)) hEs, ?_⟩
  have hJe : ENNReal.ofReal (∑ i, symmetricLogCost (a * cutoffDerivative R (x i))) =
      ∑ i, jacobianCost R a (x i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hJ i)
  have hPe : ENNReal.ofReal (∑ i, ∑ j,
      if i < j then symmetricLogCost (a * cutoffQuotient R (x i) (x j)) else 0) =
      ∑ i, ∑ j, if i < j then pairCost R a (x i,x j) else 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hP i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hP i j)]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp only [pairCost, ENNReal.ofReal_zero]
  have hEe : ENNReal.ofReal (∑ i, sectorExteriorSymmetricLog ω R a (x i)) =
      ENNReal.ofReal β * ∑ i, ∫⁻ u, pairCost R a (x i,u) ∂η.measure := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hExt i).1)]
    simp_rw [(hExt _).2]
    rw [Finset.mul_sum]
  rw [ENNReal.ofReal_add (add_nonneg hJs (mul_nonneg hβ hPs)) hEs,
    ENNReal.ofReal_add hJs (mul_nonneg hβ hPs), ENNReal.ofReal_mul hβ,
    hJe, hPe, hEe, configurationSymmetricCost_add_ofTuple hβ hR η hη x]
  ring

/-- The local nonnegative paired logarithmic identity, v1 equations (12)--(13),
with every exterior cutoff-limit and positivity hypothesis explicit. -/
theorem sectorShiftLogRatio_add_cost {n : ℕ} {β R a : ℝ}
    (hβ : 0 ≤ β) (ha : |a| < R) (η : Configuration)
    (hη : η ∈ Configuration.Inside (shiftWindow R).carrierᶜ)
    (hzero : η.measure {0} = 0) {ω : ℝ → ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hxW : ∀ i, x i ∈ (shiftWindow R).carrier)
    (hω : ∀ i, 0 < ω (x i) ∧ 0 < ω (shiftMap R a (x i)) ∧
      0 < ω (shiftMap R (-a) (x i)))
    (hlim₀ : ∀ i, Tendsto (exteriorWeightCutoff β η (x i)) atTop (𝓝 (ω (x i))))
    (hlimPlus : ∀ i, Tendsto (exteriorWeightCutoff β η (shiftMap R a (x i))) atTop
      (𝓝 (ω (shiftMap R a (x i)))))
    (hlimMinus : ∀ i, Tendsto (exteriorWeightCutoff β η (shiftMap R (-a) (x i))) atTop
      (𝓝 (ω (shiftMap R (-a) (x i)))))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    0 ≤ sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x ∧
      ENNReal.ofReal (sectorShiftLogRatio β ω c R a x + sectorShiftLogRatio β ω c R (-a) x) =
        configurationSymmetricCost β R a (η.add (Configuration.ofTuple x)) := by
  have hR := (abs_nonneg a).trans_lt ha
  have hηzero : η.measure (shiftWindow R).carrier = 0 := by
    simpa only [Configuration.Inside, mem_ofPred_eq, compl_compl] using hη
  have hηout : ∀ᵐ u ∂η.measure, u ∉ (shiftWindow R).carrier := by
    exact ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hηzero)
  have hηfar : ∀ᵐ u ∂η.measure, 2 * R ≤ |u| := by
    filter_upwards [hηout] with u hu
    by_contra hn
    have hu' := abs_lt.mp (lt_of_not_ge hn)
    exact hu ⟨by change -(2 * R + 1) < u; linarith [hu'.1],
      by change u < 2 * R + 1; linarith [hu'.2]⟩
  have hφ : ∀ᵐ u ∂η.measure, cutoff R u = 0 :=
    hηfar.mono fun u hu => cutoff_eq_zero hR hu
  have hxnull (i : Fin n) : η.measure {x i} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (hxW i)) hηzero
  apply sectorShiftLogRatio_add_cost_of_exterior hβ ha hx hω hc hctop η hηfar
  intro i
  have he := exterior_cutoff_log_ratio_cancellation hβ hR ha η ω (x i) hzero (hxnull i) hφ
    (hω i).1 (hω i).2.1 (by simpa only [shiftMap, neg_mul, ← sub_eq_add_neg] using (hω i).2.2)
    (hlim₀ i) (hlimPlus i) (by simpa only [shiftMap, neg_mul, ← sub_eq_add_neg] using hlimMinus i)
  simpa only [sectorExteriorSymmetricLog, shiftMap, neg_mul, ← sub_eq_add_neg] using he

end SineBetaTailTriviality
end
