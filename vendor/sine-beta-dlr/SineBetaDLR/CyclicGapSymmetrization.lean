module

public import SineBetaDLR.CyclicGapTransport
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Cyclic rotation of a finite gap vector. -/
def cyclicGapRotate {n : ℕ} [NeZero n] (k : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x (i + k)

/-- The same cyclic rotation applied to both coordinates of a coupling. -/
def cyclicGapPairRotate {n : ℕ} [NeZero n] (k : Fin n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (cyclicGapRotate k p.1, cyclicGapRotate k p.2)

theorem measurable_cyclicGapRotate {n : ℕ} [NeZero n] (k : Fin n) :
    Measurable (cyclicGapRotate k) :=
  Measurable.of_eval (fun i => measurable_pi_apply (i + k))

theorem measurable_cyclicGapPairRotate {n : ℕ} [NeZero n] (k : Fin n) :
    Measurable (cyclicGapPairRotate k) :=
  ((measurable_cyclicGapRotate k).comp measurable_fst).prodMk
    ((measurable_cyclicGapRotate k).comp measurable_snd)

@[simp] theorem cyclicGapRotate_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    cyclicGapRotate 0 x = x := by ext i; simp [cyclicGapRotate]

theorem cyclicGapRotate_add {n : ℕ} [NeZero n] (k l : Fin n) (x : Fin n → ℝ) :
    cyclicGapRotate k (cyclicGapRotate l x) = cyclicGapRotate (k + l) x := by
  ext i
  simp [cyclicGapRotate, add_assoc]

theorem cyclicGapPairRotate_comp {n : ℕ} [NeZero n] (k l : Fin n) :
    cyclicGapPairRotate k ∘ cyclicGapPairRotate l = cyclicGapPairRotate (k + l) := by
  ext p i <;> simp only [Function.comp_apply, cyclicGapPairRotate, cyclicGapRotate, add_assoc]

/-- The average of a coupling under simultaneous cyclic rotations. -/
def cyclicGapSymmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, μ.map (cyclicGapPairRotate k)

private theorem inv_card_mul_card {n : ℕ} [NeZero n] : (n : ℝ≥0∞)⁻¹ * n = 1 :=
  ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (by finiteness)

/-- Cyclic averaging preserves total mass, without any finiteness premise. -/
theorem cyclicGapSymmetrize_univ {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) :
    cyclicGapSymmetrize μ univ = μ univ := by
  rw [cyclicGapSymmetrize, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.map_apply (measurable_cyclicGapPairRotate _) MeasurableSet.univ,
    preimage_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_card_mul_card, one_mul]

theorem isProbabilityMeasure_cyclicGapSymmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (cyclicGapSymmetrize μ) := by
  constructor
  rw [cyclicGapSymmetrize_univ, measure_univ]

/-- Probability-law form of the cyclic average of a given coupling. -/
def cyclicGapSymmetrizeProbability {n : ℕ} [NeZero n]
    (P : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ))) :
    ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ⟨cyclicGapSymmetrize (P : Measure _), isProbabilityMeasure_cyclicGapSymmetrize _⟩

/-- The averaged coupling is invariant under every simultaneous cyclic shift. -/
theorem cyclicGapSymmetrize_invariant {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (l : Fin n) :
    (cyclicGapSymmetrize μ).map (cyclicGapPairRotate l) = cyclicGapSymmetrize μ := by
  rw [cyclicGapSymmetrize, Measure.map_smul _ (measurable_cyclicGapPairRotate l).aemeasurable,
    Measure.map_finset_sum (measurable_cyclicGapPairRotate l).aemeasurable]
  congr 1
  simp_rw [Measure.map_map (measurable_cyclicGapPairRotate l) (measurable_cyclicGapPairRotate _),
    cyclicGapPairRotate_comp]
  exact Equiv.sum_comp (Equiv.addLeft l) (fun k : Fin n => μ.map (cyclicGapPairRotate k))

/-- Cyclic averaging preserves a cyclic-invariant first marginal. -/
theorem cyclicGapSymmetrize_fst {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (α : Measure (Fin n → ℝ))
    (hμ : μ.map Prod.fst = α) (hα : ∀ k : Fin n, α.map (cyclicGapRotate k) = α) :
    (cyclicGapSymmetrize μ).map Prod.fst = α := by
  have he (k : Fin n) : (μ.map (cyclicGapPairRotate k)).map Prod.fst = α := by
    rw [Measure.map_map measurable_fst (measurable_cyclicGapPairRotate k)]
    change μ.map (cyclicGapRotate k ∘ Prod.fst) = α
    rw [← Measure.map_map (measurable_cyclicGapRotate k) measurable_fst, hμ, hα k]
  rw [cyclicGapSymmetrize, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_finset_sum measurable_fst.aemeasurable]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext s hs
  simp only [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, inv_card_mul_card, one_mul]

/-- Cyclic averaging preserves a cyclic-invariant second marginal. -/
theorem cyclicGapSymmetrize_snd {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (β : Measure (Fin n → ℝ))
    (hμ : μ.map Prod.snd = β) (hβ : ∀ k : Fin n, β.map (cyclicGapRotate k) = β) :
    (cyclicGapSymmetrize μ).map Prod.snd = β := by
  have he (k : Fin n) : (μ.map (cyclicGapPairRotate k)).map Prod.snd = β := by
    rw [Measure.map_map measurable_snd (measurable_cyclicGapPairRotate k)]
    change μ.map (cyclicGapRotate k ∘ Prod.snd) = β
    rw [← Measure.map_map (measurable_cyclicGapRotate k) measurable_snd, hμ, hβ k]
  rw [cyclicGapSymmetrize, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_finset_sum measurable_snd.aemeasurable]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext s hs
  simp only [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, inv_card_mul_card, one_mul]

/-- The nonnegative ratio cost of one paired gap coordinate. -/
def cyclicGapCoordinateCost {n : ℕ} (i : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (gapRatioCost (p.2 i / p.1 i))

/-- The sum of paired-coordinate ratio costs. On positive gap vectors this is
the usual total cost of Section 8. -/
def cyclicGapTotalCost {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0∞ :=
  ∑ i, cyclicGapCoordinateCost i p

theorem measurable_cyclicGapCoordinateCost {n : ℕ} (i : Fin n) :
    Measurable (cyclicGapCoordinateCost i) :=
  (measurable_gapRatioCost.comp
    (((measurable_pi_apply i).comp measurable_snd).div
      ((measurable_pi_apply i).comp measurable_fst))).ennreal_ofReal

theorem measurable_cyclicGapTotalCost {n : ℕ} : Measurable (@cyclicGapTotalCost n) :=
  Finset.measurable_fun_sum _ (fun i _hi => measurable_cyclicGapCoordinateCost i)

@[simp] theorem cyclicGapCoordinateCost_rotate {n : ℕ} [NeZero n] (i k : Fin n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    cyclicGapCoordinateCost i (cyclicGapPairRotate k p) = cyclicGapCoordinateCost (i + k) p := rfl

theorem cyclicGapTotalCost_rotate {n : ℕ} [NeZero n] (k : Fin n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    cyclicGapTotalCost (cyclicGapPairRotate k p) = cyclicGapTotalCost p := by
  simp only [cyclicGapTotalCost, cyclicGapCoordinateCost_rotate]
  exact Equiv.sum_comp (Equiv.addRight k) (fun i => cyclicGapCoordinateCost i p)

/-- Integration against the finite cyclic average. -/
theorem lintegral_cyclicGapSymmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂cyclicGapSymmetrize μ) =
      (n : ℝ≥0∞)⁻¹ * ∑ k : Fin n, ∫⁻ p, F (cyclicGapPairRotate k p) ∂μ := by
  rw [cyclicGapSymmetrize, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact lintegral_map hF (measurable_cyclicGapPairRotate k)

/-- Simultaneous rotation preserves expected total ratio cost exactly. -/
theorem lintegral_cyclicGapTotalCost_symmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) :
    (∫⁻ p, cyclicGapTotalCost p ∂cyclicGapSymmetrize μ) = ∫⁻ p, cyclicGapTotalCost p ∂μ := by
  rw [lintegral_cyclicGapSymmetrize μ _ measurable_cyclicGapTotalCost]
  simp_rw [cyclicGapTotalCost_rotate]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_card_mul_card, one_mul]

/-- Every coordinate has the averaged original coordinate cost. -/
theorem lintegral_cyclicGapCoordinateCost_symmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (i : Fin n) :
    (∫⁻ p, cyclicGapCoordinateCost i p ∂cyclicGapSymmetrize μ) =
      (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, ∫⁻ p, cyclicGapCoordinateCost j p ∂μ := by
  rw [lintegral_cyclicGapSymmetrize μ _ (measurable_cyclicGapCoordinateCost i)]
  simp_rw [cyclicGapCoordinateCost_rotate]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => ∫⁻ p, cyclicGapCoordinateCost j p ∂μ)

/-- Equation (67) to (68): the one-coordinate expected cost is exactly `1/n`
of the expected total cost. -/
theorem lintegral_cyclicGapCoordinateCost_eq_total_div {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (i : Fin n) :
    (∫⁻ p, cyclicGapCoordinateCost i p ∂cyclicGapSymmetrize μ) =
      (∫⁻ p, cyclicGapTotalCost p ∂cyclicGapSymmetrize μ) / n := by
  rw [lintegral_cyclicGapCoordinateCost_symmetrize, lintegral_cyclicGapTotalCost_symmetrize]
  change (n : ℝ≥0∞)⁻¹ * (∑ j : Fin n, ∫⁻ p, cyclicGapCoordinateCost j p ∂μ) =
    (∫⁻ p, ∑ j : Fin n, cyclicGapCoordinateCost j p ∂μ) / n
  rw [lintegral_finsetSum _ (fun j hj => measurable_cyclicGapCoordinateCost j), ENNReal.div_eq_inv_mul]

/-- Positive support for a pair of gap vectors. -/
def cyclicGapPairPositive {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ i, 0 < p.1 i ∧ 0 < p.2 i

theorem measurableSet_cyclicGapPairPositive {n : ℕ} :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | cyclicGapPairPositive p} := by
  simp only [cyclicGapPairPositive, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)))

theorem cyclicGapPairPositive_rotate {n : ℕ} [NeZero n] (k : Fin n)
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : cyclicGapPairPositive p) :
    cyclicGapPairPositive (cyclicGapPairRotate k p) := fun i => hp (i + k)

/-- Cyclic averaging retains positive-gap support. -/
theorem ae_cyclicGapPairPositive_symmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (hpos : ∀ᵐ p ∂μ, cyclicGapPairPositive p) :
    ∀ᵐ p ∂cyclicGapSymmetrize μ, cyclicGapPairPositive p := by
  change ∀ᵐ p ∂((n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, μ.map (cyclicGapPairRotate k)), cyclicGapPairPositive p
  refine Measure.ae_smul_measure ?_ ((n : ℝ≥0∞)⁻¹)
  rw [ae_finsetSum_measure_iff]
  intro k hk
  rw [ae_map_iff (measurable_cyclicGapPairRotate k).aemeasurable measurableSet_cyclicGapPairPositive]
  filter_upwards [hpos] with p hp
  exact cyclicGapPairPositive_rotate k hp

/-- On the positive gap sector, the nonnegative cost agrees with the real sum
used in the paper. -/
theorem cyclicGapTotalCost_eq_ofReal_sum {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : cyclicGapPairPositive p) :
    cyclicGapTotalCost p = ENNReal.ofReal (∑ i : Fin n, gapRatioCost (p.2 i / p.1 i)) := by
  exact (ENNReal.ofReal_sum_of_nonneg (fun i hi => gapRatioCost_nonneg (div_pos (hp i).2 (hp i).1))).symm

/-- Expected total real ratio cost is unchanged on the positive gap sector. -/
theorem lintegral_ofReal_sum_gapRatioCost_symmetrize {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (hpos : ∀ᵐ p ∂μ, cyclicGapPairPositive p) :
    (∫⁻ p, ENNReal.ofReal (∑ i : Fin n, gapRatioCost (p.2 i / p.1 i)) ∂cyclicGapSymmetrize μ) =
      ∫⁻ p, ENNReal.ofReal (∑ i : Fin n, gapRatioCost (p.2 i / p.1 i)) ∂μ := by
  calc
    _ = ∫⁻ p, cyclicGapTotalCost p ∂cyclicGapSymmetrize μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_cyclicGapPairPositive_symmetrize μ hpos] with p hp
      exact (cyclicGapTotalCost_eq_ofReal_sum hp).symm
    _ = ∫⁻ p, cyclicGapTotalCost p ∂μ := lintegral_cyclicGapTotalCost_symmetrize μ
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with p hp
      exact cyclicGapTotalCost_eq_ofReal_sum hp

/-- The source-facing one-coordinate cost formula with the original coupling's
total real ratio cost on the right-hand side. -/
theorem lintegral_gapRatioCost_coordinate_eq_sum_div {n : ℕ} [NeZero n]
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (hpos : ∀ᵐ p ∂μ, cyclicGapPairPositive p) (i : Fin n) :
    (∫⁻ p, ENNReal.ofReal (gapRatioCost (p.2 i / p.1 i)) ∂cyclicGapSymmetrize μ) =
      (∫⁻ p, ENNReal.ofReal (∑ j : Fin n, gapRatioCost (p.2 j / p.1 j)) ∂μ) / n := by
  change (∫⁻ p, cyclicGapCoordinateCost i p ∂cyclicGapSymmetrize μ) = _
  rw [lintegral_cyclicGapCoordinateCost_eq_total_div, lintegral_cyclicGapTotalCost_symmetrize]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hpos] with p hp
  exact cyclicGapTotalCost_eq_ofReal_sum hp

end
end SineBetaDLR
end
