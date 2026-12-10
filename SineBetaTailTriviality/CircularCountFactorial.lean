module

public import SineBetaMom.FiniteCorrelationBound
public import SineBetaMom.FiniteCountMoments
public import SineBetaMom.ReferenceMainResults
public import SineBetaTailTriviality.FactorialObservationTransfer
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR SineBetaMom

private theorem norm_characteristic_unitPoint_le (n : ℕ) (φ : Angles n) (t : ℝ) :
    ‖characteristic φ (unitPoint t)‖ ≤ (2 : ℝ) ^ n := by
  unfold characteristic
  rw [norm_prod]
  calc
    _ ≤ ∏ _ : Fin n, (2 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact (norm_sub_le _ _).trans_eq (by norm_num)
    _ = _ := by simp

private theorem continuous_circular_characteristic_rpow (n : ℕ) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun φ : Angles n => ‖characteristic φ (unitPoint t)‖ ^ s) :=
  (((continuous_characteristic n).comp
    (continuous_id.prodMk continuous_const)).norm.rpow_const (fun _ => Or.inr hs))

private theorem integrable_circular_characteristic_rpow {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun φ : Angles n => ‖characteristic φ (unitPoint t)‖ ^ s) (circularLaw β n) := by
  let := circularLaw_isProbabilityMeasure hβ n
  apply Integrable.of_bound (continuous_circular_characteristic_rpow n t hs).aestronglyMeasurable
    (((2 : ℝ) ^ n) ^ s)
  exact ae_of_all _ fun φ => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_characteristic_unitPoint_le n φ t) hs

/-- Rotation of every finite circular eigenangle sends an arbitrary circle
evaluation to the one-point moment at `1`. -/
theorem integral_circular_characteristic_eq_onePointMoment {β s : ℝ}
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (n : ℕ) (t : ℝ) :
    (∫ φ : Angles n, ‖characteristic φ (unitPoint t)‖ ^ s ∂circularLaw β n) =
      onePointMoment β (s / 2) n := by
  unfold onePointMoment
  rw [integral_circularLaw hβ, integral_circularLaw hβ]
  congr 1
  let f := fun φ : Angles n => circularWeight β φ * ‖characteristic φ (unitPoint t)‖ ^ s
  have hm : Measurable f := ((continuous_circularWeight hβ n).mul
    (continuous_circular_characteristic_rpow n t hs)).measurable
  change (∫ φ, f φ ∂anglesVolume n) = _
  rw [← integral_rotateAngles n t hm]
  simp [f, circularWeight_rotate, characteristic_rotate, show 2 * (s / 2) = s by ring]

/-- The remaining-particle moment after fixing `m` marks in the circular density. -/
noncomputable def circularRemainingMoment (β : ℝ) (n : ℕ) {m : ℕ} (x : Angles m) : ℝ :=
  ∫ φ : Angles n, ∏ j : Fin m, ‖characteristic φ (unitPoint (x j))‖ ^ β ∂circularLaw β n

/-- Equal-exponent finite Hölder followed by rotation bounds the mixed moment
by exactly one one-point moment, with no additional constant. -/
theorem circularRemainingMoment_le_onePointMoment {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    {m : ℕ} (hm : 0 < m) (x : Angles m) :
    circularRemainingMoment β n x ≤ onePointMoment β ((m : ℝ) * β / 2) n := by
  let g (j : Fin m) (φ : Angles n) : ℝ≥0∞ :=
    ENNReal.ofReal (‖characteristic φ (unitPoint (x j))‖ ^ (β * (m : ℝ)))
  let q : ℝ := (m : ℝ)⁻¹
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq : 0 ≤ q := inv_nonneg.mpr hmR.le
  have hSum : ∑ _ : Fin m, q = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hmR.ne'
  have hβm : 0 ≤ β * (m : ℝ) := mul_nonneg hβ hmR.le
  have hg (j : Fin m) : Measurable (g j) :=
    (continuous_circular_characteristic_rpow n (x j) hβm).measurable.ennreal_ofReal
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := circularLaw β n) Finset.univ
    (fun j _ => (hg j).aemeasurable) (p := fun _ => q) hSum (fun _ _ => hq)
  have hintegrable : Integrable
      (fun φ : Angles n => ∏ j : Fin m, ‖characteristic φ (unitPoint (x j))‖ ^ β)
      (circularLaw β n) := by
    let := circularLaw_isProbabilityMeasure hβ n
    apply Integrable.of_bound
      (continuous_finsetProd _ fun j _ => continuous_circular_characteristic_rpow n (x j) hβ).aestronglyMeasurable
      (∏ _ : Fin m, ((2 : ℝ) ^ n) ^ β)
    exact ae_of_all _ fun φ => by
      have hn (j : Fin m) : 0 ≤ ‖characteristic φ (unitPoint (x j))‖ ^ β :=
        Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hn j)]
      exact Finset.prod_le_prod₀ (fun j _ => hn j) (fun j _ =>
        Real.rpow_le_rpow (norm_nonneg _) (norm_characteristic_unitPoint_le n φ (x j)) hβ)
  have hLeft : (fun φ : Angles n => ∏ j : Fin m, g j φ ^ q) =
      fun φ => ENNReal.ofReal (∏ j : Fin m, ‖characteristic φ (unitPoint (x j))‖ ^ β) := by
    funext φ
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    change β * (m : ℝ) * (m : ℝ)⁻¹ = β
    rw [mul_assoc, mul_inv_cancel₀ hmR.ne', mul_one]
  have hRight (j : Fin m) : (∫⁻ φ, g j φ ∂circularLaw β n) =
      ENNReal.ofReal (onePointMoment β ((m : ℝ) * β / 2) n) := by
    dsimp only [g]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_circular_characteristic_rpow hβ n (x j) hβm)
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      integral_circular_characteristic_eq_onePointMoment hβ hβm, mul_comm β (m : ℝ)]
  rw [hLeft, ← ofReal_integral_eq_lintegral_ofReal hintegrable
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)] at hH
  simp_rw [hRight] at hH
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, show q * (m : ℝ) = 1 from inv_mul_cancel₀ hmR.ne', ENNReal.rpow_one] at hH
  have hNonneg : 0 ≤ onePointMoment β ((m : ℝ) * β / 2) n :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  exact (ENNReal.ofReal_le_ofReal_iff hNonneg).mp hH

/-- The periodic factorial marginal, with its exact combinatorial and
normalizing factors, before applying the Hölder bound. -/
theorem finiteCorrelationPeriodic_eq_circularRemainingMoment {β : ℝ} (hβ : 0 ≤ β)
    (N m : ℕ) (x : Angles m) :
    finiteCorrelationPeriodic β N m x =
      correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
        circularWeight β x * circularRemainingMoment β (N - m) x := by
  unfold finiteCorrelationPeriodic circularRemainingMoment
  rw [integral_circularLaw hβ]
  simp_rw [circularWeight_addCases, mul_assoc]
  rw [integral_const_mul]
  field_simp [(circularZ_pos hβ N).ne', (circularZ_pos hβ (N - m)).ne']

/-- Each unordered pair contributes one factor with exponent `β`. -/
noncomputable def circularCountRepulsionExponent (β : ℝ) (m : ℕ) : ℝ :=
  β * (m.choose 2 : ℝ)

theorem circularCountRepulsionExponent_eq (β : ℝ) (m : ℕ) :
    circularCountRepulsionExponent β m = β / 2 * (m : ℝ) * ((m : ℝ) - 1) := by
  unfold circularCountRepulsionExponent
  rw [Nat.cast_choose_two]
  ring

/-- The prefactor of the finite factorial density after absorbing the rank
power from the chord lengths. -/
noncomputable def circularCountFiniteCoefficient (β : ℝ) (N m : ℕ) : ℝ :=
  (correlationCombinatorialFactor N m * (circularZ β (N-m) / circularZ β N) *
    onePointMoment β ((m : ℝ) * β / 2) (N-m)) /
    (N : ℝ) ^ (circularCountRepulsionExponent β m + (m : ℝ))

theorem circularCountFiniteCoefficient_nonneg {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) :
    0 ≤ circularCountFiniteCoefficient β N m := by
  have hM : 0 ≤ onePointMoment β ((m : ℝ) * β / 2) (N - m) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  unfold circularCountFiniteCoefficient correlationCombinatorialFactor
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (circularZ_pos hβ _).le (circularZ_pos hβ _).le)) hM)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The checked fixed-order prefactor asymptotic, in this module's exact
normalization. This is the limit in `N`, with `m` fixed. -/
theorem tendsto_circularCountFiniteCoefficient {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Tendsto (fun N => circularCountFiniteCoefficient β N m) atTop
      (𝓝 (correlationConstantDysonProposal β m)) := by
  have hExponent : circularCountRepulsionExponent β m =
      β * (m : ℝ) / 2 * ((m : ℝ) - 1) := by
    rw [circularCountRepulsionExponent_eq]
    ring
  unfold circularCountFiniteCoefficient
  simp only [hExponent]
  exact tendsto_correlationPrefactor_of_onePoint hβ m
    (prove_lemma2_6 β ((m : ℝ) * β / 2) hβ (by positivity))

/-- Finite factorial-density bound with rescaled chord distances. The zero
extension outside the circular chart satisfies the same bound. -/
theorem finiteScaledCorrelation_le_circularCount_chords {β : ℝ} (hβ : 0 ≤ β)
    {N m : ℕ} (hm : 0 < m) (hN : 0 < N) (x : Angles m) :
    finiteScaledCorrelation β N m x ≤ circularCountFiniteCoefficient β N m *
      pairProduct (fun i j => scaledChord N (x i) (x j) ^ β) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold finiteScaledCorrelation
  by_cases hx : x ∈ Set.pi univ (fun _ : Fin m => spatialInterval N)
  · rw [indicator_of_mem hx, finiteCorrelationPeriodic_eq_circularRemainingMoment hβ]
    let a := correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N)
    let w := circularWeight β (fun i => x i / (N : ℝ))
    let M := onePointMoment β ((m : ℝ) * β / 2) (N - m)
    have ha : 0 ≤ a := by
      unfold a correlationCombinatorialFactor
      exact mul_nonneg (by positivity) (div_nonneg (circularZ_pos hβ _).le (circularZ_pos hβ _).le)
    calc
      (N : ℝ) ^ (-(m : ℝ)) * (a * w * circularRemainingMoment β (N - m) (fun i => x i / N))
          ≤ (N : ℝ) ^ (-(m : ℝ)) * (a * w * M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (circularRemainingMoment_le_onePointMoment hβ _ hm _)
                (mul_nonneg ha (circularWeight_nonneg _ _))) (Real.rpow_nonneg hNr.le _)
      _ = _ := by
        rw [← circularWeight_rescale]
        change _ = (a * M / (N : ℝ) ^ (circularCountRepulsionExponent β m + (m : ℝ))) *
          ((N : ℝ) ^ circularCountRepulsionExponent β m * w)
        rw [Real.rpow_add hNr, Real.rpow_neg hNr.le]
        field_simp [(Real.rpow_pos_of_pos hNr (circularCountRepulsionExponent β m)).ne',
          (Real.rpow_pos_of_pos hNr (m : ℝ)).ne']
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (circularCountFiniteCoefficient_nonneg hβ N m)
      (pairProduct_nonneg (fun i j _ => Real.rpow_nonneg (scaledChord_nonneg N (x i) (x j)) _))

theorem scaledChord_le_abs_difference {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    scaledChord N x y ≤ |x - y| := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [scaledChord_eq_two_mul_abs_sin]
  calc
    _ ≤ 2 * (N : ℝ) * |(x - y) / (2 * (N : ℝ))| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = _ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
      field_simp [hNr.ne']

/-- Removing the chords gives a uniform Euclidean Vandermonde bound. -/
theorem finiteScaledCorrelation_le_circularCount_vandermonde {β : ℝ} (hβ : 0 ≤ β)
    {N m : ℕ} (hm : 0 < m) (hN : 0 < N) (x : Angles m) :
    finiteScaledCorrelation β N m x ≤ circularCountFiniteCoefficient β N m *
      pairProduct (fun i j => |x i - x j| ^ β) := by
  apply (finiteScaledCorrelation_le_circularCount_chords hβ hm hN x).trans
  apply mul_le_mul_of_nonneg_left _ (circularCountFiniteCoefficient_nonneg hβ N m)
  exact pairProduct_le_of_nonneg (fun i j _ => Real.rpow_nonneg (scaledChord_nonneg N _ _) _)
    (fun i j _ => Real.rpow_le_rpow (scaledChord_nonneg N _ _) (scaledChord_le_abs_difference hN _ _) hβ)

private theorem circularPairProduct_const {m : ℕ} (c : ℝ) :
    pairProduct (fun _ _ : Fin m => c) = c ^ m.choose 2 := by
  classical
  unfold pairProduct
  rw [← Finset.prod_product Finset.univ Finset.univ
    (fun p : Fin m × Fin m => if p.1 < p.2 then c else 1)]
  simp only [← Finset.prod_filter, Finset.prod_const, Finset.card_product_filter_lt,
    Finset.card_univ, Fintype.card_fin]

theorem circularCountVandermonde_le_width {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b)
    {m : ℕ} (x : Angles m) (hx : ∀ i, x i ∈ Ioc a b) :
    pairProduct (fun i j => |x i - x j| ^ β) ≤ (b - a) ^ circularCountRepulsionExponent β m := by
  have hWidth : 0 ≤ b - a := sub_nonneg.mpr hab
  have hSub (i j : Fin m) : |x i - x j| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith only [(hx i).1, (hx j).2], by linarith only [(hx i).2, (hx j).1]⟩
  calc
    _ ≤ pairProduct (fun _ _ : Fin m => (b - a) ^ β) :=
      pairProduct_le_of_nonneg (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun i j _ => Real.rpow_le_rpow (abs_nonneg _) (hSub i j) hβ)
    _ = _ := by
      rw [circularPairProduct_const, ← Real.rpow_natCast, ← Real.rpow_mul hWidth]
      rfl

/-- The finite Hölder and rotation bound for marks in the raw interval `(a,b]`. -/
theorem finiteScaledCorrelation_le_circularCountCoefficient {β a b : ℝ} (hβ : 0 ≤ β)
    {N m : ℕ} (hm : 0 < m) (hN : 0 < N) (hab : a ≤ b) {x : Angles m}
    (hx : ∀ i, x i ∈ Ioc a b) :
    finiteScaledCorrelation β N m x ≤ circularCountFiniteCoefficient β N m *
      (b - a) ^ circularCountRepulsionExponent β m :=
  (finiteScaledCorrelation_le_circularCount_vandermonde hβ hm hN x).trans
    (mul_le_mul_of_nonneg_left (circularCountVandermonde_le_width hβ hab x hx)
      (circularCountFiniteCoefficient_nonneg hβ N m))

/-- The factorial measure of the same-set box is the corresponding falling
factorial count moment, keeping the natural-valued observable and its `ℝ≥0∞` cast. -/
theorem lintegral_finiteLabelCount_descFactorial_eq (β : ℝ) (N m : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ θ : Angles N, ((finiteLabelCount θ A).descFactorial m : ℝ≥0∞) ∂circularLaw β N) =
      finiteFactorialMeasure β N m (Set.pi univ (fun _ : Fin m => A)) := by
  classical
  let B := Set.pi univ (fun _ : Fin m => A)
  let x (e : Fin m ↪ Fin N) (θ : Angles N) : Angles m := fun i => (N : ℝ) * θ (e i)
  let I (e : Fin m ↪ Fin N) : Angles N → ℝ≥0∞ :=
    (x e ⁻¹' B).indicator (fun _ => 1)
  have hB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun _ _ => hA
  have hx (e : Fin m ↪ Fin N) : Measurable (x e) :=
    Measurable.of_eval fun i => (measurable_pi_apply (e i)).const_mul _
  have hStat (θ : Angles N) : ((finiteLabelCount θ A).descFactorial m : ℝ≥0∞) = ∑ e, I e θ := by
    rw [← ENNReal.ofReal_natCast, ← finiteFactorialSum_labelBoxIndicator, finiteFactorialSum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => labelBoxIndicator_nonneg _ _ _)]
    apply Finset.sum_congr rfl
    intro e _
    change ENNReal.ofReal (B.indicator (fun _ => 1) (x e θ)) = I e θ
    by_cases h : x e θ ∈ B <;> simp [I, h]
  simp_rw [hStat]
  rw [lintegral_finsetSum _ (fun e _ => measurable_const.indicator (hx e hB))]
  change _ = (∑ e : Fin m ↪ Fin N, (circularLaw β N).map (x e)) B
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (hx e) hB]
  change (∫⁻ θ, (x e ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) θ ∂circularLaw β N) = _
  rw [lintegral_indicator (hx e hB), lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- The finite raw count moment has exactly the remaining-particle coefficient
and one interval-length factor for every mark. -/
theorem lintegral_finiteLabelCount_descFactorial_le_circularCountCoefficient
    {β a b : ℝ} (hβ : 0 ≤ β) {N m : ℕ} (hm : 0 < m) (hN : m ≤ N) (hab : a < b) :
    (∫⁻ θ : Angles N, ((finiteLabelCount θ (Ioc a b)).descFactorial m : ℝ≥0∞) ∂circularLaw β N) ≤
      ENNReal.ofReal (circularCountFiniteCoefficient β N m *
        (b - a) ^ (circularCountRepulsionExponent β m + (m : ℝ))) := by
  let B := Set.pi univ (fun _ : Fin m => Ioc a b)
  let d := b - a
  let e := circularCountRepulsionExponent β m
  let C := circularCountFiniteCoefficient β N m
  have hd : 0 < d := sub_pos.mpr hab
  have hB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioc
  rw [lintegral_finiteLabelCount_descFactorial_eq _ _ _ measurableSet_Ioc,
    finiteFactorialMeasure_eq_withDensity hβ (hm.trans_le hN) hN, withDensity_apply _ hB]
  calc
    _ ≤ ∫⁻ _ : Angles m in B, ENNReal.ofReal (C * d ^ e) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Angles m))) hB] with x hx
      exact ENNReal.ofReal_le_ofReal (finiteScaledCorrelation_le_circularCountCoefficient hβ hm
        (hm.trans_le hN) hab.le (mem_univ_pi.mp hx))
    _ = ENNReal.ofReal (C * d ^ e) * (volume : Measure (Angles m)) B := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ = _ := by
      have hCd : 0 ≤ C * d ^ e :=
        mul_nonneg (circularCountFiniteCoefficient_nonneg hβ _ _) (Real.rpow_nonneg hd.le _)
      rw [show (volume : Measure (Angles m)) B = ENNReal.ofReal (d ^ m) by
        simp [B, d, Real.volume_pi_Ioc, ENNReal.ofReal_pow (sub_nonneg.mpr hab.le)],
        ← ENNReal.ofReal_mul hCd, ← Real.rpow_natCast, mul_assoc, ← Real.rpow_add hd]

/-- A pointwise limit of the raw chart densities has the same global
Vandermonde bound, with the exact fixed-order limiting coefficient. -/
theorem correlation_le_circularCount_vandermonde_of_tendsto {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (x : Angles m) {u : ℝ}
    (hu : Tendsto (fun N => finiteScaledCorrelation β N m x) atTop (𝓝 u)) :
    u ≤ correlationConstantDysonProposal β m * pairProduct (fun i j => |x i - x j| ^ β) := by
  apply le_of_tendsto_of_tendsto hu
    ((tendsto_circularCountFiniteCoefficient hβ m).mul_const _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact finiteScaledCorrelation_le_circularCount_vandermonde hβ.le hm hN x

private theorem finiteScaledIntervalCount_eq_finiteLabelCount {N : ℕ} (hN : 0 < N)
    {θ : Angles N} (hθ : Function.Injective θ) (a b : ℝ) :
    finiteScaledIntervalCount a b θ = (finiteLabelCount θ (Ioc a b) : ℝ≥0∞) := by
  classical
  let x : Fin N → ℝ := fun i => (N : ℝ) * θ i
  have hx : Function.Injective x := fun i j hij => hθ
    ((mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')) hij)
  have hRange : Set.range x ∩ Ioc a b = x '' {i | x i ∈ Ioc a b} := by aesop
  unfold finiteScaledIntervalCount
  change (Set.range x ∩ Ioc a b).encard.toENNReal = _
  rw [hRange, hx.encard_image, Set.encard_eq_coe_toFinset_card]
  simp [finiteLabelCount, x]

/-- The geometric-width factorial estimate on the actual raw Sineβ count.
The native circular coupling gives almost-sure eventual equality of the
half-open counts. Fatou transports the finite bounds with their exact N-limit. -/
theorem sineBeta_raw_lintegral_descFactorial_le_circularCountConstant (β : ℝ) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a < b) :
    (∫⁻ γ, (γ.count (Ioc a b)).descFactorial m
      ∂((sineBetaLaw β hβ : Measure Configuration).map (Configuration.dilate (2 * Real.pi) (by positivity)))) ≤
      ENNReal.ofReal (correlationConstantDysonProposal β m *
        (b - a) ^ (circularCountRepulsionExponent β m + (m : ℝ))) := by
  let μ := (OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw β hβ
    nativeZeroHPParameter : Measure OV.InterlacingArray)
  let A : Fin 1 → ℝ := fun _ => a
  let B : Fin 1 → ℝ := fun _ => b
  let G : (Fin 1 → ℝ≥0∞) → ℝ≥0∞ := fun v => (⌊(v 0).toReal⌋₊.descFactorial m : ℝ≥0∞)
  let F (γ : Configuration) : ℝ≥0∞ := (γ.count (Ioc a b)).descFactorial m
  let D : Configuration → Configuration := Configuration.dilate (2 * Real.pi) (by positivity)
  let X := nativeHuaPickrellCayleyRow
  let Y := nativeHuaPickrellCayleyBoundary
  let U := rawIocObservation A B
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ => (n.descFactorial m : ℝ≥0∞))).comp
    (ENNReal.measurable_toReal.comp (measurable_pi_apply (0 : Fin 1))).nat_floor
  have hF : Measurable F := (measurable_of_countable (fun n : ℕ => (n.descFactorial m : ℝ≥0∞))).comp
    (Configuration.measurable_count measurableSet_Ioc)
  have hD : Measurable D := Configuration.measurable_dilate (by positivity)
  have hU : Measurable U := measurable_rawIocObservation _ _
  have hY : Measurable Y := measurable_nativeHuaPickrellCayleyBoundary
  have hFD : Measurable (fun γ => F (D γ)) := hF.comp hD
  have hGX (γ : Configuration) : F (D γ) = G (U γ) := rfl
  have hExact : (fun ω => G (U (Y ω))) =ᵐ[μ]
      (fun ω => liminf (fun N => G (U (X N ω))) atTop) := by
    filter_upwards [native_rawIocObservation_eventually_exact β hβ A B] with ω hω
    have hEq : (fun N => G (U (X N ω))) =ᶠ[atTop] fun _ => G (U (Y ω)) :=
      hω.mono fun N hN => congrArg G hN
    exact (tendsto_const_nhds.congr' hEq.symm).liminf_eq.symm
  rw [lintegral_map hF hD]
  change (∫⁻ γ, F (D γ) ∂(sineBetaLaw β hβ : Measure Configuration)) ≤ _
  rw [← show μ.map Y = (sineBetaLaw β hβ : Measure Configuration) from rfl,
    lintegral_map hFD hY]
  simp_rw [hGX]
  rw [lintegral_congr_ae hExact]
  apply (lintegral_liminf_le (fun N => hG.comp (hU.comp (measurable_nativeHuaPickrellCayleyRow N)))).trans
  have hFinite (N : ℕ) (hN : 0 < N) :
      (∫⁻ ω, G (U (X N ω)) ∂μ) =
        ∫⁻ θ : Angles N, ((finiteLabelCount θ (Ioc a b)).descFactorial m : ℝ≥0∞) ∂circularLaw β N := by
    let V := finiteRawIocObservation (N := N) A B
    have hV : Measurable V := measurable_finiteRawIocObservation _ _ _ _
    calc
      _ = ∫⁻ γ, G (U γ) ∂μ.map (X N) :=
        (lintegral_map (hG.comp hU) (measurable_nativeHuaPickrellCayleyRow N)).symm
      _ = ∫⁻ z, G z ∂(circularLaw β N).map V := by
        rw [← lintegral_map hG hU, nativeHuaPickrellCayleyRow_law β hβ N,
          finite_raw_joint_count_law_eq hβ hN]
      _ = _ := by
        rw [lintegral_map hG hV]
        have hInj := ae_labelledCircularLaw_injective β N
        rw [labelledCircularLaw_eq_momentCircularLaw hβ N] at hInj
        apply lintegral_congr_ae
        filter_upwards [hInj] with θ hθ
        change (⌊(finiteScaledIntervalCount a b θ).toReal⌋₊.descFactorial m : ℝ≥0∞) = _
        rw [finiteScaledIntervalCount_eq_finiteLabelCount hN hθ]
        simp
  have hBounds : ∀ᶠ N in atTop, (∫⁻ ω, G (U (X N ω)) ∂μ) ≤
      ENNReal.ofReal (circularCountFiniteCoefficient β N m *
        (b - a) ^ (circularCountRepulsionExponent β m + (m : ℝ))) := by
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [hFinite N (hm.trans_le hN)]
    exact lintegral_finiteLabelCount_descFactorial_le_circularCountCoefficient hβ.le hm hN hab
  exact (Filter.liminf_le_liminf hBounds).trans_eq
    (ENNReal.tendsto_ofReal ((tendsto_circularCountFiniteCoefficient hβ m).mul_const _)).liminf_eq

/-- Unit-intensity form of the native count moment. The physical width in
the circular calculation is `2π` times the width of the unit-scale interval. -/
theorem sineBeta_lintegral_descFactorial_le_circularCountConstant (β : ℝ) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a < b) :
    (∫⁻ γ, (γ.count (Ioc a b)).descFactorial m ∂(sineBetaLaw β hβ : Measure Configuration)) ≤
      ENNReal.ofReal (correlationConstantDysonProposal β m *
        ((2 * Real.pi) * (b - a)) ^ (circularCountRepulsionExponent β m + (m : ℝ))) := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  let D : Configuration → Configuration := Configuration.dilate k hk
  have hCount (γ : Configuration) : (D γ).count (Ioc (k*a) (k*b)) = γ.count (Ioc a b) := by
    have h := rawIocObservation_apply (fun _ : Fin 1 => k*a) (fun _ => k*b) γ 0
    change (D γ).measure (Ioc (k*a) (k*b)) = γ.measure (Ioc (k*a/k) (k*b/k)) at h
    rw [mul_div_cancel_left₀ _ hk.ne', mul_div_cancel_left₀ _ hk.ne',
      (D γ).measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc _ _),
      γ.measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc _ _)] at h
    exact_mod_cast h
  have hM : Measurable (fun γ : Configuration => ((γ.count (Ioc (k*a) (k*b))).descFactorial m : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n.descFactorial m : ℝ≥0∞))).comp
      (Configuration.measurable_count measurableSet_Ioc)
  have hD : Measurable D := Configuration.measurable_dilate hk
  have h := sineBeta_raw_lintegral_descFactorial_le_circularCountConstant β hβ hm
    (mul_lt_mul_of_pos_left hab hk)
  change (∫⁻ γ, (γ.count (Ioc (k*a) (k*b))).descFactorial m
    ∂((sineBetaLaw β hβ : Measure Configuration).map D)) ≤ _ at h
  rw [lintegral_map hM hD] at h
  simp_rw [hCount] at h
  simpa only [← mul_sub, k] using h

/-- The same global bound holds for the fixed, checked limiting density
formula of Theorem 1.8. -/
theorem correlationFormula_le_circularCount_vandermonde {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hζ : IsZeta P ζ) (x : Angles m) :
    correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x ≤
      correlationConstantDysonProposal β m * pairProduct (fun i j => |x i - x j| ^ β) := by
  have hRef := liValkoSecularReference_of_pointwiseDeterminant
    (liValkoPointwiseDeterminantReference_of_sharp
      (liValkoPointwiseSecularReference_of_operatorAndPhase liValkoOperatorAndPhaseReference_checked)
        prove_theorem2_11)
  have hCoupling := jacobiZetaCouplingExistence_of_liValkoSecularReference hRef
    realZeroCartwrightFactorization_checked prove_phaseCountLawUnique prove_theorem2_11
  obtain ⟨C⟩ := hCoupling β ((m : ℝ) * β / 2) hβ (by positivity) P ζ hP hζ
  exact correlation_le_circularCount_vandermonde_of_tendsto hβ hm x
    (tendsto_finiteScaledCorrelation_of_coupling hm hβ C prove_theorem2_11 prove_lemma2_6 hP hζ x)

/-- The bound controls the full mean factorial measure of native raw Sineβ
on arbitrary Borel tests, through the checked equality of observation laws. -/
theorem sineBeta_raw_mean_factorial_le_circularCount_vandermonde (β : ℝ) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (S : PhaseModel) (hS : IsPhaseModel S β 0) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2 * Real.pi) (by positivity))).bind
        (fun γ => observationFactorialKernel m γ.measure) ≤
      volume.withDensity (fun x : Angles m => ENNReal.ofReal
        (correlationConstantDysonProposal β m * pairProduct (fun i j => |x i - x j| ^ β))) := by
  obtain ⟨P, ζ, hP, hζ⟩ := zetaExistence_checked β ((m : ℝ) * β / 2) hβ (by positivity)
  rw [sineBeta_raw_mean_factorial_eq_correlationFormula β hβ hm S P ζ hS hP hζ]
  exact withDensity_mono (ae_of_all _ fun x =>
    ENNReal.ofReal_le_ofReal (correlationFormula_le_circularCount_vandermonde hβ hm P ζ hP hζ x))

end SineBetaTailTriviality

end
