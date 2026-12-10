module

public import CollisionNoncollision.FactorialChart
public import SineBetaDLR.DilationLaws
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Positive scale transport for the actual multiplicity-bearing factorial
measures and the paper's factorial correlation convention. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- Componentwise dilation on a labelled tuple. -/
def tupleDilation (a : ℝ) {n : ℕ} (x : Tuple n) : Tuple n := fun i => a * x i

theorem measurable_tupleDilation (a : ℝ) (n : ℕ) : Measurable (tupleDilation a (n := n)) :=
  measurable_pi_iff.2 fun i => measurable_const.mul (measurable_pi_apply i)

theorem continuous_tupleDilation (a : ℝ) (n : ℕ) : Continuous (tupleDilation a (n := n)) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

/-- Dilation preserves every individual particle multiplicity. -/
theorem count_dilate_singleton (θ : Configuration) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (θ.dilate a ha).count {a * x} = θ.count {x} := by
  have hpre : (fun y : ℝ => a * y) ⁻¹' {a * x} = {x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨mul_left_cancel₀ ha.ne', congrArg (a * ·)⟩
  unfold SineBetaDLR.Configuration.count
  change ⌊((θ.measure.map (fun y => a * y)) {a * x}).toReal⌋₊ = _
  have hm : Measurable (fun y : ℝ => a * y) := by fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton _), hpre]

/-- The canonical labels retain their multiplicity number under dilation.
No simplicity or collision-free hypothesis is used. -/
def particleDilationEquiv (θ : Configuration) {a : ℝ} (ha : 0 < a) :
    Particle θ ≃ Particle (θ.dilate a ha) where
  toFun i := ⟨(a * i.val.1, i.val.2), by rw [count_dilate_singleton θ ha]; exact i.property⟩
  invFun j := ⟨(a⁻¹ * j.val.1, j.val.2), by
    have hh := count_dilate_singleton θ ha (a⁻¹ * j.val.1)
    have hax : a * (a⁻¹ * j.val.1) = j.val.1 := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [hax] at hh
    rw [← hh]
    exact j.property⟩
  left_inv i := by
    apply Subtype.ext
    apply Prod.ext
    · change a⁻¹ * (a * i.val.1) = i.val.1
      rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    · rfl
  right_inv j := by
    apply Subtype.ext
    apply Prod.ext
    · change a * (a⁻¹ * j.val.1) = j.val.1
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · rfl

@[simp] theorem position_particleDilationEquiv (θ : Configuration) {a : ℝ} (ha : 0 < a)
    (i : Particle θ) : position (particleDilationEquiv θ ha i) = a * position i := rfl

/-- Factorial measures commute with positive dilation, including all
ordered tuples of distinct labels occupying repeated positions. -/
theorem factorialMeasure_dilate (θ : Configuration) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    factorialMeasure (θ.dilate a ha) n =
      (factorialMeasure θ n).map (tupleDilation a) := by
  let e := (Equiv.refl (Fin n)).embeddingCongr (particleDilationEquiv θ ha)
  rw [factorialMeasure, ← Measure.sum_comp_equiv e, factorialMeasure,
    Measure.map_sum (measurable_tupleDilation a n).aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_dirac' (measurable_tupleDilation a n)]
  congr 1

/-- The ordinary Jacobian on the `n` labelled coordinates. -/
theorem map_tupleDilation_volume {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (volume : Measure (Tuple n)).map (tupleDilation a) =
      ENNReal.ofReal ((a ^ n)⁻¹) • volume := by
  change Measure.map (a • ·) volume = _
  have h := Measure.map_addHaar_smul (volume : Measure (Tuple n)) ha.ne'
  simpa [abs_of_pos (inv_pos.mpr (pow_pos ha n))] using h

/-- Change of variables by the inverse dilation. -/
theorem lintegral_tupleDilation_inv {a : ℝ} (ha : 0 < a) {n : ℕ}
    {f : Tuple n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (tupleDilation a⁻¹ x)) =
      ENNReal.ofReal (a ^ n) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_tupleDilation a⁻¹ n),
    map_tupleDilation_volume (inv_pos.mpr ha), inv_pow, inv_inv, lintegral_smul_measure]
  rfl

/-- Positive scalar dilation preserves local integrability of scalar functions. -/
theorem locallyIntegrable_comp_tupleDilation {a : ℝ} (ha : 0 < a) {n : ℕ}
    {f : Tuple n → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x => f (tupleDilation a x)) volume := by
  let e : Tuple n ≃ₜ Tuple n := Homeomorph.smulOfNeZero a ha.ne'
  apply (locallyIntegrable_map_homeomorph e).1
  change LocallyIntegrable f ((volume : Measure (Tuple n)).map (tupleDilation a))
  rw [map_tupleDilation_volume ha n]
  intro x
  obtain ⟨U, hU, hInt⟩ := hf x
  refine ⟨U, hU, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact hInt.smul_measure ENNReal.ofReal_ne_top

@[simp] theorem tupleDilation_inv_cancel {a : ℝ} (ha : 0 < a) {n : ℕ} (x : Tuple n) :
    tupleDilation a (tupleDilation a⁻¹ x) = x := by
  ext i
  simp [tupleDilation, ha.ne']

@[simp] theorem tupleDilation_cancel_inv {a : ℝ} (ha : 0 < a) {n : ℕ} (x : Tuple n) :
    tupleDilation a⁻¹ (tupleDilation a x) = x := by
  ext i
  simp [tupleDilation, ha.ne']

/-- Recover the unit-scale correlations when the raw law is its positive
configuration dilation. The factor is the full labelled-coordinate Jacobian. -/
theorem isCorrelation_of_dilate_map {μunit μraw : Law} {a : ℝ} (ha : 0 < a)
    (hmap : (μraw : Measure Configuration) =
      (μunit : Measure Configuration).map (fun θ => θ.dilate a ha))
    {n : ℕ} {ρraw : Tuple n → ℝ≥0} (hρ : IsCorrelation μraw n ρraw) :
    IsCorrelation μunit n (fun x => (NNReal.mk a ha.le) ^ n * ρraw (tupleDilation a x)) := by
  refine ⟨measurable_const.mul (hρ.1.comp (measurable_tupleDilation a n)), ?_, ?_, ?_⟩
  · convert (locallyIntegrable_comp_tupleDilation ha hρ.2.1).smul (a ^ n) using 1
    ext x
    simp [Pi.smul_apply, smul_eq_mul]
  · intro σ x
    have ht : tupleDilation a (x ∘ σ) = tupleDilation a x ∘ σ := rfl
    dsimp only
    rw [ht, hρ.2.2.1 σ]
  · intro f hf
    have hfi : Measurable (fun x => f (tupleDilation a⁻¹ x)) :=
      hf.comp (measurable_tupleDilation a⁻¹ n)
    have hc := hρ.2.2.2 _ hfi
    rw [hmap, lintegral_map (measurable_lintegral_factorialMeasure n hfi)
      (SineBetaDLR.Configuration.measurable_dilate ha)] at hc
    have hleft :
        (∫⁻ θ, ∫⁻ x, f (tupleDilation a⁻¹ x) ∂factorialMeasure (θ.dilate a ha) n
          ∂(μunit : Measure Configuration)) =
        ∫⁻ θ, ∫⁻ x, f x ∂factorialMeasure θ n ∂(μunit : Measure Configuration) := by
      apply lintegral_congr
      intro θ
      rw [factorialMeasure_dilate θ ha n,
        lintegral_map hfi (measurable_tupleDilation a n)]
      simp only [tupleDilation_cancel_inv ha]
    rw [hleft] at hc
    rw [hc]
    have hH : Measurable (fun x => f x * (ρraw (tupleDilation a x) : ℝ≥0∞)) :=
      hf.mul (hρ.1.coe_nnreal_ennreal.comp (measurable_tupleDilation a n))
    calc
      (∫⁻ x, f (tupleDilation a⁻¹ x) * (ρraw x : ℝ≥0∞)) =
          ENNReal.ofReal (a ^ n) * ∫⁻ x, f x * (ρraw (tupleDilation a x) : ℝ≥0∞) := by
        simpa only [tupleDilation_inv_cancel ha] using lintegral_tupleDilation_inv ha hH
      _ = ∫⁻ x, f x * ((NNReal.mk a ha.le) ^ n * ρraw (tupleDilation a x) : ℝ≥0) := by
        rw [← lintegral_const_mul _ hH]
        apply lintegral_congr
        intro x
        have hc : ENNReal.ofReal (a ^ n) = ((NNReal.mk a ha.le) ^ n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          simp [ENNReal.ofReal_pow ha.le]
        rw [hc, ENNReal.coe_mul]
        ac_rfl

/-- The same scale adapter with the raw law written as the actual probability
pushforward, so no separate law-identification premise is required. -/
theorem isCorrelation_of_dilate_pushforward {μunit : Law} {a : ℝ} (ha : 0 < a)
    {n : ℕ} {ρraw : Tuple n → ℝ≥0}
    (hρ : IsCorrelation (μunit.map (fun θ => θ.dilate a ha)) n ρraw) :
    IsCorrelation μunit n (fun x => (NNReal.mk a ha.le) ^ n * ρraw (tupleDilation a x)) :=
  isCorrelation_of_dilate_map ha rfl hρ

end
end CollisionNoncollision
