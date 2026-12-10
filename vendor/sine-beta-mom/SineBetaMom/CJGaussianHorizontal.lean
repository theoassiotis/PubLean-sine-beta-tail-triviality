module

public import SineBetaMom.CJHorizontalPathConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Prefix sums of independent paired coordinates after a coordinatewise
real transform. Dependence inside each pair is unrestricted. -/
noncomputable def cjGaussianHorizontalPartial {n : ℕ}
    (f : Fin n → (ℝ × ℝ) → ℝ) (k : ℕ) (z : Fin n → ℝ × ℝ) : ℝ :=
  ∑ j ∈ cjVerticalPrefixIndices n k, f j (z j)

theorem measurable_cjGaussianHorizontalPartial {n : ℕ}
    (f : Fin n → (ℝ × ℝ) → ℝ) (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    Measurable (cjGaussianHorizontalPartial f k) := by
  apply Finset.measurable_sum
  intro j _
  exact (hf j).comp (measurable_pi_apply j)

theorem measurableSet_cjGaussianHorizontalPartial_max {n : ℕ}
    (f : Fin n → (ℝ × ℝ) → ℝ) (hf : ∀ j, Measurable (f j)) (R : ℝ) :
    MeasurableSet {z | ∃ k ≤ n, R ≤ |cjGaussianHorizontalPartial f k z|} := by
  have hSet : {z | ∃ k ≤ n, R ≤ |cjGaussianHorizontalPartial f k z|} =
      ⋃ k : ℕ, {z | k ≤ n ∧ R ≤ |cjGaussianHorizontalPartial f k z|} := by ext z; simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ n
  · have hAbs : Measurable (fun z => |cjGaussianHorizontalPartial f k z|) := by
      simpa only [Real.norm_eq_abs] using (measurable_cjGaussianHorizontalPartial f hf k).norm
    simpa only [hk, true_and] using measurableSet_le measurable_const hAbs
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

/-- Product-row maximal estimate for centered real transforms of coupled
pairs. It is the finite Doob estimate with its exact variance sum. -/
theorem cjGaussianHorizontal_product_maximal {n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (f : Fin n → (ℝ × ℝ) → ℝ) (hf : ∀ j, Measurable (f j))
    (hL2 : ∀ j, MemLp (f j) 2 (κ j)) (hMean : ∀ j, (∫ a, f j a ∂κ j) = 0)
    {R : ℝ} (hR : 0 < R) :
    (Measure.pi κ) {z | ∃ k ≤ n, R ≤ |cjGaussianHorizontalPartial f k z|} ≤
      ENNReal.ofReal ((∑ j, ∫ a, f j a ^ (2 : ℕ) ∂κ j) / R ^ (2 : ℕ)) := by
  let μ (j : Fin n) := (κ j).map (f j)
  let _ (j : Fin n) : IsProbabilityMeasure (μ j) :=
    (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr inferInstance
  have hMap : MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun j => f j (z j))
      (Measure.pi κ) (Measure.pi μ) :=
    measurePreserving_pi _ _ (fun j => ⟨hf j, rfl⟩)
  have hL2μ (j : Fin n) : MemLp (fun x : ℝ => x) 2 (μ j) := by
    exact (memLp_map_measure_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) (μ j))
      (hf j).aemeasurable).mpr (by simpa only [Function.comp_def] using hL2 j)
  have hMeanμ (j : Fin n) : (∫ x, x ∂μ j) = 0 := by
    have h := integral_map (μ := κ j) (f := fun x : ℝ => x)
      (hf j).aemeasurable (by fun_prop)
    exact h.trans (hMean j)
  let c : Fin n → ℝ := fun _ => 1
  have hM := martingale_cjHorizontalPartial c (fun j => (hL2μ j).integrable (by norm_num)) hMeanμ
  have hMax := cjHorizontal_martingale_maximal hM
    (fun k => (memLp_cjHorizontalPartial c hL2μ k).integrable_sq) n hR
  rw [integral_cjHorizontalPartial_sq c hL2μ hMeanμ] at hMax
  have hFull : cjVerticalPrefixIndices n n = Finset.univ := by ext j; simp [cjVerticalPrefixIndices]
  rw [hFull] at hMax
  have hIntegral (j : Fin n) : (∫ x, x ^ (2 : ℕ) ∂μ j) = ∫ a, f j a ^ (2 : ℕ) ∂κ j :=
    integral_map (hf j).aemeasurable (by fun_prop)
  simp only [c, one_pow, one_mul, hIntegral] at hMax
  have hE : MeasurableSet {x : Fin n → ℝ | ∃ k ≤ n, R ≤ |cjHorizontalPartial c k x|} := by
    have hSet : {x : Fin n → ℝ | ∃ k ≤ n, R ≤ |cjHorizontalPartial c k x|} =
        ⋃ k : ℕ, {x | k ≤ n ∧ R ≤ |cjHorizontalPartial c k x|} := by ext x; simp
    rw [hSet]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n
    · have hPart : Measurable (cjHorizontalPartial c k) := by
        apply Finset.measurable_sum
        intro j _
        exact (measurable_pi_apply j).const_mul _
      have hAbs : Measurable (fun x => |cjHorizontalPartial c k x|) := by
        simpa only [Real.norm_eq_abs] using hPart.norm
      simpa only [hk, true_and] using measurableSet_le measurable_const hAbs
    · simp only [hk, false_and, ofPred_false]
      exact MeasurableSet.empty
  have hEvent := hMap.measure_preimage hE.nullMeasurableSet
  have hRep : {z : Fin n → ℝ × ℝ | ∃ k ≤ n, R ≤ |cjGaussianHorizontalPartial f k z|} =
      (fun z : Fin n → ℝ × ℝ => fun j => f j (z j)) ⁻¹'
        {x | ∃ k ≤ n, R ≤ |cjHorizontalPartial c k x|} := by
    ext z
    simp [cjGaussianHorizontalPartial, cjHorizontalPartial, c]
  rw [hRep, hEvent]
  exact hMax

/-- The literal horizontal difference driven by paired coordinates `(p,g)`. -/
noncomputable def cjGaussianHorizontalDifference {n : ℕ}
    (dclock c d : Fin n → ℝ) (k : ℕ) (z : Fin n → ℝ × ℝ) : ℝ :=
  cjGaussianHorizontalPartial
    (fun j a => Real.sqrt (dclock j) * (c j * a.1 - d j * a.2)) k z

end SineBetaMom

end
