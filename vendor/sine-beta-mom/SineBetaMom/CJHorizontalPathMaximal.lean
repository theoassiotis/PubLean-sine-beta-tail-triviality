module

public import SineBetaMom.CJHorizontalPathMartingale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Conditional Jensen supplies the nonnegative square submartingale needed
for an L² maximal estimate. Square integrability is an explicit hypothesis. -/
theorem cjHorizontal_square_submartingale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hSq : ∀ k, Integrable (fun ω => M k ω ^ (2 : ℕ)) μ) :
    Submartingale (fun k ω => M k ω ^ (2 : ℕ)) ℱ μ := by
  refine ⟨?_, ?_, hSq⟩
  · intro k
    convert (hM.stronglyAdapted k).mul (hM.stronglyAdapted k) using 1
    funext ω
    exact pow_two (M k ω)
  · intro i j hij
    have hInt : Integrable (fun ω => ‖M j ω‖ ^ (2 : ℝ)) μ := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hSq j
    have hJ := Integrable.norm_condExp_rpow_le (μ := μ) (m := ℱ i) (f := M j)
      (p := 2) (by norm_num) hInt
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hJ
    filter_upwards [hM.condExp_ae_eq hij, hJ] with ω hEq hBound
    simpa only [hEq] using hBound

/-- Finite Doob L² estimate, in the event form needed by the horizontal
path. It is proved from the checked weak maximal inequality. -/
theorem cjHorizontal_martingale_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hSq : ∀ k, Integrable (fun ω => M k ω ^ (2 : ℕ)) μ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) :
    μ {ω | ∃ k ≤ n, R ≤ |M k ω|} ≤
      ENNReal.ofReal ((∫ ω, M n ω ^ (2 : ℕ) ∂μ) / R ^ (2 : ℕ)) := by
  have hSub := cjHorizontal_square_submartingale hM hSq
  let epsilon : NNReal := ⟨R ^ (2 : ℕ), sq_nonneg R⟩
  have h := maximal_ineq hSub (fun k ω => sq_nonneg (M k ω))
    (ε := epsilon) n
  have hSet : {ω | R ^ (2 : ℕ) ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => M k ω ^ (2 : ℕ))} =
      {ω | ∃ k ≤ n, R ≤ |M k ω|} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
    apply exists_congr
    intro k
    have hEq : R ^ (2 : ℕ) ≤ M k ω ^ (2 : ℕ) ↔ R ≤ |M k ω| := by
      simpa only [sq_abs] using sq_le_sq₀ hR.le (abs_nonneg (M k ω))
    rw [hEq]
  change (epsilon : ℝ≥0∞) * μ _ ≤ ENNReal.ofReal _ at h
  have hScalar : (epsilon : ℝ) = R ^ (2 : ℕ) := rfl
  rw [hScalar, hSet] at h
  have hcoe : (epsilon : ℝ≥0∞) = ENNReal.ofReal (R ^ (2 : ℕ)) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [hcoe] at h
  have hIntegral : (∫ ω in {ω | ∃ k ≤ n, R ≤ |M k ω|}, M n ω ^ (2 : ℕ) ∂μ) ≤
      ∫ ω, M n ω ^ (2 : ℕ) ∂μ :=
    setIntegral_le_integral (hSq n) (Eventually.of_forall fun ω => sq_nonneg _)
  have hb := h.trans (ENNReal.ofReal_le_ofReal hIntegral)
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  simpa only [mul_comm] using hb

/-- A reverse tail is a difference of two forward prefixes. This harmless
factor four avoids introducing an artificial terminal L² assumption. -/
theorem cjHorizontal_martingale_tail_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hSq : ∀ k, Integrable (fun ω => M k ω ^ (2 : ℕ)) μ)
    (n : ℕ) {R : ℝ} (hR : 0 < R) :
    μ {ω | ∃ k ≤ n, R ≤ |M n ω - M k ω|} ≤
      ENNReal.ofReal (4 * (∫ ω, M n ω ^ (2 : ℕ) ∂μ) / R ^ (2 : ℕ)) := by
  have hSub : {ω | ∃ k ≤ n, R ≤ |M n ω - M k ω|} ⊆
      {ω | ∃ k ≤ n, R / 2 ≤ |M k ω|} := by
    rintro ω ⟨k, hk, hTail⟩
    by_cases hn : R / 2 ≤ |M n ω|
    · exact ⟨n, le_rfl, hn⟩
    · refine ⟨k, hk, ?_⟩
      have hTri := abs_sub (M n ω) (M k ω)
      linarith
  refine (measure_mono hSub).trans ((cjHorizontal_martingale_maximal hM hSq n
    (show 0 < R / 2 by linarith)).trans_eq ?_)
  congr 1
  field_simp
  ring

/-- Exact deterministic-vertical Pearson bulk estimate. The shape condition
must be imposed only on the retained bulk coordinates, excluding unsafe last steps. -/
theorem cjHorizontal_pearson_tail_maximal {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) {R : ℝ} (hR : 0 < R) :
    (Measure.pi fun j => cjPearsonLaw (m j))
      {z | ∃ k ≤ n, R ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ENNReal.ofReal (4 * (∑ j, c j ^ (2 : ℕ) / (2 * m j - 3)) / R ^ (2 : ℕ)) := by
  let _ (j : Fin n) := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ m j by linarith [hm j])
  have hL2 (j : Fin n) : MemLp (fun x : ℝ => x) 2 (cjPearsonLaw (m j)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_cjPearson_pow (by linarith [hm j]) 2 (by norm_num; exact hm j))
  have hM := martingale_cjHorizontalPartial c
    (fun j => integrable_cjPearson_id (show 1 < m j by linarith [hm j]))
    (fun j => integral_cjPearson_id (m j))
  have h := cjHorizontal_martingale_tail_maximal hM
    (fun k => (memLp_cjHorizontalPartial c hL2 k).integrable_sq) n hR
  rw [integral_cjHorizontalPartial_sq_pearson m c hm] at h
  simpa only [cjVerticalPrefixIndices, Finset.filter_true_of_mem (fun (j : Fin n) _ => j.isLt)] using h

end SineBetaMom

end
