module

public import SineBetaMom.CJVerticalPathProduct
import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace SineBetaMom

variable {E : Type*} [MeasurableSpace E]

/-- The shared observation of all coordinate pairs before a prefix endpoint. -/
def cjGaussianPairedPrefix (n k : ℕ) (x : Fin n → E) : cjVerticalPrefixIndices n k → E := fun j => x j

noncomputable def cjGaussianPairedFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → E)) where
  seq k := MeasurableSpace.comap (cjGaussianPairedPrefix n k) inferInstance
  mono' k l hkl := by
    let drop (x : cjVerticalPrefixIndices n l → E) (j : cjVerticalPrefixIndices n k) : E :=
      x ⟨j.val, by
        simp only [cjVerticalPrefixIndices, Finset.mem_filter, Finset.mem_univ, true_and] at *
        exact (Finset.mem_filter.mp j.property).2.trans_le hkl⟩
    have hd : Measurable drop := Measurable.of_eval fun j => measurable_pi_apply _
    change MeasurableSpace.comap (drop ∘ cjGaussianPairedPrefix n l) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hd.comap_le
  le' k := (Measurable.of_eval fun j => measurable_pi_apply j.val).comap_le

theorem measurable_cjGaussianPairedPrefix (n k : ℕ) : Measurable (cjGaussianPairedPrefix (E := E) n k) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

theorem measurable_cjGaussianPairedEval {n k : ℕ} {j : Fin n} (hj : j.val < k) :
    @Measurable (Fin n → E) E (cjGaussianPairedFiltration n k) _ (fun x => x j) :=
  (measurable_pi_apply (⟨j, by simp [cjVerticalPrefixIndices, hj]⟩ : cjVerticalPrefixIndices n k)).comp
    (comap_measurable (cjGaussianPairedPrefix n k))

/-- Product along the paper's half-open prefix, with the empty product equal to one. -/
noncomputable def cjGaussianPairedProduct {n : ℕ} (g : Fin n → E → ℝ) (k : ℕ) (x : Fin n → E) : ℝ :=
  ∏ j ∈ cjVerticalPrefixIndices n k, g j (x j)

theorem measurable_cjGaussianPairedProduct {n : ℕ} {g : Fin n → E → ℝ}
    (hg : ∀ j, Measurable (g j)) (k : ℕ) :
    @Measurable (Fin n → E) ℝ (cjGaussianPairedFiltration n k) _ (cjGaussianPairedProduct g k) := by
  apply Finset.measurable_prod
  intro j hj
  exact (hg j).comp (measurable_cjGaussianPairedEval (Finset.mem_filter.mp hj).2)

omit [MeasurableSpace E] in
theorem cjGaussianPairedProduct_eq_full {n : ℕ} (g : Fin n → E → ℝ) (k : ℕ) (x : Fin n → E) :
    cjGaussianPairedProduct g k x = ∏ j : Fin n, if j.val < k then g j (x j) else 1 := by
  simp [cjGaussianPairedProduct, cjVerticalPrefixIndices, Finset.prod_filter]

omit [MeasurableSpace E] in
theorem cjGaussianPairedProduct_succ {n k : ℕ} (hk : k < n) (g : Fin n → E → ℝ) (x : Fin n → E) :
    cjGaussianPairedProduct g (k + 1) x = cjGaussianPairedProduct g k x * g ⟨k, hk⟩ (x ⟨k, hk⟩) := by
  have hSet : cjVerticalPrefixIndices n (k + 1) = insert ⟨k, hk⟩ (cjVerticalPrefixIndices n k) := by
    ext j
    simp only [cjVerticalPrefixIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact Or.inr hj'
      · exact Or.inl (Fin.ext hj')
    · rintro (rfl | hj)
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt hj
  have hnot : (⟨k, hk⟩ : Fin n) ∉ cjVerticalPrefixIndices n k := by simp [cjVerticalPrefixIndices]
  rw [cjGaussianPairedProduct, hSet, Finset.prod_insert hnot]
  exact mul_comm _ _

omit [MeasurableSpace E] in
theorem cjGaussianPairedProduct_after {n k : ℕ} (hk : n ≤ k) (g : Fin n → E → ℝ) :
    cjGaussianPairedProduct g (k + 1) = cjGaussianPairedProduct g k := by
  funext x
  simp only [cjGaussianPairedProduct_eq_full]
  apply Finset.prod_congr rfl
  intro j _
  rw [ite_eq_left (j.isLt.trans_le (by omega)), ite_eq_left (j.isLt.trans_le hk)]

theorem integrable_cjGaussianPairedProduct {n : ℕ} {μ : Fin n → Measure E}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → E → ℝ}
    (hgi : ∀ j, Integrable (g j) (μ j)) (k : ℕ) :
    Integrable (cjGaussianPairedProduct g k) (Measure.pi μ) := by
  have he : cjGaussianPairedProduct g k = (fun x => ∏ j : Fin n, (fun z => if j.val < k then g j z else 1) (x j)) :=
    funext (cjGaussianPairedProduct_eq_full g k)
  rw [he]
  apply Integrable.fintype_prod (f := fun j z => if j.val < k then g j z else 1)
  intro j
  by_cases hj : j.val < k
  · simpa only [ite_eq_left hj] using hgi j
  · simpa only [ite_eq_right hj] using (integrable_const (μ := μ j) (1 : ℝ))

theorem integral_cjGaussianPairedProduct {n : ℕ} {μ : Fin n → Measure E}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → E → ℝ}
    (hgmean : ∀ j, (∫ x, g j x ∂μ j) = 1) (k : ℕ) :
    (∫ x, cjGaussianPairedProduct g k x ∂Measure.pi μ) = 1 := by
  simp_rw [cjGaussianPairedProduct_eq_full]
  change (∫ x, ∏ j : Fin n, (fun z => if j.val < k then g j z else 1) (x j) ∂Measure.pi μ) = 1
  rw [integral_fintype_prod_eq_prod (fun j z => if j.val < k then g j z else 1)]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j.val < k
  · simpa only [ite_eq_left hj] using hgmean j
  · simp [hj]

theorem cjGaussianPairedPrefix_indep_eval {n k : ℕ} (hk : k < n) (μ : Fin n → Measure E)
    [∀ j, IsProbabilityMeasure (μ j)] :
    IndepFun (cjGaussianPairedPrefix n k) (fun x : Fin n → E => x ⟨k, hk⟩) (Measure.pi μ) := by
  have hind : iIndepFun (fun j : Fin n => fun x : Fin n → E => x j) (Measure.pi μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hnot : (⟨k, hk⟩ : Fin n) ∉ cjVerticalPrefixIndices n k := by simp [cjVerticalPrefixIndices]
  have h := hind.indepFun_finset (cjVerticalPrefixIndices n k) {⟨k, hk⟩}
    (Finset.disjoint_singleton_right.mpr hnot) (fun j => measurable_pi_apply j)
  exact h.comp measurable_id (measurable_pi_apply (⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩ :
    ({⟨k, hk⟩} : Finset (Fin n))))

/-- Products of mean-one factors are martingales for the common filtration
of the whole pair coordinates. The two factors in a single coordinate
can be arbitrarily dependent. -/
theorem martingale_cjGaussianPairedProduct {n : ℕ} {μ : Fin n → Measure E}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → E → ℝ}
    (hg : ∀ j, Measurable (g j)) (hgi : ∀ j, Integrable (g j) (μ j))
    (hgmean : ∀ j, (∫ x, g j x ∂μ j) = 1) :
    Martingale (cjGaussianPairedProduct g) (cjGaussianPairedFiltration n) (Measure.pi μ) := by
  apply martingale_of_setIntegral_eq_succ
    (fun k => (measurable_cjGaussianPairedProduct hg k).stronglyMeasurable)
    (integrable_cjGaussianPairedProduct hgi)
  intro k A hA
  by_cases hk : k < n
  · have hAGlobal : MeasurableSet A := (cjGaussianPairedFiltration n).le k A hA
    have hF : @Measurable (Fin n → E) ℝ (cjGaussianPairedFiltration n k) _
        (A.indicator (cjGaussianPairedProduct g k)) := (measurable_cjGaussianPairedProduct hg k).indicator hA
    obtain ⟨F, hFm, hFe⟩ := hF.exists_eq_measurable_comp
    have hInd := (cjGaussianPairedPrefix_indep_eval hk μ).comp hFm (hg ⟨k, hk⟩)
    have hFactor := hInd.integral_mul_eq_mul_integral
      ((hFm.comp (measurable_cjGaussianPairedPrefix n k)).aestronglyMeasurable)
      (((hg ⟨k, hk⟩).comp (measurable_pi_apply (⟨k, hk⟩ : Fin n))).aestronglyMeasurable)
    have hMean : (∫ x : Fin n → E, g ⟨k, hk⟩ (x ⟨k, hk⟩) ∂Measure.pi μ) = 1 := by
      rw [integral_comp_eval (hg ⟨k, hk⟩).aestronglyMeasurable, hgmean]
    dsimp only [Function.comp_apply, Pi.mul_apply] at hFactor
    rw [hMean, mul_one] at hFactor
    rw [← integral_indicator hAGlobal, ← integral_indicator hAGlobal, hFe]
    dsimp only [Function.comp_apply]
    rw [← hFactor]
    congr 1
    funext x
    have hFe' := congrFun hFe x
    dsimp only [Function.comp_apply] at hFe'
    rw [← hFe']
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      exact (cjGaussianPairedProduct_succ hk g x).symm
    · simp only [indicator_of_notMem hx, zero_mul]
  · rw [cjGaussianPairedProduct_after (by omega : n ≤ k) g]

/-- The shared prefix product is square-integrable when each factor is. -/
theorem memLp_cjGaussianPairedProduct {n : ℕ} {μ : Fin n → Measure E}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → E → ℝ}
    (hg : ∀ j, Measurable (g j)) (hSq : ∀ j, MemLp (g j) 2 (μ j)) (k : ℕ) :
    MemLp (cjGaussianPairedProduct g k) 2 (Measure.pi μ) := by
  have hA : Measurable (cjGaussianPairedProduct g k) :=
    (measurable_cjGaussianPairedProduct hg k).mono ((cjGaussianPairedFiltration n).le k) le_rfl
  apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr
  have hI := integrable_cjGaussianPairedProduct
    (μ := μ) (g := fun j x => (g j x)^2) (fun j => (hSq j).integrable_sq) k
  convert hI using 1
  funext x
  simp only [cjGaussianPairedProduct, Finset.prod_pow]


end SineBetaMom

end
