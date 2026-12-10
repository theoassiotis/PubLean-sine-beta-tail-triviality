module

public import SineBetaMom.CJVerticalPathMaximal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace SineBetaMom

def cjVerticalPrefixIndices (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val < k)

def cjVerticalPrefix (n k : ℕ) (x : Fin n → ℝ) : cjVerticalPrefixIndices n k → ℝ := fun j => x j

noncomputable def cjVerticalFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℝ)) where
  seq k := MeasurableSpace.comap (cjVerticalPrefix n k) inferInstance
  mono' k l hkl := by
    let drop (x : cjVerticalPrefixIndices n l → ℝ) (j : cjVerticalPrefixIndices n k) : ℝ :=
      x ⟨j.val, by
        simp only [cjVerticalPrefixIndices, Finset.mem_filter, Finset.mem_univ, true_and] at *
        exact (Finset.mem_filter.mp j.property).2.trans_le hkl⟩
    have hd : Measurable drop := Measurable.of_eval fun j => measurable_pi_apply _
    change MeasurableSpace.comap (drop ∘ cjVerticalPrefix n l) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hd.comap_le
  le' k := (Measurable.of_eval fun j => measurable_pi_apply j.val).comap_le

theorem measurable_cjVerticalPrefix (n k : ℕ) : Measurable (cjVerticalPrefix n k) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

theorem measurable_cjVerticalEval {n k : ℕ} {j : Fin n} (hj : j.val < k) :
    @Measurable (Fin n → ℝ) ℝ (cjVerticalFiltration n k) _ (fun x => x j) :=
  (measurable_pi_apply (⟨j, by simp [cjVerticalPrefixIndices, hj]⟩ : cjVerticalPrefixIndices n k)).comp
    (comap_measurable (cjVerticalPrefix n k))

noncomputable def cjVerticalProduct {n : ℕ} (g : Fin n → ℝ → ℝ) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j ∈ cjVerticalPrefixIndices n k, g j (x j)

theorem measurable_cjVerticalProduct {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ j, Measurable (g j)) (k : ℕ) :
    @Measurable (Fin n → ℝ) ℝ (cjVerticalFiltration n k) _ (cjVerticalProduct g k) := by
  apply Finset.measurable_prod
  intro j hj
  exact (hg j).comp (measurable_cjVerticalEval (Finset.mem_filter.mp hj).2)

theorem cjVerticalProduct_eq_full {n : ℕ} (g : Fin n → ℝ → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    cjVerticalProduct g k x = ∏ j : Fin n, if j.val < k then g j (x j) else 1 := by
  simp [cjVerticalProduct, cjVerticalPrefixIndices, Finset.prod_filter]

theorem cjVerticalProduct_succ {n k : ℕ} (hk : k < n) (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    cjVerticalProduct g (k + 1) x = cjVerticalProduct g k x * g ⟨k, hk⟩ (x ⟨k, hk⟩) := by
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
  rw [cjVerticalProduct, hSet, Finset.prod_insert hnot]
  exact mul_comm _ _

theorem cjVerticalProduct_after {n k : ℕ} (hk : n ≤ k) (g : Fin n → ℝ → ℝ) :
    cjVerticalProduct g (k + 1) = cjVerticalProduct g k := by
  funext x
  simp only [cjVerticalProduct_eq_full]
  apply Finset.prod_congr rfl
  intro j _
  rw [ite_eq_left (j.isLt.trans_le (by omega)), ite_eq_left (j.isLt.trans_le hk)]

theorem integrable_cjVerticalProduct {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → ℝ → ℝ}
    (hgi : ∀ j, Integrable (g j) (μ j)) (k : ℕ) :
    Integrable (cjVerticalProduct g k) (Measure.pi μ) := by
  have he : cjVerticalProduct g k = (fun x => ∏ j : Fin n, (fun z => if j.val < k then g j z else 1) (x j)) :=
    funext (cjVerticalProduct_eq_full g k)
  rw [he]
  apply Integrable.fintype_prod (f := fun j z => if j.val < k then g j z else 1)
  intro j
  by_cases hj : j.val < k
  · simpa only [ite_eq_left hj] using hgi j
  · simpa only [ite_eq_right hj] using (integrable_const (μ := μ j) (1 : ℝ))

theorem integral_cjVerticalProduct {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → ℝ → ℝ}
    (hgmean : ∀ j, (∫ x, g j x ∂μ j) = 1) (k : ℕ) :
    (∫ x, cjVerticalProduct g k x ∂Measure.pi μ) = 1 := by
  simp_rw [cjVerticalProduct_eq_full]
  change (∫ x, ∏ j : Fin n, (fun z => if j.val < k then g j z else 1) (x j) ∂Measure.pi μ) = 1
  rw [integral_fintype_prod_eq_prod (fun j z => if j.val < k then g j z else 1)]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j.val < k
  · simpa only [ite_eq_left hj] using hgmean j
  · simp [hj]

theorem cjVerticalPrefix_indep_eval {n k : ℕ} (hk : k < n) (μ : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] :
    IndepFun (cjVerticalPrefix n k) (fun x : Fin n → ℝ => x ⟨k, hk⟩) (Measure.pi μ) := by
  have hind : iIndepFun (fun j : Fin n => fun x : Fin n → ℝ => x j) (Measure.pi μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hnot : (⟨k, hk⟩ : Fin n) ∉ cjVerticalPrefixIndices n k := by simp [cjVerticalPrefixIndices]
  have h := hind.indepFun_finset (cjVerticalPrefixIndices n k) {⟨k, hk⟩}
    (Finset.disjoint_singleton_right.mpr hnot) (fun j => measurable_pi_apply j)
  exact h.comp measurable_id (measurable_pi_apply (⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩ :
    ({⟨k, hk⟩} : Finset (Fin n))))

/-- Normalized finite products of independent integrable factors form a
martingale. No estimate or source law is assumed here. -/
theorem martingale_cjVerticalProduct {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {g : Fin n → ℝ → ℝ}
    (hg : ∀ j, Measurable (g j)) (hgi : ∀ j, Integrable (g j) (μ j))
    (hgmean : ∀ j, (∫ x, g j x ∂μ j) = 1) :
    Martingale (cjVerticalProduct g) (cjVerticalFiltration n) (Measure.pi μ) := by
  apply martingale_of_setIntegral_eq_succ
    (fun k => (measurable_cjVerticalProduct hg k).stronglyMeasurable)
    (integrable_cjVerticalProduct hgi)
  intro k A hA
  by_cases hk : k < n
  · have hAGlobal : MeasurableSet A := (cjVerticalFiltration n).le k A hA
    have hF : @Measurable (Fin n → ℝ) ℝ (cjVerticalFiltration n k) _
        (A.indicator (cjVerticalProduct g k)) := (measurable_cjVerticalProduct hg k).indicator hA
    obtain ⟨F, hFm, hFe⟩ := hF.exists_eq_measurable_comp
    have hInd := (cjVerticalPrefix_indep_eval hk μ).comp hFm (hg ⟨k, hk⟩)
    have hFactor := hInd.integral_mul_eq_mul_integral
      ((hFm.comp (measurable_cjVerticalPrefix n k)).aestronglyMeasurable)
      (((hg ⟨k, hk⟩).comp (measurable_pi_apply (⟨k, hk⟩ : Fin n))).aestronglyMeasurable)
    have hMean : (∫ x : Fin n → ℝ, g ⟨k, hk⟩ (x ⟨k, hk⟩) ∂Measure.pi μ) = 1 := by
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
    · simp only [indicator_of_mem hx, Pi.mul_apply, Function.comp_apply]
      exact (cjVerticalProduct_succ hk g x).symm
    · simp only [indicator_of_notMem hx, Pi.mul_apply, zero_mul]
  · rw [cjVerticalProduct_after (by omega : n ≤ k) g]

end SineBetaMom

end
