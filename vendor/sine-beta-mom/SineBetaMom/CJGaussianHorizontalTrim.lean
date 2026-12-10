module

public import SineBetaMom.CJGaussianHorizontalUniform
public import SineBetaMom.CJGaussianClock

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Selecting any injective finite subrow preserves its exact independent
product law. This permits compact-prefix trimming before invoking L² bounds. -/
theorem measurePreserving_cjGaussianHorizontal_select {m n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)] (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun j => z (e j))
      (Measure.pi κ) (Measure.pi fun j => κ (e j)) := by
  have hInd : iIndepFun (fun j : Fin n => fun z : Fin n → ℝ × ℝ => z j) (Measure.pi κ) := by
    simpa only [id_eq] using (iIndepFun_pi (μ := κ) (X := fun _ => id) (fun _ => measurable_id.aemeasurable))
  have hSel := hInd.precomp e.injective
  have hLaw := hSel.hasLaw_pi (fun j => (measurePreserving_eval κ (e j)).hasLaw)
  exact ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hLaw.map_eq⟩

/-- The first m coordinates, embedded without changing their original ranks. -/
def cjGaussianHorizontalPrefixEmbedding {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n where
  toFun := Fin.castLE hmn
  inj' := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun a : Fin n => a.val) hij

/-- A trimmed row still uses the original finite size n in its shapes. -/
theorem cjGaussianHorizontalPrefixEmbedding_shape (β : ℝ) {m n : ℕ} (hmn : m ≤ n) (j : Fin m) :
    finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc =
      β * ((n - j.val : ℕ) : ℝ) / 2 := by
  rw [finiteVerblunskyShape_castSucc]
  rfl

/-- Lower bounds on the remaining rank give the uniform positive shape
needed to exclude the unsafe low-rank Pearson strip. -/
theorem cjGaussianHorizontalPrefixEmbedding_shape_ge {β : ℝ} (hβ : 0 < β)
    {m n L : ℕ} (hmn : m ≤ n) (hRem : L ≤ n - m) (j : Fin m) :
    β * (L : ℝ) / 2 ≤ finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc := by
  rw [cjGaussianHorizontalPrefixEmbedding_shape]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ hβ.le
  exact_mod_cast (show L ≤ n - j.val by omega)

/-- Independent vertical environments can be retained while trimming just
the coupled horizontal row. -/
theorem measurePreserving_cjGaussianHorizontal_select_product {Y : Type*} [MeasurableSpace Y]
    {η : Measure Y} [IsProbabilityMeasure η] {m n : ℕ}
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)] (e : Fin m ↪ Fin n) :
    MeasurePreserving (fun a : Y × (Fin n → ℝ × ℝ) => (a.1, fun j => a.2 (e j)))
      (η.prod (Measure.pi κ)) (η.prod (Measure.pi fun j => κ (e j))) := by
  have h := (MeasurePreserving.id η).prod (measurePreserving_cjGaussianHorizontal_select κ e)
  convert h using 1
  funext a
  rfl

end SineBetaMom

end
