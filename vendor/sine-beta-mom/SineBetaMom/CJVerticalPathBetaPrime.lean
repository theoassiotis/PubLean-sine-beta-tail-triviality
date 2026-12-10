module

public import SineBetaMom.CJVerticalPathProduct

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace SineBetaMom

/-- The exact Fact 31 normalizing moment, with no asymptotic replacement. -/
noncomputable def cjVerticalMoment (s t r : ℝ) : ℝ :=
  Real.Gamma (s + r) * Real.Gamma (t - r) / (Real.Gamma s * Real.Gamma t)

theorem cjVerticalMoment_pos {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) : 0 < cjVerticalMoment s t r := by
  unfold cjVerticalMoment
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))

theorem ae_cjBetaPrime_pos (s t : ℝ) : ∀ᵐ x ∂cjBetaPrimeLaw s t, 0 < x := by
  have hac : cjBetaPrimeLaw s t ≪ volume.restrict (Ioi (0 : ℝ)) :=
    withDensity_absolutelyContinuous _ _
  exact hac.ae_le (ae_restrict_mem measurableSet_Ioi)

noncomputable def cjVerticalPowerFactor (s t r x : ℝ) : ℝ :=
  |x| ^ r / cjVerticalMoment s t r

theorem measurable_cjVerticalPowerFactor (s t r : ℝ) :
    Measurable (cjVerticalPowerFactor s t r) := by
  unfold cjVerticalPowerFactor
  fun_prop

theorem integrable_cjVerticalPowerFactor {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) :
    Integrable (cjVerticalPowerFactor s t r) (cjBetaPrimeLaw s t) := by
  apply Integrable.div_const
  apply (integrable_cjBetaPrime_rpow hs ht hr₁ hr₂).congr
  filter_upwards [ae_cjBetaPrime_pos s t] with x hx
  rw [abs_of_pos hx]

theorem integral_cjVerticalPowerFactor {s t r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr₁ : -s < r) (hr₂ : r < t) :
    (∫ x, cjVerticalPowerFactor s t r x ∂cjBetaPrimeLaw s t) = 1 := by
  unfold cjVerticalPowerFactor
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  have he : (∫ x, |x| ^ r ∂cjBetaPrimeLaw s t) = cjVerticalMoment s t r := by
    unfold cjVerticalMoment
    rw [← integral_cjBetaPrime_rpow hs ht hr₁ hr₂]
    apply integral_congr_ae
    filter_upwards [ae_cjBetaPrime_pos s t] with x hx
    rw [abs_of_pos hx]
  rw [he, mul_inv_cancel₀ (cjVerticalMoment_pos hs ht hr₁ hr₂).ne']

noncomputable def cjVerticalMomentProduct {n : ℕ} (s t : Fin n → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ cjVerticalPrefixIndices n k, cjVerticalMoment (s j) (t j) r

noncomputable def cjVerticalY {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j ∈ cjVerticalPrefixIndices n k, |x j|

noncomputable def cjVerticalPowerMartingale {n : ℕ} (s t : Fin n → ℝ) (r : ℝ) :=
  cjVerticalProduct (fun j => cjVerticalPowerFactor (s j) (t j) r)

theorem cjVerticalMomentProduct_pos {n : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) (k : ℕ) :
    0 < cjVerticalMomentProduct s t r k :=
  Finset.prod_pos fun j _ => cjVerticalMoment_pos (hs j) (ht j) (hr₁ j) (hr₂ j)

theorem cjVerticalPowerMartingale_nonneg {n : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ cjVerticalPowerMartingale s t r k x := by
  unfold cjVerticalPowerMartingale cjVerticalProduct
  apply Finset.prod_nonneg
  intro j _
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (cjVerticalMoment_pos (hs j) (ht j) (hr₁ j) (hr₂ j)).le

theorem cjVerticalPowerMartingale_eq {n : ℕ} (s t : Fin n → ℝ) (r : ℝ) (k : ℕ)
    (x : Fin n → ℝ) :
    cjVerticalPowerMartingale s t r k x = cjVerticalY k x ^ r / cjVerticalMomentProduct s t r k := by
  unfold cjVerticalPowerMartingale cjVerticalProduct cjVerticalY cjVerticalMomentProduct
    cjVerticalPowerFactor
  rw [Finset.prod_div_distrib]
  congr 1
  induction cjVerticalPrefixIndices n k using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun j _ => abs_nonneg (x j))]

/-- The exact beta-prime powers produce a positive finite martingale. -/
theorem martingale_cjVerticalPower {n : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) :
    Martingale (cjVerticalPowerMartingale s t r) (cjVerticalFiltration n)
      (Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) := by
  letI : ∀ j, IsProbabilityMeasure (cjBetaPrimeLaw (s j) (t j)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  exact martingale_cjVerticalProduct (fun j => measurable_cjVerticalPowerFactor _ _ _)
    (fun j => integrable_cjVerticalPowerFactor (hs j) (ht j) (hr₁ j) (hr₂ j))
    (fun j => integral_cjVerticalPowerFactor (hs j) (ht j) (hr₁ j) (hr₂ j))

theorem integral_cjVerticalPowerMartingale {n : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr₁ : ∀ j, -s j < r) (hr₂ : ∀ j, r < t j) (k : ℕ) :
    (∫ x, cjVerticalPowerMartingale s t r k x ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) = 1 := by
  letI : ∀ j, IsProbabilityMeasure (cjBetaPrimeLaw (s j) (t j)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  exact integral_cjVerticalProduct
    (fun j => integral_cjVerticalPowerFactor (hs j) (ht j) (hr₁ j) (hr₂ j)) k

end SineBetaMom

end
