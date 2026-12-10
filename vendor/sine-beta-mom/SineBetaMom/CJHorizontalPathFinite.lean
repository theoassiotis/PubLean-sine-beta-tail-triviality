module

public import SineBetaMom.CJHorizontalPathConditional
public import SineBetaMom.CJHorizontalPathEndpoint
public import SineBetaMom.CJHyperbolicCoefficientFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The first hyperbolic coordinate, with the exact terminal atom at zero. -/
noncomputable def cjHorizontalVerticalCoordinateLaw (β δ : ℝ) {n : ℕ}
    (j : Fin (n + 1)) : Measure ℝ :=
  if j.val < n then cjBetaPrimeLaw (finiteVerblunskyShape β j)
    (finiteVerblunskyShape β j + 2 * δ + 1) else Measure.dirac 0

/-- Pearson shape of every finite horizontal coordinate, including the last. -/
noncomputable def cjHorizontalPearsonShape (β δ : ℝ) {n : ℕ} (j : Fin (n + 1)) : ℝ :=
  finiteVerblunskyShape β j + δ + 1

theorem cjHorizontalPearsonShape_ge_one {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {n : ℕ} (j : Fin (n + 1)) : 1 ≤ cjHorizontalPearsonShape β δ j := by
  unfold cjHorizontalPearsonShape finiteVerblunskyShape
  have hShape : 0 ≤ β * ((n - j.val : ℕ) : ℝ) / 2 := by positivity
  linarith

@[simp] theorem cjHorizontalPearsonShape_last (β δ : ℝ) (n : ℕ) :
    cjHorizontalPearsonShape β δ (Fin.last n) = δ + 1 := by
  simp [cjHorizontalPearsonShape, finiteVerblunskyShape]

theorem cjHorizontalVerticalCoordinateLaw_isProbabilityMeasure {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) {n : ℕ} (j : Fin (n + 1)) :
    IsProbabilityMeasure (cjHorizontalVerticalCoordinateLaw β δ j) := by
  unfold cjHorizontalVerticalCoordinateLaw
  split
  · rename_i hj
    have hs : 0 < finiteVerblunskyShape β j := by
      unfold finiteVerblunskyShape
      exact div_pos (mul_pos hβ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj))) (by norm_num)
    exact cjBetaPrimeLaw_isProbabilityMeasure hs (by positivity)
  · infer_instance

theorem finiteCJHyperbolicLaw_eq_horizontal_product (β δ : ℝ) {n : ℕ} (j : Fin (n + 1)) :
    finiteCJHyperbolicLaw β δ j = (cjHorizontalVerticalCoordinateLaw β δ j).prod
      (cjPearsonLaw (cjHorizontalPearsonShape β δ j)) := by
  by_cases hj : j.val < n
  · simp only [finiteCJHyperbolicLaw, cjHorizontalVerticalCoordinateLaw, hj, ite_eq_left,
      cjHorizontalPearsonShape]
  · have hShape : finiteVerblunskyShape β j = 0 := by
      unfold finiteVerblunskyShape
      simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j.val)]
    simp [finiteCJHyperbolicLaw, cjHorizontalVerticalCoordinateLaw, hj,
      cjHorizontalPearsonShape, hShape]

/-- The entire vertical row is independent of the entire Pearson row. This
is the precise probability input needed by conditional horizontal estimates. -/
theorem measurePreserving_cjHorizontal_split_finite {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving
      (fun p : Fin (n + 1) → ℝ × ℝ => (fun j => (p j).1, fun j => (p j).2))
      (Measure.pi fun j => finiteCJHyperbolicLaw β δ j)
      ((Measure.pi fun j => cjHorizontalVerticalCoordinateLaw β δ j).prod
        (Measure.pi fun j => cjPearsonLaw (cjHorizontalPearsonShape β δ j))) := by
  let _ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw_isProbabilityMeasure hβ hδ j
  let _ (j : Fin (n + 1)) := cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
  simp_rw [finiteCJHyperbolicLaw_eq_horizontal_product]
  exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1)) _ _


/-- The checked finite spectral construction supplies exactly the product
law used for conditioning, without an unresolved independence hypothesis. -/
theorem measurePreserving_spectralRawCJHorizontalSplit {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun p : SpectralGammaSource n =>
      ((fun j : Fin (n + 1) => (cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val)).1),
       (fun j : Fin (n + 1) => (cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val)).2)))
      (jacobiGammaRawSourceLaw β δ n)
      ((Measure.pi fun j => cjHorizontalVerticalCoordinateLaw β δ j).prod
        (Measure.pi fun j => cjPearsonLaw (cjHorizontalPearsonShape β δ j))) :=
  (measurePreserving_cjHorizontal_split_finite hβ hδ n).comp
    (measurePreserving_spectralRawCJHyperbolicCoordinates hβ hδ n)

/-- Safe fractional moments for every exact finite horizontal marginal. -/
theorem cjHorizontal_finite_fractional_moment {β δ r : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hr : 0 < r) (hr₁ : r < 1)
    {n : ℕ} (j : Fin (n + 1)) :
    Integrable (fun x => |x| ^ r) (cjPearsonLaw (cjHorizontalPearsonShape β δ j)) :=
  (cjHorizontal_endpoint_fractional_moment (cjHorizontalPearsonShape_ge_one hβ hδ j) hr hr₁).1


/-- The last multiplicative vertical increment is exactly zero almost surely. -/
theorem ae_cjHorizontal_vertical_last_zero {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun j : Fin (n + 1) => cjHorizontalVerticalCoordinateLaw β δ j),
      y (Fin.last n) = 0 := by
  let μ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw β δ j
  let _ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw_isProbabilityMeasure hβ hδ j
  have hLast : μ (Fin.last n) = Measure.dirac 0 := by
    simp [μ, cjHorizontalVerticalCoordinateLaw]
  have hEval := measurePreserving_eval μ (Fin.last n)
  have hZero : ∀ᵐ x ∂μ (Fin.last n), x = (0 : ℝ) := by rw [hLast]; simp
  exact hEval.quasiMeasurePreserving.ae hZero

/-- Consequently the actual endpoint height is zero, as required in the
last horizontal increment; it is not extrapolated from a preterminal barrier. -/
theorem ae_cjHorizontal_vertical_endpoint_zero {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun j : Fin (n + 1) => cjHorizontalVerticalCoordinateLaw β δ j),
      cjVerticalProduct (fun _ x => x) (n + 1) y = 0 := by
  filter_upwards [ae_cjHorizontal_vertical_last_zero hβ hδ n] with y hy
  rw [cjVerticalProduct_eq_full]
  apply Finset.prod_eq_zero (i := Fin.last n) (Finset.mem_univ _)
  simp [hy]

/-- The exact variance denominator in the safe bulk. The hypothesis is
intentionally not imposed on the full row or on the terminal coordinate. -/
theorem cjHorizontal_finite_bulk_variance {β δ : ℝ} {n : ℕ} (j : Fin (n + 1))
    (hSafe : 1 < β * ((n - j.val : ℕ) : ℝ) + 2 * δ) :
    Integrable (fun x => x ^ (2 : ℕ)) (cjPearsonLaw (cjHorizontalPearsonShape β δ j)) ∧
      (∫ x, x ^ (2 : ℕ) ∂cjPearsonLaw (cjHorizontalPearsonShape β δ j)) =
        1 / (β * ((n - j.val : ℕ) : ℝ) + 2 * δ - 1) := by
  have hm : 3 / 2 < cjHorizontalPearsonShape β δ j := by
    unfold cjHorizontalPearsonShape finiteVerblunskyShape
    linarith
  refine ⟨integrable_cjPearson_pow (by linarith) 2 (by norm_num; exact hm), ?_⟩
  rw [integral_cjPearson_sq hm]
  congr 1
  unfold cjHorizontalPearsonShape finiteVerblunskyShape
  ring

end SineBetaMom

end
