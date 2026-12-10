module

public import SineBetaMom.CJHorizontalPathProposition35

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

@[simp] theorem cjHorizontalSourceX_zero {n : ℕ}
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) : cjHorizontalSourceX a 0 = 0 := by
  simp [cjHorizontalSourceX, cjHorizontalPartial, cjVerticalPrefixIndices]

/-- Literal increment recursion, with the exact zero terminal height. -/
theorem cjHorizontalSourceX_succ {n k : ℕ} (hk : k < n + 1)
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) :
    cjHorizontalSourceX a (k + 1) = cjHorizontalSourceX a k +
      a.2 ⟨k,hk⟩ * (cjHorizontalSourceHeight a.1 k + cjHorizontalSourceHeight a.1 (k + 1)) := by
  simpa only [cjHorizontalSourceX, cjHorizontalSourceCoefficient, mul_comm] using
    cjHorizontalPartial_succ hk (cjHorizontalSourceCoefficient a.1) a.2

/-- Any path with the source initial condition and increment recursion is
exactly the reconstructed path to which Proposition 35 applies. -/
theorem cjHorizontalSourceX_eq_of_recursion {n : ℕ}
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) (x : ℕ → ℝ) (h0 : x 0 = 0)
    (hStep : ∀ k (hk : k < n + 1), x (k + 1) = x k +
      a.2 ⟨k,hk⟩ * (cjHorizontalSourceHeight a.1 k + cjHorizontalSourceHeight a.1 (k + 1))) :
    ∀ k ≤ n + 1, x k = cjHorizontalSourceX a k := by
  intro k
  induction k with
  | zero => intro _; simpa only [cjHorizontalSourceX_zero] using h0
  | succ k ih =>
    intro hk
    have hk' : k < n + 1 := by omega
    rw [hStep k hk', cjHorizontalSourceX_succ hk', ih (by omega)]

/-- Deleting the terminal vertical atom gives exactly the n-increment
vertical law used in the source Proposition 34/35 estimates. -/
theorem measurePreserving_cjHorizontal_drop_terminal {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun y : Fin (n + 1) → ℝ => fun j : Fin n => y j.castSucc)
      (Measure.pi fun j => cjHorizontalVerticalCoordinateLaw β δ j)
      (cjVerticalSourceLaw β δ n) := by
  unfold cjVerticalSourceLaw
  let μ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw β δ j
  let _ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw_isProbabilityMeasure hβ hδ j
  have hDrop := (measurePreserving_snd (μ := μ (Fin.last n))
    (ν := Measure.pi fun j => μ ((Fin.last n).succAbove j))).comp
      (measurePreserving_piFinSuccAbove μ (Fin.last n))
  have hLaws : (fun j : Fin n => μ ((Fin.last n).succAbove j)) =
      (fun j => cjBetaPrimeLaw (cjVerticalSourceShape β n j)
        (cjVerticalSourceShape β n j + 2 * δ + 1)) := by
    funext j
    simp only [Fin.succAbove_last]
    simp only [μ, cjHorizontalVerticalCoordinateLaw, Fin.coe_castSucc, j.isLt, ite_true,
      finiteVerblunskyShape, cjVerticalSourceShape]
  rw [hLaws] at hDrop
  convert hDrop using 1
  funext y j
  simp [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.succAbove_last, Fin.init]

/-- Exact finite hyperbolic coefficients push forward to the source row on
which the full horizontal tightness theorem is proved. -/
theorem measurePreserving_cjHorizontal_source_finite {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun a : Fin (n + 1) → ℝ × ℝ =>
      ((fun j : Fin n => (a j.castSucc).1), (fun j => (a j).2)))
      (Measure.pi fun j => finiteCJHyperbolicLaw β δ j) (cjHorizontalSourceLaw β δ n) := by
  unfold cjHorizontalSourceLaw
  let _ (j : Fin (n + 1)) := cjHorizontalVerticalCoordinateLaw_isProbabilityMeasure hβ hδ j
  let _ (j : Fin (n + 1)) := cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
  have h := ((measurePreserving_cjHorizontal_drop_terminal hβ hδ n).prod
    (MeasurePreserving.id (Measure.pi fun j : Fin (n + 1) =>
      cjPearsonLaw (cjHorizontalPearsonShape β δ j)))).comp
        (measurePreserving_cjHorizontal_split_finite hβ hδ n)
  convert h using 1
  funext a
  rfl

/-- The raw finite Jacobi spectral model has exactly the same complete
horizontal source law; no extra conditional independence premise is needed. -/
theorem measurePreserving_spectralRawCJHorizontalSource {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun a : SpectralGammaSource n =>
      ((fun j : Fin n => (cjHyperbolicCoordinates (spectralRawModifiedVerblunsky a j.val)).1),
       (fun j : Fin (n + 1) => (cjHyperbolicCoordinates (spectralRawModifiedVerblunsky a j.val)).2)))
      (jacobiGammaRawSourceLaw β δ n) (cjHorizontalSourceLaw β δ n) := by
  have h := (measurePreserving_cjHorizontal_source_finite hβ hδ n).comp
    (measurePreserving_spectralRawCJHyperbolicCoordinates hβ hδ n)
  convert h using 1
  funext a
  rfl

end SineBetaMom

end
