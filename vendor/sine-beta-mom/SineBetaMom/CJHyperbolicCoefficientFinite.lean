module

public import SineBetaMom.CJHyperbolicCoefficientFact30
public import SineBetaMom.FiniteJacobiModifiedLaw

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

/-- The finite disk coefficient has the source parameter `a=2*shape`. -/
theorem finiteJacobiCoefficientLaw_eq_cjTheta_disk {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {n : ℕ} (j : Fin (n + 1)) (hj : j.val < n) :
    finiteJacobiCoefficientLaw β δ j = cjThetaLaw (2 * finiteVerblunskyShape β j) δ := by
  have hShape : finiteVerblunskyShape β j = β * (((n - 1 - j.val : ℕ) : ℝ) + 1) / 2 := by
    unfold finiteVerblunskyShape
    rw [← Nat.cast_succ, show (n - 1 - j.val).succ = n - j.val by omega]
  rw [hShape, show 2 * (β * (((n - 1 - j.val : ℕ) : ℝ) + 1) / 2) =
    β * (((n - 1 - j.val : ℕ) : ℝ) + 1) by ring,
    cjThetaLaw_eq_verblunsky_tilt hβ hδ (n - 1 - j.val)]
  unfold finiteJacobiCoefficientLaw finiteVerblunskyLaw
  rw [ite_eq_left hj, hShape]
  rfl

theorem finiteJacobiCoefficientLaw_eq_cjTheta_terminal {β δ : ℝ} (hδ : 0 ≤ δ)
    {n : ℕ} (j : Fin (n + 1)) (hj : ¬j.val < n) :
    finiteJacobiCoefficientLaw β δ j = cjThetaTerminalLaw δ := by
  have hShape : finiteVerblunskyShape β j = 0 := by
    unfold finiteVerblunskyShape
    simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j.val)]
  unfold finiteJacobiCoefficientLaw finiteVerblunskyLaw cjThetaTerminalLaw
  rw [ite_eq_right hj, hShape]
  congr 1
  funext z
  congr 1
  simp only [jacobiCoefficientMass, cjThetaTerminalConstant, add_zero, Real.Gamma_one, one_mul]
  have hG : Real.Gamma (1 + δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG₂ : Real.Gamma (1 + 2 * δ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG, hG₂]

/-- Independent hyperbolic-coordinate law for one finite coefficient. The
last coefficient has `y=1+w=0` and a Pearson terminal coordinate. -/
noncomputable def finiteCJHyperbolicLaw (β δ : ℝ) {n : ℕ} (j : Fin (n + 1)) : Measure (ℝ × ℝ) :=
  if j.val < n then
    (cjBetaPrimeLaw (finiteVerblunskyShape β j) (finiteVerblunskyShape β j + 2 * δ + 1)).prod
      (cjPearsonLaw (finiteVerblunskyShape β j + δ + 1))
  else (Measure.dirac 0).prod (cjPearsonLaw (δ + 1))

theorem measurePreserving_cjHyperbolicCoordinates_finiteJacobi {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving cjHyperbolicCoordinates (finiteJacobiCoefficientLaw β δ j)
      (finiteCJHyperbolicLaw β δ j) := by
  refine ⟨measurable_cjHyperbolicCoordinates, ?_⟩
  by_cases hj : j.val < n
  · rw [finiteJacobiCoefficientLaw_eq_cjTheta_disk hβ hδ j hj,
      map_cjHyperbolicCoordinates (by
        unfold finiteVerblunskyShape
        have hn : 0 < n - j.val := Nat.sub_pos_of_lt hj
        positivity : 0 < 2 * finiteVerblunskyShape β j) hδ,
      finiteCJHyperbolicLaw, ite_eq_left hj]
    rw [show 2 * finiteVerblunskyShape β j / 2 = finiteVerblunskyShape β j by ring]
  · rw [finiteJacobiCoefficientLaw_eq_cjTheta_terminal hδ j hj,
      map_cjHyperbolicCoordinates_terminal, finiteCJHyperbolicLaw, ite_eq_right hj]

theorem finiteCJHyperbolicLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {n : ℕ} (j : Fin (n + 1)) : IsProbabilityMeasure (finiteCJHyperbolicLaw β δ j) := by
  have h := (Measure.isProbabilityMeasure_map_iff measurable_cjHyperbolicCoordinates.aemeasurable).2
    (finiteJacobiCoefficientLaw_isProbabilityMeasure hβ hδ j)
  rw [(measurePreserving_cjHyperbolicCoordinates_finiteJacobi hβ hδ j).map_eq] at h
  exact h

/-- The whole finite array transforms coordinatewise into independent
beta-prime/Pearson pairs, with the separately normalized terminal pair. -/
theorem measurePreserving_finiteCJHyperbolicCoordinates {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun γ : Fin (n + 1) → ℂ => fun j => cjHyperbolicCoordinates (γ j))
      (Measure.pi fun j => finiteJacobiCoefficientLaw β δ j)
      (Measure.pi fun j => finiteCJHyperbolicLaw β δ j) := by
  let (j : Fin (n + 1)) : IsProbabilityMeasure (finiteCJHyperbolicLaw β δ j) :=
    finiteCJHyperbolicLaw_isProbabilityMeasure hβ hδ j
  exact measurePreserving_pi _ _ (fun j => measurePreserving_cjHyperbolicCoordinates_finiteJacobi hβ hδ j)

/-- Li--Valkó's finite hyperbolic increments, starting from the checked
circular-Jacobi spectral law and independent Gamma atomic weights. -/
theorem measurePreserving_spectralRawCJHyperbolicCoordinates {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun p : SpectralGammaSource n => fun j : Fin (n + 1) =>
      cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val))
      (jacobiGammaRawSourceLaw β δ n)
      (Measure.pi fun j => finiteCJHyperbolicLaw β δ j) := by
  exact (measurePreserving_finiteCJHyperbolicCoordinates hβ hδ n).comp
    (measurePreserving_spectralRawModifiedVerblunsky_jacobi hβ hδ n)

end SineBetaMom

end
