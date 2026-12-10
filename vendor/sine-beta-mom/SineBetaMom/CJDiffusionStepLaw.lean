module

public import SineBetaMom.CJDiffusionStepUniform
public import SineBetaMom.CJHyperbolicCoefficientFinite
public import SineBetaMom.FiniteJacobiDiracMatrices
import SineBetaMom.CJVerticalPathBetaPrime
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Filter

namespace SineBetaMom

/-- Restore Li–Valkó's actual horizontal and vertical affine increments
from the independent positive-height and Pearson coordinates. -/
def cjDiffusionAffineCoordinates (p : ℝ × ℝ) : ℝ × ℝ := ((p.1+1)*p.2, p.1-1)

theorem measurable_cjDiffusionAffineCoordinates : Measurable cjDiffusionAffineCoordinates := by
  unfold cjDiffusionAffineCoordinates
  fun_prop

theorem cjDiffusionAffineCoordinates_hyperbolic (γ : ℂ)
    (hγ : 0 < (cjHyperbolicCoordinates γ).1) :
    cjDiffusionAffineCoordinates (cjHyperbolicCoordinates γ) = (finiteJacobiV γ, finiteJacobiW γ) := by
  let a := cjAffineIncrement γ
  have h : 0 < 1+a.re := hγ
  have h₂ : 2+a.re ≠ 0 := by linarith
  change ((1+a.re+1)*(-a.im/(2+a.re)),1+a.re-1) = (-a.im,a.re)
  apply Prod.ext
  · change (1+a.re+1)*(-a.im/(2+a.re)) = -a.im
    field_simp [h₂]
    ring
  · change 1+a.re-1 = a.re
    ring

/-- The bulk finite coefficient law gives the actual affine steps in
Li–Valkó v1 (21), with the shape `β(N−j−1)/2`. -/
theorem measurePreserving_finiteJacobiDiffusionAffineCoordinates {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) {n : ℕ} (j : Fin (n+1)) (hj : j.val < n) :
    MeasurePreserving (fun γ => (finiteJacobiV γ,finiteJacobiW γ))
      (finiteJacobiCoefficientLaw β δ j)
      ((cjDiffusionStepLaw (β*((n-j.val:ℕ):ℝ)/2) (2*δ)).map cjDiffusionAffineCoordinates) := by
  have h := measurePreserving_cjHyperbolicCoordinates_finiteJacobi hβ hδ j
  have hShape : finiteVerblunskyShape β j = β*((n-j.val:ℕ):ℝ)/2 := by
    rfl
  have he : finiteCJHyperbolicLaw β δ j = cjDiffusionStepLaw (β*((n-j.val:ℕ):ℝ)/2) (2*δ) := by
    rw [finiteCJHyperbolicLaw, ite_eq_left hj, cjDiffusionStepLaw, hShape]
    rw [show (2*δ)/2 = δ by ring]
  rw [he] at h
  let s := β*((n-j.val:ℕ):ℝ)/2
  have hPos : ∀ᵐ p ∂cjDiffusionStepLaw s (2*δ), 0 < p.1 := by
    unfold cjDiffusionStepLaw
    exact Measure.quasiMeasurePreserving_fst.ae (ae_cjBetaPrime_pos _ _)
  have hAE := h.quasiMeasurePreserving.ae hPos
  have hMatch : (fun γ => (finiteJacobiV γ,finiteJacobiW γ)) =ᵐ[finiteJacobiCoefficientLaw β δ j]
      cjDiffusionAffineCoordinates ∘ cjHyperbolicCoordinates := by
    filter_upwards [hAE] with γ hγ
    exact (cjDiffusionAffineCoordinates_hyperbolic γ hγ).symm
  have hMeas : Measurable (fun γ => (finiteJacobiV γ,finiteJacobiW γ)) := by
    unfold finiteJacobiV finiteJacobiW cjAffineIncrement
    fun_prop
  refine ⟨hMeas,?_⟩
  rw [Measure.map_congr hMatch, ← Measure.map_map measurable_cjDiffusionAffineCoordinates h.measurable, h.map_eq]

end SineBetaMom

end
