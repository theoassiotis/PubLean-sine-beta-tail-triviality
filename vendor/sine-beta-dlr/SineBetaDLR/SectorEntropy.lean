module

public import SineBetaDLR.GibbsEntropy

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The log-density comparison after the dilation identity, with its
fibrewise constant still present. -/
def sectorExponent (β k c : ℝ) (err affine boundary : α → ℝ) (η : α) : ℝ :=
  (β / 2) * (-err η - k * affine η + c) - β * boundary η

theorem integrable_sectorExponent {μ : Measure α} [IsFiniteMeasure μ]
    (β k c : ℝ) {err affine boundary : α → ℝ}
    (hE : Integrable err μ) (hA : Integrable affine μ) (hB : Integrable boundary μ) :
    Integrable (sectorExponent β k c err affine boundary) μ :=
  (((hE.neg.sub (hA.const_mul k)).add (integrable_const c)).const_mul (β / 2)).sub
    (hB.const_mul β)

private theorem integral_sectorExponent {μ : Measure α} [IsProbabilityMeasure μ]
    (β k c : ℝ) {err affine boundary : α → ℝ}
    (hE : Integrable err μ) (hA : Integrable affine μ) (hB : Integrable boundary μ) :
    (∫ η, sectorExponent β k c err affine boundary η ∂μ) =
      (β / 2) * (-(∫ η, err η ∂μ) - k * (∫ η, affine η ∂μ) + c) -
        β * ∫ η, boundary η ∂μ := by
  have h₁ := integral_sub (((hE.neg.sub (hA.const_mul k)).add (integrable_const c)).const_mul (β / 2))
    (hB.const_mul β)
  have h₂ := integral_add (hE.neg.sub (hA.const_mul k)) (integrable_const c)
  have h₃ := integral_sub hE.neg (hA.const_mul k)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h₁ h₂ h₃
  unfold sectorExponent
  rw [h₁, integral_const_mul, integral_const_mul, h₂, h₃, integral_neg, integral_const_mul]
  simp

/-- The signed decomposition in (56). Here `k = 2(n-L)/n`.
The zero circular mean of the affine term is an explicit premise. -/
theorem klDiv_le_sector_comparison (K R : Measure α) [IsProbabilityMeasure K]
    [IsProbabilityMeasure R] (β k c : ℝ) (err affine boundary : α → ℝ)
    (hEK : Integrable err K) (hER : Integrable err R)
    (hAK : Integrable affine K) (hAR : Integrable affine R)
    (hBK : Integrable boundary K) (hBR : Integrable boundary R)
    (hZero : (∫ η, affine η ∂R) = 0)
    (hExp : Integrable (fun η => Real.exp (sectorExponent β k c err affine boundary η)) R)
    (hTilt : K = R.tilted (sectorExponent β k c err affine boundary)) :
    let rhs := (β / 2) * (-(∫ η, err η ∂K) + (∫ η, err η ∂R) - k * (∫ η, affine η ∂K)) +
        β * ∫ X, (∫ Y, boundary Y - boundary X ∂R) ∂K
    (klDiv K R).toReal ≤ rhs ∧ klDiv K R ≤ ENNReal.ofReal rhs := by
  let Φ := sectorExponent β k c err affine boundary
  have hKR := integrable_sectorExponent β k c hER hAR hBR
  have hKK := integrable_sectorExponent β k c hEK hAK hBK
  rw [hTilt] at hKK
  have h := klDiv_tilted_le_sub_integral R Φ hExp hKR hKK
  have hReal := toReal_klDiv_tilted_le_sub_integral R Φ hExp hKR hKK
  rw [← hTilt] at h hReal
  have hInner (X : α) :
      (∫ Y, boundary Y - boundary X ∂R) = (∫ Y, boundary Y ∂R) - boundary X := by
    rw [integral_sub hBR (integrable_const _)]
    simp
  have hOuter :
      (∫ X, (∫ Y, boundary Y - boundary X ∂R) ∂K) =
        (∫ Y, boundary Y ∂R) - (∫ X, boundary X ∂K) := by
    simp_rw [hInner]
    rw [integral_sub (integrable_const _) hBK]
    simp
  have hEq : (∫ η, Φ η ∂K) - (∫ η, Φ η ∂R) =
      (β / 2) * (-(∫ η, err η ∂K) + (∫ η, err η ∂R) - k * (∫ η, affine η ∂K)) +
        β * ∫ X, (∫ Y, boundary Y - boundary X ∂R) ∂K := by
    dsimp only [Φ]
    rw [integral_sectorExponent β k c hEK hAK hBK,
      integral_sectorExponent β k c hER hAR hBR, hZero, hOuter]
    ring
  rw [hEq] at h hReal
  exact ⟨hReal, h⟩

end

end SineBetaDLR

end
