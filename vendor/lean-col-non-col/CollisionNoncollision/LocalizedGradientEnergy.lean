module

public import CollisionNoncollision.LocalizedGradientCoordinates
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

                                                                         

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped Classical ENNReal Topology

noncomputable section

/-- Full configuration and marked site, with the site's actual multiplicity. -/
def markedCountingMeasure (μ : Law) : Measure (Configuration × ℝ) :=
  (μ : Measure Configuration) ⊗ₘ countingKernel

theorem two_mul_windowSquare_eq_particleEnergy {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) (θ : Configuration) :
    2 * windowSquare r f θ =
      ∫⁻ x in window r, ENNReal.ofReal (particleGradient f θ x ^ 2) ∂θ.measure := by
  let x := windowCoordinates r θ
  have hx := windowCoordinates_spec r θ
  have hsplit : (exterior r θ).add (Configuration.ofTuple x) = θ := by
    rw [show Configuration.ofTuple x = interior r θ from hx.1, exterior_add_interior]
  have hder (i : Fin (θ.count (window r))) :
      particleGradient f θ (x i) = fderiv ℝ (sectorRep r θ f) x (Pi.single i 1) := by
    conv_lhs => rw [← hsplit]
    exact particleGradient_eq_sector_fderiv f (exterior r θ) x i
      (differentiableAt_sectorRep hf hr θ hx.2)
  change _ = ∫⁻ u, ENNReal.ofReal (particleGradient f θ u ^ 2)
    ∂(interior r θ).measure
  rw [← hx.1]
  change _ = ∫⁻ u, ENNReal.ofReal (particleGradient f θ u ^ 2)
    ∂(∑ i, Measure.dirac (x i))
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_dirac, hder]
  change 2 * ENNReal.ofReal (1 / 2 * ∑ i,
    (fderiv ℝ (sectorRep r θ f) x (Pi.single i 1)) ^ 2) = _
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  rw [show (2 : ℝ) * (1 / 2 * ∑ i,
    (fderiv ℝ (sectorRep r θ f) x (Pi.single i 1)) ^ 2) =
    ∑ i, (fderiv ℝ (sectorRep r θ f) x (Pi.single i 1)) ^ 2 by ring]
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _

/-- Increasing actual windows exhaust every marked site. -/
theorem two_mul_squareField_eq_particleEnergy {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) (θ : Configuration) :
    2 * squareField f θ = ∫⁻ x, ENNReal.ofReal (particleGradient f θ x ^ 2) ∂θ.measure := by
  let F (x : ℝ) := ENNReal.ofReal (particleGradient f θ x ^ 2)
  have hF : Measurable F :=
    (hf.measurable_particleGradient.comp measurable_prodMk_left).pow_const 2 |>.ennreal_ofReal
  let G (n : ℕ) := (window ((n : ℝ) + 1)).indicator F
  have hm (n : ℕ) : Measurable (G n) := hF.indicator (measurableSet_window _)
  have hmono : Monotone G := by
    intro m n hmn x
    exact indicator_le_indicator_of_subset (window_subset_of_le (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (fun _ => bot_le) x
  have heq : (fun x => ⨆ n, G n x) = F := by
    funext x
    apply le_antisymm (iSup_le fun n => indicator_le_self' (fun _ _ => bot_le) x)
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx : x ∈ window ((n : ℝ) + 1) := by
      have hh := abs_lt.mp hn
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    exact le_iSup_of_le n (by dsimp only [G]; rw [indicator_of_mem hx])
  change 2 * squareField f θ = ∫⁻ x, F x ∂θ.measure
  rw [← heq, lintegral_iSup hm hmono]
  have hwin (n : ℕ) : (∫⁻ x, G n x ∂θ.measure) = 2 * windowSquare ((n : ℝ) + 1) f θ := by
    dsimp only [G]
    rw [lintegral_indicator (measurableSet_window _)]
    exact (two_mul_windowSquare_eq_particleEnergy hf (by positivity) θ).symm
  simp_rw [hwin]
  exact ENNReal.mul_iSup 2 _

/-- The marked gradient has precisely twice the original energy. -/
theorem lintegral_particleGradient_sq_eq_two_preEnergy (μ : Law)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    (∫⁻ z, ENNReal.ofReal (particleGradient f z.1 z.2 ^ 2) ∂markedCountingMeasure μ) =
      2 * preEnergy μ f := by
  rw [markedCountingMeasure, Measure.lintegral_compProd
    (hf.measurable_particleGradient.pow_const 2).ennreal_ofReal]
  change (∫⁻ θ, ∫⁻ x, ENNReal.ofReal (particleGradient f θ x ^ 2)
    ∂θ.measure ∂(μ : Measure Configuration)) = _
  simp_rw [← two_mul_squareField_eq_particleEnergy hf]
  exact lintegral_const_mul _ (measurable_squareField hf)

end
end CollisionNoncollision
