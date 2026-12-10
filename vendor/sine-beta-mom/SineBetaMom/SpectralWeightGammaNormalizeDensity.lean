module

public import SineBetaMom.SpectralWeightGammaNormalizeChart

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

noncomputable def spectralGammaNormalizeTargetLaw (a : ℝ) (n : ℕ) :
    Measure (ℝ × SpectralWeightCoordinates n) :=
  (gammaMeasure (((n + 1 : ℕ) : ℝ) * a) 1).prod (spectralWeightLaw a n)

theorem spectralGammaNormalizeTargetLaw_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsProbabilityMeasure (spectralGammaNormalizeTargetLaw a n) := by
  let _ := isProbabilityMeasure_gammaMeasure (mul_pos (show 0 < ((n + 1 : ℕ) : ℝ) by positivity) ha)
    zero_lt_one
  let _ := spectralWeightLaw_isProbabilityMeasure ha n
  unfold spectralGammaNormalizeTargetLaw
  infer_instance

noncomputable def spectralGammaNormalizeTargetDensity (a : ℝ) {n : ℕ}
    (p : ℝ × SpectralWeightCoordinates n) : ℝ :=
  gammaPDFReal (((n + 1 : ℕ) : ℝ) * a) 1 p.1 * (spectralWeightPower a p.2 / spectralWeightZ a n)

theorem measurable_spectralGammaNormalizeTargetDensity (a : ℝ) (n : ℕ) :
    Measurable (spectralGammaNormalizeTargetDensity a (n := n)) := by
  exact ((measurable_gammaPDFReal _ _).comp measurable_fst).mul
    (((measurable_spectralWeightPower a n).comp measurable_snd).div_const _)

theorem spectralGammaNormalizeTargetLaw_eq_withDensity {a : ℝ} (ha : 0 < a) (n : ℕ) :
    spectralGammaNormalizeTargetLaw a n =
      (volume.restrict (Ioi (0 : ℝ) ×ˢ spectralSimplex n)).withDensity
        (fun p => ENNReal.ofReal (spectralGammaNormalizeTargetDensity a p)) := by
  unfold spectralGammaNormalizeTargetLaw spectralWeightLaw
  rw [gammaMeasure_rate_one_eq_restrict_density, prod_withDensity
    ((measurable_gammaPDFReal _ _).ennreal_ofReal)
    ((measurable_spectralWeightPower a n).div_const _ |>.ennreal_ofReal),
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul
    (gammaPDFReal_nonneg (mul_pos (by positivity) ha) zero_lt_one p.1)).symm

theorem spectralGammaNormalize_density_identity {a : ℝ} (ha : 0 < a) {n : ℕ}
    {p : ℝ × SpectralWeightCoordinates n} (hp : p ∈ Ioi 0 ×ˢ spectralSimplex n) :
    spectralGammaNormalizeTargetDensity a p = p.1 ^ n *
      (∏ i, gammaPDFReal a 1 (spectralGammaUnnormalize p i)) := by
  let s := p.1
  let A := ((n + 1 : ℕ) : ℝ) * a
  have hs : 0 < s := hp.1
  have hA : 0 < A := mul_pos (by positivity) ha
  have hq : ∀ i, 0 < spectralWeights p.2 i := (spectralWeights_pos_iff p.2).mpr hp.2
  have hw : ∀ i, 0 < spectralGammaUnnormalize p i := fun i => mul_pos hp.1 (hq i)
  have hPower : s ^ n * (∏ i, (spectralGammaUnnormalize p i) ^ (a - 1)) =
      s ^ (A - 1) * spectralWeightPower a p.2 := by
    have hMul (i : Fin (n + 1)) : (spectralGammaUnnormalize p i) ^ (a - 1) =
        s ^ (a - 1) * spectralWeights p.2 i ^ (a - 1) := by
      exact Real.mul_rpow hs.le (hq i).le
    simp_rw [hMul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hSP : s ^ n * (s ^ (a - 1)) ^ (n + 1) = s ^ (A - 1) := by
      rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_natCast, ← Real.rpow_add hs]
      congr 1
      dsimp [A]
      push_cast
      ring
    change s ^ n * ((s ^ (a - 1)) ^ (n + 1) * spectralWeightPower a p.2) = _
    rw [← mul_assoc, hSP]
  rw [prod_gammaPDFReal_rate_one a _ hw, spectralGammaUnnormalize_sum]
  have hGamma : gammaPDFReal A 1 s = s ^ (A - 1) * Real.exp (-s) / Real.Gamma A := by
    rw [gammaPDFReal, ite_eq_left hs.le, Real.one_rpow, one_mul]
    ring
  change gammaPDFReal A 1 s * (spectralWeightPower a p.2 / spectralWeightZ a n) = _
  rw [hGamma, spectralWeightZ]
  have hG : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hP := congrArg (fun r : ℝ => r * Real.exp (-s) / Real.Gamma a ^ (n + 1)) hPower
  dsimp [A, s] at hG hP ⊢
  field_simp [hG, hga] at hP ⊢
  nlinarith [hP]

end SineBetaMom

end
