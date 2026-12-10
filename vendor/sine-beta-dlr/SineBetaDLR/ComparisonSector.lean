module

public import SineBetaDLR.Dilation
public import SineBetaDLR.DilationLaws
public import SineBetaDLR.PeriodicComparison
public import SineBetaDLR.SectorEntropy

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

theorem Configuration.dilate_measure_singleton {a : ℝ} (ha : 0 < a)
    (γ : Configuration) (x : ℝ) :
    (γ.dilate a ha).measure {a * x} = γ.measure {x} := by
  let f := fun y : ℝ => a * y
  have hf : Measurable f := measurable_id.const_mul a
  have hpre : f ⁻¹' {a * x} = {x} := by
    ext y
    change a * y = a * x ↔ y = x
    exact ⟨mul_left_cancel₀ ha.ne', congrArg (a * ·)⟩
  change (γ.measure.map f) {a * x} = _
  rw [Measure.map_apply hf (measurableSet_singleton (a * x)), hpre]

private theorem intrinsicEnergy_eq_coe_toReal {L : ℝ} {η : Configuration}
    (hη : η ∈ Configuration.Inside (box L)) (hs : η.Simple) :
    intrinsicEnergy L η = ((intrinsicEnergy L η).toReal : EReal) := by
  have hGood : η ∈ Configuration.Inside (box L) ∧ η.Simple := ⟨hη, hs⟩
  simp only [intrinsicEnergy, ite_eq_left hGood, EReal.toReal_coe]

private theorem periodicConfigurationEnergy_eq_coe_toReal {L : ℝ} {η : Configuration}
    (hη : η ∈ Configuration.Inside (box L)) (hs : η.Simple) :
    periodicConfigurationEnergy L η = ((periodicConfigurationEnergy L η).toReal : EReal) := by
  have hGood : η ∈ Configuration.Inside (box L) ∧ η.Simple := ⟨hη, hs⟩
  simp only [periodicConfigurationEnergy, ite_eq_left hGood, EReal.toReal_coe]

/-- The deterministic energy comparison (59) on the positive-count fibre. -/
theorem periodicEnergy_sub_intrinsicEnergy_of_dilate {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (η : Configuration)
    (hη : η ∈ Configuration.fibre (box L) N) (hs : η.Simple)
    (h0 : η.measure {0} = 0) (hEnd : η.measure {L} = 0) :
    let D := (N : ℝ) - L
    let ζ := η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)
    (periodicConfigurationEnergy N ζ).toReal - (intrinsicEnergy L η).toReal =
      -periodicConfigurationError N ζ -
        (2 * D / (N : ℝ)) * dilationStatistic N ζ +
        (D ^ 2 * Real.log L - (3 / 2 : ℝ) * D ^ 2 - (N : ℝ) * Real.log (L / (N : ℝ))) := by
  let n : ℝ := N
  let a := n / L
  let D := n - L
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have ha : 0 < a := div_pos hn hL
  have haL : a * L = n := div_mul_cancel₀ n hL.ne'
  let ζ := η.dilate a ha
  have hζ : ζ ∈ Configuration.fibre (box n) N := by
    simpa only [haL] using Configuration.dilate_fibre ha hL hη
  have hζS : ζ.Simple := Configuration.dilate_simple ha hs
  have hζ0 : ζ.measure {0} = 0 := by
    simpa only [mul_zero, h0] using Configuration.dilate_measure_singleton ha η 0
  have hζEnd : ζ.measure {n} = 0 := by
    simpa only [haL, hEnd] using Configuration.dilate_measure_singleton ha η L
  have hBack : ζ.dilate (L / n) (div_pos hL hn) = η := by
    simpa only [ζ, a, inv_div] using Configuration.dilate_inverse ha η
  have hDil := lemma_3_1_positive_proof L hL N hN ζ hζ hζS
  change intrinsicEnergy L (ζ.dilate (L / n) (div_pos hL hn)) +
    ((D ^ 2 * Real.log L : ℝ) : EReal) =
    intrinsicEnergy n ζ + ((2 * D / n * dilationStatistic n ζ +
      (3 / 2 : ℝ) * D ^ 2 + n * Real.log (L / n) : ℝ) : EReal) at hDil
  rw [hBack, intrinsicEnergy_eq_coe_toReal hη.1 hs,
    intrinsicEnergy_eq_coe_toReal hζ.1 hζS, ← EReal.coe_add, ← EReal.coe_add] at hDil
  have hDilReal := EReal.coe_injective hDil
  have hPeriodic := intrinsicEnergy_eq_periodic_add_error n hn ζ hζ.1 hζS hζ0 hζEnd
  rw [intrinsicEnergy_eq_coe_toReal hζ.1 hζS, periodicConfigurationEnergy_eq_coe_toReal hζ.1 hζS,
    ← EReal.coe_add] at hPeriodic
  have hPeriodicReal := EReal.coe_injective hPeriodic
  change (periodicConfigurationEnergy n ζ).toReal - (intrinsicEnergy L η).toReal =
    -periodicConfigurationError n ζ - (2 * D / n) * dilationStatistic n ζ +
      (D ^ 2 * Real.log L - (3 / 2 : ℝ) * D ^ 2 - n * Real.log (L / n))
  linarith

end

end SineBetaDLR

end
