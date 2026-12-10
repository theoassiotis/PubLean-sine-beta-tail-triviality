module

public import SineBetaDLR.DilationAlgebra
public import SineBetaDLR.DilationIntegrals
public import SineBetaDLR.FiniteConfigurations

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

private theorem lemma_3_1_positive_of_finset (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n)
    (ζ : Configuration) (hζ : ζ ∈ Configuration.fibre (box n) n) (hsimple : ζ.Simple)
    (X : Finset ℝ) (hcard : X.card = n)
    (hmeasure : ζ.measure = ∑ x ∈ X, Measure.dirac x) :
    let D := (n : ℝ) - L
    let a := L / (n : ℝ)
    let η := ζ.dilate a (div_pos hL (Nat.cast_pos.mpr hn))
    intrinsicEnergy L η + ((D ^ 2 * Real.log L : ℝ) : EReal) =
      intrinsicEnergy n ζ +
        ((2 * D / (n : ℝ) * dilationStatistic n ζ +
          (3 / 2 : ℝ) * D ^ 2 + (n : ℝ) * Real.log a : ℝ) : EReal) := by
  let m : ℝ := n
  let a : ℝ := L / m
  have hm : 0 < m := Nat.cast_pos.mpr hn
  have ha : 0 < a := div_pos hL hm
  let η := ζ.dilate a ha
  have hLmul : a * m = L := div_mul_cancel₀ L hm.ne'
  have hη : η ∈ Configuration.fibre (box L) n := by
    simpa only [hLmul] using Configuration.dilate_fibre ha hm hζ
  have hηsimple : η.Simple := Configuration.dilate_simple ha hsimple
  have hηmeasure : η.measure = ∑ x ∈ X, Measure.dirac (a * x) :=
    Configuration.dilate_measure_eq_finset_dirac hmeasure ha
  have hpair :
      (∫ x, ∫ y, logKernel (x - y) ∂η.measure ∂η.measure) =
        (∫ x, ∫ y, logKernel (x - y) ∂ζ.measure ∂ζ.measure) -
          (m ^ 2 - m) * Real.log a := by
    rw [hηmeasure, hmeasure]
    simp_rw [integral_finset_dirac_id, integral_finset_dirac]
    simpa only [hcard, m] using sum_pairs_logKernel_dilate ha X
  have hpoint (x : ℝ) :
      intervalPotential L (a * x) = a * (intervalPotential m x - m * Real.log a) := by
    simpa only [hLmul] using intervalPotential_mul ha hm x
  have hmixed :
      (∫ x, intervalPotential L x ∂η.measure) =
        a * ((∫ x, intervalPotential m x ∂ζ.measure) - m ^ 2 * Real.log a) := by
    rw [hηmeasure, hmeasure]
    simp_rw [integral_finset_dirac_id, integral_finset_dirac, hpoint]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    change a * ((∑ x ∈ X, intervalPotential m x) - m * (m * Real.log a)) = _
    ring
  have hlog : Real.log L = Real.log a + Real.log m := by
    calc
      Real.log L = Real.log (a * m) := congrArg Real.log hLmul.symm
      _ = _ := Real.log_mul ha.ne' hm.ne'
  have hcoeff : 2 * (m - L) / m = 2 * (1 - a) := by
    rw [← hLmul]
    field_simp [hm.ne']
  change intrinsicEnergy L η + (((m - L) ^ 2 * Real.log L : ℝ) : EReal) =
    intrinsicEnergy m ζ +
      ((2 * (m - L) / m * dilationStatistic m ζ +
         (3 / 2 : ℝ) * (m - L) ^ 2 + m * Real.log a : ℝ) : EReal)
  rw [intrinsicEnergy, ite_eq_left ⟨hη.1, hηsimple⟩, intrinsicEnergy,
    ite_eq_left ⟨hζ.1, hsimple⟩, ← EReal.coe_add, ← EReal.coe_add]
  congr 1
  rw [hpair, hmixed, dilationStatistic, backgroundEnergy_eq hL, backgroundEnergy_eq hm,
    hcoeff, hlog, ← hLmul]
  ring

/-- The exact positive-count identity in Assiotis, Lemma 3.1, equation (21). -/
theorem lemma_3_1_positive_proof : lemma_3_1_positive := by
  intro L hL n hn ζ hζ hsimple
  obtain ⟨X, _, hcard, hmeasure⟩ :=
    ζ.exists_finset_sum_dirac_of_inside (measurableSet_box n) hζ.1 hζ.2 hsimple
  exact lemma_3_1_positive_of_finset L hL n hn ζ hζ hsimple X hcard hmeasure

/-- The direct evaluation on the empty sector of Sections 3.1–3.2. -/
theorem lemma_3_1_empty_proof : lemma_3_1_empty := by
  refine ⟨?_, ?_, ?_⟩
  · simp [intrinsicEnergy, Configuration.empty_inside, Configuration.empty_simple]
  · simp [dilationStatistic]
  · intro L hL
    rw [intrinsicEnergy, ite_eq_left ⟨Configuration.empty_inside _, Configuration.empty_simple⟩]
    simp only [Configuration.empty_measure, integral_zero_measure, mul_zero, sub_zero]
    rw [← EReal.coe_add, backgroundEnergy_eq hL]
    congr 1
    ring

end

end SineBetaDLR

end
