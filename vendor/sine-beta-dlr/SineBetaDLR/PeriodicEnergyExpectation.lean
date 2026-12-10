module

public import SineBetaDLR.PeriodicEnergy
public import SineBetaDLR.GibbsEntropy
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

/-- The Dyson partition function with the reference Haar measure of mass one. -/
def circularGammaPartition (β : ℝ) (N : ℕ) : ℝ :=
  Real.Gamma (1 + (N : ℝ) * β / 2) / Real.Gamma (1 + β / 2) ^ N

private theorem log_circularGammaPartition {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    Real.log (circularGammaPartition β N) =
      Real.log (Real.Gamma (1 + (N : ℝ) * β / 2)) -
        (N : ℝ) * Real.log (Real.Gamma (1 + β / 2)) := by
  unfold circularGammaPartition
  rw [Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne'
    (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _).ne', Real.log_pow]

/-- A single adjacent secant of log Gamma yields the coercive part of the
Dyson partition ratio. The unit step uses the exact Gamma recurrence. -/
theorem log_gamma_double_secant {a : ℝ} (ha : 0 < a) :
    a * Real.log a ≤ Real.log (Real.Gamma (1 + 2 * a)) -
      Real.log (Real.Gamma (1 + a)) := by
  have h := Real.convexOn_log_Gamma.slope_mono_adjacent
    (x := a) (y := 1 + a) (z := 1 + 2 * a) (mem_Ioi.mpr ha) (mem_Ioi.mpr (by positivity))
    (by linarith) (by linarith)
  simp only [Function.comp_apply] at h
  have h₁ : Real.log (Real.Gamma (1 + a)) - Real.log (Real.Gamma a) = Real.log a := by
    rw [add_comm 1 a, Real.Gamma_add_one ha.ne', Real.log_mul ha.ne'
      (Real.Gamma_pos_of_pos ha).ne']
    ring
  rw [h₁, show 1 + a - a = 1 by ring, div_one,
    show 1 + 2 * a - (1 + a) = a by ring, le_div_iff₀ ha] at h
  simpa only [mul_comm a] using h

/-- The constant left after cancellation of the extensive (N\log N) terms. -/
def circularPeriodicEnergyExpectationConstant (β : ℝ) : ℝ :=
  (4 / β) * (Real.log (Real.Gamma (1 + β / 2)) - Real.log (Real.Gamma (1 + β / 4))) -
    Real.log (β / 4) - Real.log (2 * Real.pi)

private theorem periodicCoordinatePartition_finite {β : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) :
    0 < periodicCoordinatePartition β N ∧ periodicCoordinatePartition β N < ⊤ := by
  rw [periodicCoordinatePartition_eq_circular β N hN]
  exact ⟨circularPartition_pos β N, circularPartition_lt_top hβ.le N⟩

/-- The exact exponential moment of the Hamiltonian is the partition ratio.
The quotient-collision sector has density zero for both laws. -/
theorem lintegral_exp_periodicHamiltonianValue {b β : ℝ} (N : ℕ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp ((β - b) * periodicHamiltonianValue (N : ℝ) u))
      ∂periodicCoordinateGibbs β N) =
      (periodicCoordinatePartition β N)⁻¹ * periodicCoordinatePartition b N := by
  let μ := independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))
  have hF : Measurable (fun u => ENNReal.ofReal
      (Real.exp ((β - b) * periodicHamiltonianValue (N : ℝ) u))) :=
    ((measurable_periodicHamiltonianValue N (N : ℝ)).const_mul _).exp.ennreal_ofReal
  unfold periodicCoordinateGibbs
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul μ (measurable_periodicCoordinateWeight β N) hF]
  congr 1
  apply lintegral_congr
  intro u
  by_cases hinj : Function.Injective (fun i => (u i : AddCircle (N : ℝ)))
  · simp only [Pi.mul_apply, periodicCoordinateWeight, ite_eq_left hinj]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  · simp only [Pi.mul_apply, periodicCoordinateWeight, ite_eq_right hinj, zero_mul]

theorem integral_periodicHamiltonianValue_le_log_partition_ratio {b β : ℝ}
    (hb : 0 < b) (hbβ : b < β) {N : ℕ} (hN : 0 < N) :
    (β - b) * (∫ u, periodicHamiltonianValue (N : ℝ) u ∂periodicCoordinateGibbs β N) ≤
      Real.log (periodicCoordinatePartition b N).toReal -
        Real.log (periodicCoordinatePartition β N).toReal := by
  have hβ := hb.trans hbβ
  have hβZ := periodicCoordinatePartition_finite hβ hN
  have hbZ := periodicCoordinatePartition_finite hb hN
  let μ := periodicCoordinateGibbs β N
  let F := fun u : Fin N → ℝ => (β - b) * periodicHamiltonianValue (N : ℝ) u
  let : IsProbabilityMeasure μ := periodicCoordinateGibbs_probability hβ N hN
  have hF : Integrable F μ := (integrable_periodicHamiltonianValue_gibbs hβ N hN).const_mul _
  have hI : Integrable (fun u => Real.exp (F u)) μ := by
    refine ⟨((measurable_periodicHamiltonianValue N (N : ℝ)).const_mul _).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (Real.exp_nonneg _)]
    rw [lintegral_exp_periodicHamiltonianValue (b := b)]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hβZ.1) hbZ.2
  have hJ := exp_integral_le_of_integrable μ F hF hI
  have hLog := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hLog
  have hExp :
      (∫ u, Real.exp (F u) ∂μ) =
        (periodicCoordinatePartition β N).toReal⁻¹ * (periodicCoordinatePartition b N).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
      hI.aestronglyMeasurable]
    rw [lintegral_exp_periodicHamiltonianValue (b := b), ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hPosβ : 0 < (periodicCoordinatePartition β N).toReal := ENNReal.toReal_pos hβZ.1.ne' hβZ.2.ne
  have hPosb : 0 < (periodicCoordinatePartition b N).toReal := ENNReal.toReal_pos hbZ.1.ne' hbZ.2.ne
  rw [hExp, Real.log_mul (inv_ne_zero hPosβ.ne') hPosb.ne', Real.log_inv] at hLog
  simpa only [F, integral_const_mul, sub_eq_add_neg, add_comm] using hLog

/-- Dyson normalization alone gives the upper bound on the mean periodic
renormalized energy in (31), with a constant independent of the particle count. -/
theorem integral_periodicEnergyValue_le_of_gammaPartition {β : ℝ} (hβ : 0 < β)
    (hZ : ∀ b : ℝ, 0 < b → ∀ N : ℕ, 0 < N →
      (periodicCoordinatePartition b N).toReal = circularGammaPartition b N) :
    ∀ N : ℕ, 0 < N →
      (∫ u, periodicEnergyValue N u ∂periodicCoordinateGibbs β N) ≤
        circularPeriodicEnergyExpectationConstant β * (N : ℝ) := by
  intro N hN
  let μ := periodicCoordinateGibbs β N
  let : IsProbabilityMeasure μ := periodicCoordinateGibbs_probability hβ N hN
  let H := ∫ u, periodicHamiltonianValue (N : ℝ) u ∂μ
  let a := (N : ℝ) * β / 4
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 < a := by dsimp [a]; positivity
  have h := integral_periodicHamiltonianValue_le_log_partition_ratio (b := β / 2) (β := β)
    (half_pos hβ) (by linarith only [hβ]) hN
  rw [hZ (β / 2) (half_pos hβ) N hN, hZ β hβ N hN, log_circularGammaPartition (half_pos hβ),
    log_circularGammaPartition hβ] at h
  have hSec := log_gamma_double_secant ha
  rw [show 1 + 2 * a = 1 + (N : ℝ) * β / 2 by dsimp [a]; ring,
    show 1 + a = 1 + (N : ℝ) * (β / 2) / 2 by dsimp [a]; ring] at hSec
  have hLogA : Real.log a = Real.log (N : ℝ) + Real.log (β / 4) := by
    rw [show a = (N : ℝ) * (β / 4) by dsimp [a]; ring,
      Real.log_mul hNr.ne' (by positivity)]
  rw [hLogA] at hSec
  have hH :
      (β / 2) * H ≤
        (N : ℝ) * (Real.log (Real.Gamma (1 + β / 2)) -
          Real.log (Real.Gamma (1 + β / 4))) -
        a * (Real.log (N : ℝ) + Real.log (β / 4)) := by
    change (β - β / 2) * H ≤ _ at h
    rw [show 1 + β / 2 / 2 = 1 + β / 4 by ring] at h
    linarith only [h, hSec]
  have hEnergy :
      (∫ u, periodicEnergyValue N u ∂μ) =
        2 * H + (N : ℝ) * periodicNormalization (N : ℝ) := by
    simp_rw [periodicEnergyValue_eq_two_hamiltonian N hN]
    rw [integral_add, integral_const_mul, integral_const, probReal_univ, one_smul]
    · exact (integrable_periodicHamiltonianValue_gibbs hβ N hN).const_mul _
    · exact integrable_const _
  rw [show periodicCoordinateGibbs β N = μ from rfl, hEnergy, periodicNormalization,
    Real.log_div hNr.ne' (by positivity), circularPeriodicEnergyExpectationConstant]
  apply (le_of_mul_le_mul_left ?_ (show 0 < β / 4 by positivity))
  calc
    β / 4 * (2 * H + (N : ℝ) * (Real.log (N : ℝ) - Real.log (2 * Real.pi))) =
        β / 2 * H + a * (Real.log (N : ℝ) - Real.log (2 * Real.pi)) := by dsimp [a]; ring
    _ ≤ _ := by
      refine (add_le_add_left hH _).trans_eq ?_
      dsimp [a]
      field_simp
      ring

end

end SineBetaDLR

end
