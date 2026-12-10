module

public import SineBetaMom.Ensembles
public import Mathlib.Analysis.Fourier.AddCircle

import CBetaE.DysonNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The angular coordinate in turns, with one full turn identified with zero. -/
noncomputable def radiansToTurns (x : ℝ) : UnitAddCircle :=
  (x / (2 * Real.pi) : ℝ)

theorem measurable_radiansToTurns : Measurable radiansToTurns :=
  AddCircle.measurable_mk'.comp (measurable_id.div_const _)

theorem fourier_radiansToTurns (x : ℝ) :
    fourier 1 (radiansToTurns x) = unitPoint x := by
  rw [radiansToTurns, fourier_coe_apply, unitPoint]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem map_angleVolume_to_turns_interval :
    angleVolume.map (fun x : ℝ => x / (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hm : Measurable (fun x : ℝ => x / (2 * Real.pi)) := measurable_id.div_const _
  have hpre :
      (fun x : ℝ => x / (2 * Real.pi)) ⁻¹' Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) =
        Ioc (-Real.pi) Real.pi := by
    ext x
    simp only [Set.mem_preimage, mem_Ioc]
    rw [lt_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith [Real.pi_pos]
  have hmap :
      Measure.map (fun x : ℝ => x / (2 * Real.pi)) volume =
        ENNReal.ofReal (2 * Real.pi) • volume := by
    simpa only [div_eq_mul_inv, inv_inv, abs_of_pos hp]
      using Real.map_volume_mul_right (inv_ne_zero hp.ne')
  rw [angleVolume, angleInterval, restrict_Ico_eq_restrict_Ioc, ← hpre,
    ← Measure.restrict_map hm measurableSet_Ioc, hmap, Measure.restrict_smul]

theorem map_angleVolume_radiansToTurns :
    angleVolume.map radiansToTurns = ENNReal.ofReal (2 * Real.pi) • volume := by
  change angleVolume.map (((↑) : ℝ → UnitAddCircle) ∘ (fun x : ℝ => x / (2 * Real.pi))) = _
  have hm : Measurable (fun x : ℝ => x / (2 * Real.pi)) := measurable_id.div_const _
  rw [← Measure.map_map AddCircle.measurable_mk' hm,
    map_angleVolume_to_turns_interval, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    (UnitAddCircle.measurePreserving_mk (-1 / 2)).map_eq]

/-- Normalized Haar measure on the torus with each coordinate measured in turns. -/
noncomputable def turnsVolume (N : ℕ) : Measure (Fin N → UnitAddCircle) :=
  Measure.pi fun _ => volume

theorem map_anglesVolume_radiansToTurns (N : ℕ) :
    (anglesVolume N).map (fun θ j => radiansToTurns (θ j)) =
      (ENNReal.ofReal (2 * Real.pi)) ^ N • turnsVolume N := by
  let : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi) • (volume : Measure UnitAddCircle)) :=
    Measure.smul_finite volume ENNReal.ofReal_ne_top
  have h := measurePreserving_pi
    (fun _ : Fin N => angleVolume)
    (fun _ : Fin N => ENNReal.ofReal (2 * Real.pi) • (volume : Measure UnitAddCircle))
    (f := fun _ : Fin N => radiansToTurns)
    (fun _ => ⟨measurable_radiansToTurns, map_angleVolume_radiansToTurns⟩)
  refine h.map_eq.trans ?_
  unfold turnsVolume
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Circular Vandermonde weight in turns. -/
noncomputable def turnsWeight {N : ℕ} (β : ℝ) (θ : Fin N → UnitAddCircle) : ℝ :=
  pairProduct fun i j => ‖fourier 1 (θ i) - fourier 1 (θ j)‖ ^ β

theorem circularWeight_eq_turnsWeight {N : ℕ} (β : ℝ) (θ : Angles N) :
    circularWeight β θ = turnsWeight β (fun j => radiansToTurns (θ j)) := by
  simp only [turnsWeight, circularWeight, fourier_radiansToTurns]

theorem continuous_turnsWeight {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (turnsWeight (N := N) β) := by
  unfold turnsWeight pairProduct
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  split_ifs
  · apply Continuous.rpow_const
    · exact (((fourier 1).continuous.comp (continuous_apply i)).sub
        ((fourier 1).continuous.comp (continuous_apply j))).norm
    · intro θ
      exact Or.inr hβ
  · exact continuous_const

theorem circularZ_eq_turnsIntegral (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    circularZ β N = (2 * Real.pi) ^ N * ∫ θ, turnsWeight β θ ∂turnsVolume N := by
  have hm : Measurable (fun (θ : Angles N) j => radiansToTurns (θ j)) :=
    Measurable.of_eval fun j => measurable_radiansToTurns.comp (measurable_pi_apply j)
  have h := integral_map (μ := anglesVolume N) hm.aemeasurable
    (f := turnsWeight β) (continuous_turnsWeight hβ).aestronglyMeasurable
  simp only [← circularWeight_eq_turnsWeight] at h
  rw [circularZ, ← h, map_anglesVolume_radiansToTurns, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private theorem cbetae_torusMeasure_eq_turnsVolume (N : ℕ) :
    CBetaE.torusMeasure N = turnsVolume N := by
  unfold CBetaE.torusMeasure turnsVolume
  congr 1
  funext j
  change AddCircle.haarAddCircle = (volume : Measure UnitAddCircle)
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

                                                                        
                                               
theorem circularZ_eq_dysonCircularZ (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    circularZ β N = dysonCircularZ β N := by
  have hNorm : CBetaE.cbetaNormalization N β *
      (∫ θ, turnsWeight β θ ∂turnsVolume N) = 1 := by
    rw [← integral_const_mul, ← cbetae_torusMeasure_eq_turnsVolume]
    exact CBetaE.integral_cbetaDensity N hβ
  have h1 : 0 < Real.Gamma (1 + β / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hN : 0 < Real.Gamma (1 + (N : ℝ) * β / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hIntegral : (∫ θ, turnsWeight β θ ∂turnsVolume N) =
      Real.Gamma (1 + (N : ℝ) * β / 2) / Real.Gamma (1 + β / 2) ^ N := by
    unfold CBetaE.cbetaNormalization at hNorm
    rw [div_mul_eq_mul_div] at hNorm
    have hEq := (div_eq_iff hN.ne').1 hNorm
    apply (eq_div_iff (pow_ne_zero _ h1.ne')).2
    simpa only [one_mul, mul_comm] using hEq
  rw [circularZ_eq_turnsIntegral N hβ.le, hIntegral, dysonCircularZ, mul_div_assoc ((2 * Real.pi) ^ N),
    mul_comm β (N : ℝ)]

end SineBetaMom

end
