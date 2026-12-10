module

public import SineBetaDLR.PeriodicFieldCompactnessFiniteLaw
public import SineBetaDLR.PeriodicCutoffBudgets
public import SineBetaDLR.PeriodicElectricCompatibilityTruncated
public import SineBetaDLR.HuaPickrellNativeLimit
public import SineBetaDLR.VagueLocalConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

local instance periodicCircularField_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- A positive countable family of cutoffs for coding the same periodic field. -/
def periodicFieldLimitCutoff (k : ℕ) : ℝ := ((k : ℝ) + 4)⁻¹

theorem periodicFieldLimitCutoff_pos (k : ℕ) : 0 < periodicFieldLimitCutoff k := by
  unfold periodicFieldLimitCutoff
  positivity

theorem periodicFieldLimitCutoff_le_initial (k : ℕ) :
    periodicFieldLimitCutoff k ≤ periodicFieldLimitCutoff 0 := by
  unfold periodicFieldLimitCutoff
  apply inv_anti₀ (by positivity)
  simp only [Nat.cast_zero, zero_add]
  linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

theorem tendsto_periodicFieldLimitCutoff :
    Tendsto periodicFieldLimitCutoff atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall periodicFieldLimitCutoff_pos⟩
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)

/-- The exact truncations of the finite circular field on its full periodic lift. -/
abbrev periodicCircularTruncations (N : ℕ) (hN : 0 < N) (k : ℕ) :=
  periodicCircularCutoffField N hN (periodicFieldLimitCutoff k)

theorem measurable_periodicCircularTruncations (N : ℕ) (hN : 0 < N) (k : ℕ) :
    Measurable (periodicCircularTruncations N hN k) :=
  measurable_periodicCircularCutoffField N hN (periodicFieldLimitCutoff k)

theorem memLp_periodicCircularTruncations (N : ℕ) (hN : 0 < N)
    (k : ℕ) (j : ℤ) (θ : Fin N → CircularAngle) :
    MemLp (fun X => periodicCircularTruncations N hN k (θ, X + onAxis (j : ℝ)))
      2 (volume.restrict (periodicFieldCell 0)) := by
  have hS : periodicFieldCell j ⊆ strip (|(j : ℝ)| + 1) := by
    intro X hX
    change (j : ℝ) ≤ X 0 ∧ X 0 < (j : ℝ) + 1 at hX
    exact ⟨by linarith [neg_abs_le (j : ℝ), hX.1],
      by linarith [le_abs_self (j : ℝ), hX.2]⟩
  have hL := memLp_two_periodicPlanarTruncatedField_strip hN (centeredPeriodicTuple N hN θ)
    (periodicFieldLimitCutoff_pos k) (|(j : ℝ)| + 1)
  have hBase : MemLp (fun X => periodicCircularTruncations N hN k (θ, X)) 2
      (volume.restrict (periodicFieldCell j)) :=
    hL.mono_measure (Measure.restrict_mono_set _ hS)
  exact hBase.comp_measurePreserving (measurePreserving_periodicFieldCell_shift j)

/-- The finite field and its configuration are pushed forward from one
circular angle sample, with every cutoff and unit cell in the joint code. -/
def periodicCircularFieldSampleLaw (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    ProbabilityMeasure PeriodicFieldSample :=
  periodicFieldSampleLaw (periodicCircularTruncations N hN) (memLp_periodicCircularTruncations N hN)
    ⟨circularAngleLaw β N, circularAngleLaw_probability hβ N⟩ (periodicCircularLift N hN)

@[simp]
theorem periodicCircularFieldSampleLaw_fst (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    (periodicCircularFieldSampleLaw β hβ N hN).map Prod.fst = periodicCircularProcess β hβ N hN :=
  periodicFieldSampleLaw_fst _ _ (measurable_periodicCircularLift N hN)
    (measurable_periodicCircularTruncations N hN)

theorem periodicCircularFieldSampleLaw_translate (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    (j : ℤ) : (periodicCircularFieldSampleLaw β hβ N hN).map (translatePeriodicFieldSample j) =
      periodicCircularFieldSampleLaw β hβ N hN := by
  refine periodicFieldSampleLaw_translate _ _ (measurable_periodicCircularLift N hN)
    (measurable_periodicCircularTruncations N hN)
    (S := (periodicCircularHorizontalAction N hN).act (j : ℝ)) ⟨?_, ?_⟩ ?_ ?_
  · exact (periodicCircularHorizontalAction N hN).measurable_fixed _
  · exact periodicCircularHorizontalAction_stationary β N hN _
  · exact ae_of_all _ (periodicCircularHorizontalAction_configuration N hN (j : ℝ))
  · exact ae_of_all _ fun θ k => ae_of_all _
      (periodicCircularCutoffField_covariance N hN (periodicFieldLimitCutoff k) (j : ℝ) θ)

/-- Uniform bound on the unscaled second moment for each field coordinate. -/
def periodicCircularFieldMomentBound (β ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi) * (circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε))

theorem periodicCircularFieldMomentBound_lt_top (β ε : ℝ) :
    periodicCircularFieldMomentBound β ε < ⊤ := ENNReal.ofReal_lt_top

/-- The code's moment equals the actual whole-height cell integral. -/
theorem periodicCircularFieldSampleLaw_moment_eq {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) (k : ℕ) (j : ℤ) :
    (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,j))
      ∂(periodicCircularFieldSampleLaw β hβ N hN).toMeasure) =
      ∫⁻ θ, horizontalCellMass (fun p => ENNReal.ofReal (‖periodicCircularTruncations N hN k p‖ ^ 2))
        θ (j : ℝ) ((j : ℝ) + 1) ∂circularAngleLaw β N :=
  periodicFieldSampleLaw_integrated_sq (periodicCircularTruncations N hN)
    (memLp_periodicCircularTruncations N hN)
    (μ := (⟨circularAngleLaw β N, circularAngleLaw_probability hβ N⟩ : ProbabilityMeasure (Fin N → CircularAngle)))
    (measurable_periodicCircularLift N hN) (measurable_periodicCircularTruncations N hN) k j

end

end SineBetaDLR

end
