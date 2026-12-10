module

public import SineBetaDLR.EnergyPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

def planeVerticalVector : Plane := WithLp.toLp 2 ![0, 1]

/-- The gradient of `π |y|` off the particle axis. Its value on the axis is
chosen by using the lower half-plane representative there. -/
def planarAxisBackgroundField (X : Plane) : Plane :=
  (if 0 < X 1 then Real.pi else -Real.pi) • planeVerticalVector

theorem measurable_planarAxisBackgroundField : Measurable planarAxisBackgroundField := by
  have h1 : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
  have hc : Measurable (fun X : Plane => if 0 < X 1 then Real.pi else -Real.pi) :=
    Measurable.ite (measurableSet_lt measurable_const h1) measurable_const measurable_const
  exact hc.smul measurable_const

theorem memLp_planarAxisBackgroundField_closedBall (p : ℝ≥0∞) (r : ℝ) :
    MemLp planarAxisBackgroundField p (volume.restrict (Metric.closedBall (0 : Plane) r)) := by
  let _ : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) r)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  refine MemLp.of_bound measurable_planarAxisBackgroundField.aestronglyMeasurable
    (Real.pi * ‖planeVerticalVector‖) (ae_of_all _ fun X => ?_)
  unfold planarAxisBackgroundField
  split_ifs <;> simp [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem locallyLq_planarAxisBackgroundField (q : ℝ) : LocallyLq q planarAxisBackgroundField :=
  fun r _ => memLp_planarAxisBackgroundField_closedBall (ENNReal.ofReal q) r

def planeCartesian : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem measurePreserving_planeCartesian : MeasurePreserving planeCartesian volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_piFinTwo (fun _ => ℝ)).symm

theorem planeCartesian_eq (x y : ℝ) :
    planeCartesian (x, y) = onAxis x + y • planeVerticalVector := by
  ext i
  fin_cases i <;> simp [planeCartesian, MeasurableEquiv.piFinTwo, piFinTwoEquiv, onAxis,
    planeVerticalVector]

theorem planeCartesian_fst (x y : ℝ) : planeCartesian (x, y) 0 = x := rfl

theorem planeCartesian_snd (x y : ℝ) : planeCartesian (x, y) 1 = y := rfl

private theorem hasCompactSupport_verticalSlice {φ : Plane → ℝ} (hφ : HasCompactSupport φ)
    (x : ℝ) : HasCompactSupport (fun y : ℝ => φ (onAxis x + y • planeVerticalVector)) := by
  obtain ⟨r, _hr, hR⟩ := hφ.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) r) (fun y hy => ?_)
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hnorm : ‖onAxis x + y • planeVerticalVector‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hAbs : ‖y‖ ≤ ‖onAxis x + y • planeVerticalVector‖ := by
    simpa only [← planeCartesian_eq, planeCartesian_snd] using
      PiLp.norm_apply_le (planeCartesian (x, y)) (1 : Fin 2)
  exact hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hAbs.trans hnorm)

private theorem deriv_verticalSlice {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    deriv (fun t => φ (onAxis x + t • planeVerticalVector)) y =
      fderiv ℝ φ (onAxis x + y • planeVerticalVector) planeVerticalVector := by
  have h := ((hasDerivAt_id y).smul_const planeVerticalVector).const_add (onAxis x)
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y h).deriv

private theorem integral_axis_background_slice {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hS : HasCompactSupport ψ) :
    (∫ y : ℝ, (if 0 < y then Real.pi else -Real.pi) * deriv ψ y) =
      -2 * Real.pi * ψ 0 := by
  have hDeriv : Integrable (deriv ψ) :=
    (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hS.deriv
  let g := fun y : ℝ => (if 0 < y then Real.pi else -Real.pi) * deriv ψ y
  have hg : Integrable g := by
    apply (hDeriv.norm.const_mul Real.pi).mono'
    · exact ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul
        (hψ.continuous_deriv le_rfl).measurable).aestronglyMeasurable
    · filter_upwards with y
      dsimp [g]
      split_ifs <;> simp [abs_of_pos Real.pi_pos]
  have hLower : (∫ y in Iic (0 : ℝ), g y) = -Real.pi * ψ 0 := by
    rw [show (∫ y in Iic (0 : ℝ), g y) = ∫ y in Iic (0 : ℝ), -Real.pi * deriv ψ y from
      setIntegral_congr_fun measurableSet_Iic (fun y hy => by simp [g, not_lt.mpr hy]),
      integral_const_mul, HasCompactSupport.integral_Iic_deriv_eq hψ hS]
  have hUpper : (∫ y in Ioi (0 : ℝ), g y) = Real.pi * (-ψ 0) := by
    rw [show (∫ y in Ioi (0 : ℝ), g y) = ∫ y in Ioi (0 : ℝ), Real.pi * deriv ψ y from
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => by simp [g, show 0 < y from hy]),
      integral_const_mul, HasCompactSupport.integral_Ioi_deriv_eq hψ hS]
  change (∫ y, g y) = _
  rw [← integral_add_compl measurableSet_Iic hg, compl_Iic, hLower, hUpper]
  ring

/-- The vertical background has weak pairing `-2π` times the Lebesgue test
integral on the particle axis. -/
theorem integral_fderiv_planarAxisBackgroundField {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hS : HasCompactSupport φ) :
    (∫ X, fderiv ℝ φ X (planarAxisBackgroundField X)) =
      -2 * Real.pi * ∫ x, φ (onAxis x) := by
  let f := fun X : Plane => fderiv ℝ φ X (planarAxisBackgroundField X)
  have hi : Integrable f := integrable_divergencePairing le_rfl
    (locallyLq_planarAxisBackgroundField 1) hφ hS
  have hiProd : Integrable (f ∘ planeCartesian) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_planeCartesian.integrable_comp_emb planeCartesian.measurableEmbedding).mpr hi
  change (∫ X, f X) = _
  rw [← measurePreserving_planeCartesian.integral_comp planeCartesian.measurableEmbedding]
  change (∫ p, (f ∘ planeCartesian) p) = _
  rw [Measure.volume_eq_prod, integral_prod _ hiProd, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let ψ := fun y : ℝ => φ (onAxis x + y • planeVerticalVector)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  calc
    _ = ∫ y : ℝ, (if 0 < y then Real.pi else -Real.pi) * deriv ψ y := by
      apply integral_congr_ae
      filter_upwards with y
      have hcoord : (onAxis x + y • planeVerticalVector) 1 = y := by
        rw [← planeCartesian_eq, planeCartesian_snd]
      simp only [Function.comp_def, f, planarAxisBackgroundField, map_smul, smul_eq_mul, ψ,
        deriv_verticalSlice hφ, planeCartesian_eq, hcoord]
    _ = -2 * Real.pi * ψ 0 := integral_axis_background_slice hψ (hasCompactSupport_verticalSlice hS x)
    _ = _ := by simp [ψ]


/-- The horizontal particle axis is null for the exact planar volume. -/
theorem ae_plane_coordinate_one_ne_zero : ∀ᵐ X : Plane ∂volume, X 1 ≠ 0 := by
  have hP : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
  have hMeas : MeasurableSet {X : Plane | X 1 ≠ 0} :=
    (measurableSet_eq_fun hP measurable_const).compl
  rw [← measurePreserving_planeCartesian.map_eq,
    ae_map_iff planeCartesian.measurable.aemeasurable hMeas, Measure.volume_eq_prod]
  have hCart (p : ℝ × ℝ) : planeCartesian p 1 = p.2 := rfl
  simp only [hCart]
  exact (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun (measurable_snd (α := ℝ) (β := ℝ)) measurable_const).compl)).mpr
      (ae_of_all _ (fun _ => Measure.ae_ne volume (0 : ℝ)))

end

end SineBetaDLR

end
