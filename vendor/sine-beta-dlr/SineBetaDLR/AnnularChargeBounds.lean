module

public import SineBetaDLR.AnnularTestApproximation
public import SineBetaDLR.EnergyPairing

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

theorem measurable_annularTest (α η : ℝ) : Measurable (annularTest α η) := by
  unfold annularTest
  apply Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const
  apply Measurable.ite (measurableSet_lt measurable_norm measurable_const) _ measurable_const
  exact (Real.measurable_log.comp (measurable_const.div measurable_norm)).neg

/-- Every annular test is nonpositive, including its continuous value at the
origin and its outer boundary. -/
theorem annularTest_nonpos {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    annularTest α η X ≤ 0 := by
  unfold annularTest
  split_ifs with ha hη
  · exact neg_nonpos.mpr (Real.log_nonneg ((one_le_div hα).mpr hαη.le))
  · have hn : 0 < ‖X‖ := hα.trans (not_le.mp ha)
    exact neg_nonpos.mpr (Real.log_nonneg ((one_le_div hn).mpr hη.le))
  · rfl

/-- The inner plateau is a lower bound throughout the plane. -/
theorem neg_log_ratio_le_annularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    -Real.log (η / α) ≤ annularTest α η X := by
  have hη := hα.trans hαη
  unfold annularTest
  split_ifs with ha hηX
  · rfl
  · have hn : 0 < ‖X‖ := hα.trans (not_le.mp ha)
    apply neg_le_neg
    exact Real.log_le_log (div_pos hη hn)
      (div_le_div_of_nonneg_left hη.le hα (not_le.mp ha).le)
  · exact neg_nonpos.mpr (Real.log_nonneg ((one_le_div hα).mpr hαη.le))

theorem norm_annularTest_le {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    ‖annularTest α η X‖ ≤ Real.log (η / α) := by
  rw [Real.norm_eq_abs, abs_of_nonpos (annularTest_nonpos hα hαη X)]
  linarith [neg_log_ratio_le_annularTest hα hαη X]

/-- Away from the logarithmic point convention, the negative annular test is
bounded above by the actual Coulomb truncation potential. -/
theorem neg_truncationPotential_le_annularTest {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {X : Plane} (hX : X ≠ 0) :
    -truncationPotential η X ≤ annularTest α η X := by
  rw [annularTest_eq_truncationPotential_sub hα hαη hX]
  linarith [truncationPotential_nonneg α X]

private theorem onAxis_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : onAxis x ≠ 0 := by
  intro h
  have he := congrArg norm h
  rw [norm_onAxis, norm_zero, abs_eq_zero] at he
  exact hx he

private theorem axis_truncation_eq_indicator_ae {η : ℝ} (hη : 0 < η) :
    (fun x => truncationPotential η (onAxis x)) =ᵐ[volume]
      (Ioo (-η) η).indicator (fun x => Real.log η - Real.log x) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  have hX := onAxis_ne_zero_of_ne_zero hx
  have hn : 0 < |x| := abs_pos.mpr hx
  by_cases hnorm : |x| < η
  · rw [Set.indicator_of_mem (abs_lt.mp hnorm), truncationPotential, ite_eq_right hX,
      norm_onAxis, max_eq_left (Real.log_nonneg ((one_le_div hn).mpr hnorm.le)),
      Real.log_div hη.ne' (abs_ne_zero.mpr hx), Real.log_abs]
  · rw [Set.indicator_of_notMem (fun hm => hnorm (abs_lt.mpr hm)),
      truncationPotential_eq_zero_of_le hη (by simpa only [norm_onAxis] using not_lt.mp hnorm)]

                                                                          
                                                                                    
theorem integrable_axis_truncationPotential {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => truncationPotential η (onAxis x)) volume := by
  have hi : IntegrableOn (fun x : ℝ => Real.log η - Real.log x) (Ioo (-η) η) volume :=
    ((intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').1).mono_set Ioo_subset_Ioc_self
  have hInd : Integrable ((Ioo (-η) η).indicator (fun x : ℝ => Real.log η - Real.log x)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hi
  exact hInd.congr (axis_truncation_eq_indicator_ae hη).symm

theorem integral_axis_truncationPotential {η : ℝ} (hη : 0 < η) :
    (∫ x, truncationPotential η (onAxis x)) = 2 * η := by
  rw [integral_congr_ae (axis_truncation_eq_indicator_ae hη), integral_indicator measurableSet_Ioo,
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (-η) η =ᵐ[volume] Ioc (-η) η),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, Real.log_neg_eq_log]
  simp only [smul_eq_mul]
  ring

private theorem onAxis_sub (x a : ℝ) : onAxis x - onAxis a = onAxis (x - a) := by
  ext i
  fin_cases i <;> simp [onAxis]

/-- The negative annular test has an ordinary integrable axis background. -/
theorem integrable_neg_annularTest_axis {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    Integrable (fun x => -annularTest α η (onAxis x)) volume := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  apply ((integrable_axis_truncationPotential (hα.trans hαη)).sub
    (integrable_axis_truncationPotential hα)).congr
  filter_upwards [h0] with x hx
  change truncationPotential η (onAxis x) - truncationPotential α (onAxis x) = -annularTest α η (onAxis x)
  rw [annularTest_eq_truncationPotential_sub hα hαη (onAxis_ne_zero_of_ne_zero hx)]
  ring

/-- In fact the background mass is `2(η−α)`, stronger than the `2η` bound used
in the charge comparison. -/
theorem integral_neg_annularTest_axis {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    (∫ x, -annularTest α η (onAxis x)) = 2 * (η - α) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have he : (fun x => -annularTest α η (onAxis x)) =ᵐ[volume]
      (fun x => truncationPotential η (onAxis x) - truncationPotential α (onAxis x)) := by
    filter_upwards [h0] with x hx
    rw [annularTest_eq_truncationPotential_sub hα hαη (onAxis_ne_zero_of_ne_zero hx)]
    ring
  rw [integral_congr_ae he, integral_sub (integrable_axis_truncationPotential (hα.trans hαη))
    (integrable_axis_truncationPotential hα), integral_axis_truncationPotential (hα.trans hαη),
    integral_axis_truncationPotential hα]
  ring

theorem integrable_neg_annularTest_axis_sub {α η : ℝ} (hα : 0 < α) (hαη : α < η) (a : ℝ) :
    Integrable (fun x => -annularTest α η (onAxis x - onAxis a)) volume := by
  simp_rw [onAxis_sub]
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
  have hm : MeasurableEmbedding (fun x : ℝ => x - a) := by
    have he : MeasurableEmbedding (fun x : ℝ => x + -a) :=
      (Homeomorph.addRight (-a)).measurableEmbedding
    simpa only [sub_eq_add_neg] using he
  exact (hmp.integrable_comp_emb hm).mpr (integrable_neg_annularTest_axis hα hαη)

theorem integral_neg_annularTest_axis_sub {α η : ℝ} (hα : 0 < α) (hαη : α < η) (a : ℝ) :
    (∫ x, -annularTest α η (onAxis x - onAxis a)) = 2 * (η - α) := by
  simp_rw [onAxis_sub]
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
  have hm : MeasurableEmbedding (fun x : ℝ => x - a) := by
    have he : MeasurableEmbedding (fun x : ℝ => x + -a) :=
      (Homeomorph.addRight (-a)).measurableEmbedding
    simpa only [sub_eq_add_neg] using he
  have he := hmp.integral_comp hm (fun x => -annularTest α η (onAxis x))
  exact he.trans (integral_neg_annularTest_axis hα hαη)

theorem integral_neg_annularTest_axis_sub_le {α η : ℝ} (hα : 0 < α) (hαη : α < η) (a : ℝ) :
    (∫ x, -annularTest α η (onAxis x - onAxis a)) ≤ 2 * η := by
  rw [integral_neg_annularTest_axis_sub hα hαη a]
  linarith


/-- Every translated circle pairing is finite, without separation hypotheses
on the centres or on the circle radius. -/
theorem integrable_annularTest_circle_shift {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (r : ℝ) (A : Plane) :
    Integrable (fun X => annularTest α η (X + A)) (truncationCircleMeasure r) :=
  (integrable_const (Real.log (η / α))).mono'
    ((measurable_annularTest α η).comp (measurable_id.add_const A)).aestronglyMeasurable
    (ae_of_all _ (fun X => norm_annularTest_le hα hαη (X + A)))

/-- The self interaction of an inner smeared charge has the exact plateau
value, so the multiplicity diagonal is never discarded. -/
theorem integral_annularTest_inner_circle {α η : ℝ} (hα : 0 < α) (_hαη : α < η) :
    (∫ X, annularTest α η X ∂truncationCircleMeasure α) = -Real.log (η / α) := by
  have he : (fun X => annularTest α η X) =ᵐ[truncationCircleMeasure α]
      (fun _ => -Real.log (η / α)) := by
    filter_upwards [ae_truncationCircleMeasure_norm α] with X hX
    rw [abs_of_pos hα] at hX
    simp only [annularTest, hX, le_refl, ite_true]
  rw [integral_congr_ae he]
  simp

/-- On the outer circle the annular self interaction vanishes exactly. -/
theorem integral_annularTest_outer_circle {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    (∫ X, annularTest α η X ∂truncationCircleMeasure η) = 0 := by
  have hη := hα.trans hαη
  have he : (fun X => annularTest α η X) =ᵐ[truncationCircleMeasure η] (fun _ => 0) := by
    filter_upwards [ae_truncationCircleMeasure_norm η] with X hX
    rw [abs_of_pos hη] at hX
    simp only [annularTest, hX, not_le.mpr hαη, ite_false, lt_self_iff_false]
  rw [integral_congr_ae he]
  simp

theorem planeCircleAverage_annularTest_inner {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    planeCircleAverage α (annularTest α η) = -Real.log (η / α) := by
  rw [← integral_truncationCircleMeasure α _ (measurable_annularTest α η)]
  exact integral_annularTest_inner_circle hα hαη

theorem planeCircleAverage_annularTest_outer {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    planeCircleAverage η (annularTest α η) = 0 := by
  rw [← integral_truncationCircleMeasure η _ (measurable_annularTest α η)]
  exact integral_annularTest_outer_circle hα hαη

/-- Cross pairings have the same nonpositive sign even if centres coincide. -/
theorem integral_annularTest_circle_shift_nonpos {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (r : ℝ) (A : Plane) :
    (∫ X, annularTest α η (X + A) ∂truncationCircleMeasure r) ≤ 0 :=
  integral_nonpos (fun X => annularTest_nonpos hα hαη (X + A))

theorem planeCircleAverage_annularTest_shift_nonpos {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (r : ℝ) (A : Plane) :
    planeCircleAverage r (fun X => annularTest α η (X + A)) ≤ 0 := by
  rw [← integral_truncationCircleMeasure r (fun X => annularTest α η (X + A))
    ((measurable_annularTest α η).comp (measurable_id.add_const A))]
  exact integral_annularTest_circle_shift_nonpos hα hαη r A

/-- Finite labelled charge bound. Repeated labels only add further nonpositive
cross terms; each of the `n` self terms is kept explicitly. -/
theorem sum_annularTest_inner_circle_le_diagonal {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {n : ℕ} (A : Fin n → Plane) :
    (∑ i, ∑ j, ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure α) ≤
      -(n : ℝ) * Real.log (η / α) := by
  have hrow (i : Fin n) :
      (∑ j, ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure α) ≤ -Real.log (η / α) := by
    have hself : (∫ X, annularTest α η (X + A i - A i) ∂truncationCircleMeasure α) = -Real.log (η / α) := by
      simpa only [add_sub_cancel_right] using integral_annularTest_inner_circle hα hαη
    rw [← hself]
    have he : (∑ j, ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure α) ≤
        ∑ j ∈ ({i} : Finset (Fin n)), ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure α := by
      apply Finset.sum_le_sum_of_subset_of_nonpos (by simp)
      intro j _ _
      have he := integral_annularTest_circle_shift_nonpos hα hαη α (A i - A j)
      simpa only [add_sub_assoc] using he
    simpa using he
  calc
    _ ≤ ∑ _i : Fin n, -Real.log (η / α) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = _ := by simp

theorem sum_annularTest_outer_circle_nonpos {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {n : ℕ} (A : Fin n → Plane) :
    (∑ i, ∑ j, ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure η) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  apply Finset.sum_nonpos
  intro j _
  have he := integral_annularTest_circle_shift_nonpos hα hαη η (A i - A j)
  simpa only [add_sub_assoc] using he


/-- The finite background charge is integrable, including repeated centres. -/
theorem integrable_sum_neg_annularTest_axis_sub {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun x => ∑ i, -annularTest α η (onAxis x - onAxis (a i))) volume :=
  integrable_finsetSum _ (fun i _ => integrable_neg_annularTest_axis_sub hα hαη (a i))

theorem integral_sum_neg_annularTest_axis_sub {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {n : ℕ} (a : Fin n → ℝ) :
    (∫ x, ∑ i, -annularTest α η (onAxis x - onAxis (a i))) = 2 * (n : ℝ) * (η - α) := by
  calc
    _ = ∑ i, ∫ x, -annularTest α η (onAxis x - onAxis (a i)) := by
      simpa using integral_finsetSum Finset.univ (fun i _ => integrable_neg_annularTest_axis_sub hα hαη (a i))
    _ = ∑ _i : Fin n, 2 * (η - α) := Finset.sum_congr rfl (fun i _ => integral_neg_annularTest_axis_sub hα hαη (a i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem integral_sum_neg_annularTest_axis_sub_le {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    {n : ℕ} (a : Fin n → ℝ) :
    (∫ x, ∑ i, -annularTest α η (onAxis x - onAxis (a i))) ≤ 2 * (n : ℝ) * η := by
  rw [integral_sum_neg_annularTest_axis_sub hα hαη a]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hα.le) (by positivity)

/-- The same multiplicity-aware self bound with the finite sum inside the
circle average, matching the test used in a finite-field comparison. -/
theorem sum_planeCircleAverage_annularTest_inner_le_diagonal {α η : ℝ}
    (hα : 0 < α) (hαη : α < η) {n : ℕ} (A : Fin n → Plane) :
    (∑ i, planeCircleAverage α (fun X => ∑ j, annularTest α η (X + A i - A j))) ≤
      -(n : ℝ) * Real.log (η / α) := by
  have he (i : Fin n) : planeCircleAverage α (fun X => ∑ j, annularTest α η (X + A i - A j)) =
      ∑ j, ∫ X, annularTest α η (X + A i - A j) ∂truncationCircleMeasure α := by
    have hm : Measurable (fun X : Plane => ∑ j, annularTest α η (X + A i - A j)) :=
      Finset.measurable_sum _ (fun j _ => (measurable_annularTest α η).comp
        ((measurable_id.add_const (A i)).sub_const (A j)))
    rw [← integral_truncationCircleMeasure α (fun X => ∑ j, annularTest α η (X + A i - A j)) hm]
    simpa using integral_finsetSum Finset.univ (fun j _ => show
      Integrable (fun X => annularTest α η (X + A i - A j)) (truncationCircleMeasure α) from by
        simpa only [add_sub_assoc] using integrable_annularTest_circle_shift hα hαη α (A i - A j))
  simp_rw [he]
  exact sum_annularTest_inner_circle_le_diagonal hα hαη A

end
end SineBetaDLR
end
