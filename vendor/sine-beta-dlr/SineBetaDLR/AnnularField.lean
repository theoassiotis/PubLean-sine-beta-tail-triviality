module

public import SineBetaDLR.TestPairingApproximation
public import SineBetaDLR.AnnularTestApproximation
public import SineBetaDLR.EnergyStrip

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

/-- Sum of continuous annular potentials for a finite labelled configuration. -/
def finiteAnnularTest {n : ℕ} (u : Fin n → ℝ) (α η : ℝ) (X : Plane) : ℝ :=
  ∑ i, annularTest α η (X - onAxis (u i))

/-- The finite field correction that changes the cutoff from α to η. -/
def finiteAnnularField {n : ℕ} (u : Fin n → ℝ) (α η : ℝ) (X : Plane) : Plane :=
  ∑ i, (truncationGradient α (X - onAxis (u i)) -
    truncationGradient η (X - onAxis (u i)))

theorem finiteAnnularField_eq_cutoffCorrection_sub {n : ℕ} (u : Fin n → ℝ) (α η : ℝ) (X : Plane) :
    finiteAnnularField u α η X = cutoffCorrection (Configuration.ofTuple u) α X -
      cutoffCorrection (Configuration.ofTuple u) η X := by
  unfold finiteAnnularField cutoffCorrection
  rw [Configuration.integral_ofTuple, Configuration.integral_ofTuple, Finset.sum_sub_distrib]

theorem measurable_finiteAnnularField {n : ℕ} (u : Fin n → ℝ) (α η : ℝ) :
    Measurable (finiteAnnularField u α η) := by
  rw [funext (finiteAnnularField_eq_cutoffCorrection_sub u α η)]
  exact (measurable_cutoffCorrection_field _ _).sub (measurable_cutoffCorrection_field _ _)

private def annularApproximation {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    SmoothTestApproximation (annularTest α η)
      (fun X => innerSL ℝ (truncationGradient α X - truncationGradient η X)) := by
  have hη := hα.trans hαη
  have hNorm {X : Plane} (hX : X ∉ Metric.closedBall 0 η) : η < ‖X‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hX
  refine ⟨smoothAnnularTest α η, η, (η ^ 2 - α ^ 2) / (2 * α ^ 2), η / α ^ 2,
    contDiff_smoothAnnularTest hα, fun k _ hX => smoothAnnularTest_eq_zero_of_le hη.le k (hNorm hX).le,
    ?_, norm_smoothAnnularTest_le hα hαη, norm_fderiv_smoothAnnularTest_le hα hαη,
    tendsto_smoothAnnularTest hα hαη, ae_tendsto_fderiv_smoothAnnularTest hα hαη⟩
  intro X hx
  have hn := hNorm hx
  simp [truncationGradient, not_lt.mpr (hαη.le.trans hn.le), not_lt.mpr hn.le]

theorem nonempty_finiteAnnularApproximation {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    Nonempty (SmoothTestApproximation (finiteAnnularTest u α η)
      (fun X => innerSL ℝ (finiteAnnularField u α η X))) := by
  have h := SmoothTestApproximation.nonempty_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => ⟨(annularApproximation hα hαη).translate (onAxis (u i))⟩)
  change Nonempty (SmoothTestApproximation (fun X => ∑ i, annularTest α η (X - onAxis (u i)))
    (fun X => innerSL ℝ (finiteAnnularField u α η X)))
  simpa only [finiteAnnularField, map_sum] using h

theorem norm_annularGradient_le {α η : ℝ} (hα : 0 < α) (hαη : α < η) (X : Plane) :
    ‖truncationGradient α X - truncationGradient η X‖ ≤ α⁻¹ := by
  by_cases hx : ‖X‖ < α
  · simp [truncationGradient, hx, hx.trans hαη, inv_nonneg.mpr hα.le]
  · rw [truncationGradient, ite_eq_right hx, zero_sub, norm_neg, norm_truncationGradient]
    split_ifs
    · exact inv_anti₀ hα (le_of_not_gt hx)
    · exact inv_nonneg.mpr hα.le

theorem integrable_sqNorm_finiteAnnularField {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hαη : α < η) :
    Integrable (fun X => ‖finiteAnnularField u α η X‖ ^ 2) := by
  obtain ⟨h⟩ := nonempty_finiteAnnularApproximation u hα hαη
  let f := fun X => ‖finiteAnnularField u α η X‖ ^ 2
  let S := Metric.closedBall (0 : Plane) h.radius
  have hS : Function.support f ⊆ S := by
    intro X hX
    by_contra he
    have hy : innerSL ℝ (finiteAnnularField u α η X) = 0 := h.derivative_zero X he
    have hnorm := congrArg (fun T : Plane →L[ℝ] ℝ => ‖T‖) hy
    rw [innerSL_apply_norm, norm_zero] at hnorm
    exact hX (by simp [f, hnorm])
  apply (integrableOn_iff_integrable_of_support_subset hS).mp
  let _ : IsFiniteMeasure ((volume : Measure Plane).restrict S) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  apply (integrable_const ((((n : ℝ) * α⁻¹) ^ 2))).mono'
    ((measurable_finiteAnnularField u α η).norm.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro X
  have hB : ‖finiteAnnularField u α η X‖ ≤ (n : ℝ) * α⁻¹ := by
    unfold finiteAnnularField
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, α⁻¹ := Finset.sum_le_sum fun i _ => norm_annularGradient_le hα hαη _
      _ = _ := by simp [nsmul_eq_mul]
  change ‖‖finiteAnnularField u α η X‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

private theorem abs_horizontal_diff_le_norm (X : Plane) (x : ℝ) :
    |X 0 - x| ≤ ‖X - onAxis x‖ := by
  simpa [onAxis, Real.norm_eq_abs, PiLp.sub_apply] using
    (PiLp.norm_apply_le (X - onAxis x) 0)

theorem finiteAnnularField_eq_zero_of_notMem_strip {n : ℕ} (u : Fin n → ℝ)
    {α η r : ℝ} (hαη : α < η) (hu : ∀ i, u i ∈ Icc (-r) r)
    {X : Plane} (hX : X ∉ strip (r+η)) :
    finiteAnnularField u α η X = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hx : r + η < |X 0| := lt_of_not_ge fun h => hX (abs_le.mp h)
  have hu' := abs_le.mpr (hu i)
  have hcoords := abs_horizontal_diff_le_norm X (u i)
  have ht : |X 0| ≤ |X 0 - u i| + |u i| := by
    calc
      |X 0| = |X 0 - u i + u i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hn : η < ‖X - onAxis (u i)‖ := by linarith
  simp [truncationGradient, not_lt.mpr (hαη.le.trans hn.le), not_lt.mpr hn.le]

/-- On the narrower strip, the finite correction from the particles in
[-r,r] is the full cutoff change. -/
theorem truncatedField_eq_add_finiteAnnularField_on_inner {n : ℕ}
    (u : Fin n → ℝ) {γ : Configuration} {E : Plane → Plane} {r α η : ℝ}
    (hU : Configuration.ofTuple u = γ.restrict (Icc (-r) r) measurableSet_Icc)
    (hαη : α < η) {X : Plane} (hX : X ∈ strip (r-η)) :
    truncatedField γ E η X = truncatedField γ E α X + finiteAnnularField u α η X := by
  have hRestrict (δ : ℝ) (hδ : δ ≤ η) :
      cutoffCorrection γ δ X = cutoffCorrection (Configuration.ofTuple u) δ X := by
    rw [hU]
    change (∫ x, truncationGradient δ (X - onAxis x) ∂γ.measure) =
      ∫ x in Icc (-r) r, truncationGradient δ (X - onAxis x) ∂γ.measure
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : r < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    have hX' : |X 0| ≤ r-η := abs_le.mpr hX
    have hcoords := abs_horizontal_diff_le_norm X x
    have ht : |x| ≤ |X 0 - x| + |X 0| := by
      calc
        |x| = |x - X 0 + X 0| := by rw [sub_add_cancel]
        _ ≤ _ := by simpa only [abs_sub_comm x (X 0)] using abs_add_le (x - X 0) (X 0)
    have hn : η < ‖X - onAxis x‖ := by linarith
    simp [truncationGradient, not_lt.mpr (hδ.trans hn.le)]
  rw [finiteAnnularField_eq_cutoffCorrection_sub, ← hRestrict α hαη.le, ← hRestrict η le_rfl]
  change E X - cutoffCorrection γ η X = (E X - cutoffCorrection γ α X) +
    (cutoffCorrection γ α X - cutoffCorrection γ η X)
  abel

/-- The finite correction has the difference of the two smeared particle
distributions as its negative divergence. -/
theorem SmoothTestApproximation.integral_pairing_finiteAnnularField {n : ℕ} (u : Fin n → ℝ)
    {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    {φ : Plane → ℝ} {D : Plane → (Plane →L[ℝ] ℝ)}
    (h : SmoothTestApproximation φ D) :
    (∫ X, D X (finiteAnnularField u α η X)) =
      2 * Real.pi * ((∫ x, smearedChargeTest η φ x ∂(Configuration.ofTuple u).measure) -
        ∫ x, smearedChargeTest α φ x ∂(Configuration.ofTuple u).measure) := by
  let γ := Configuration.ofTuple u
  have hA := (locallyLq_cutoffCorrection γ α (by norm_num : (0 : ℝ) < 1) (by norm_num)).locallyIntegrable
    (by norm_num)
  have hEt := (locallyLq_cutoffCorrection γ η (by norm_num : (0 : ℝ) < 1) (by norm_num)).locallyIntegrable
    (by norm_num)
  have hL : LocallyIntegrable (finiteAnnularField u α η) volume := by
    have he : finiteAnnularField u α η = fun X => cutoffCorrection γ α X - cutoffCorrection γ η X :=
      funext (finiteAnnularField_eq_cutoffCorrection_sub u α η)
    rw [he]
    exact hA.sub hEt
  have hP := h.tendsto_fieldPairing hL
  have hRhs := ((h.tendsto_smearedChargePairing γ hη).sub
    (h.tendsto_smearedChargePairing γ hα)).const_mul (2 * Real.pi)
  have hEq (k : ℕ) :
      (∫ X, fderiv ℝ (h.tests k) X (finiteAnnularField u α η X)) =
        2 * Real.pi * ((∫ x, smearedChargeTest η (h.tests k) x ∂γ.measure) -
          ∫ x, smearedChargeTest α (h.tests k) x ∂γ.measure) := by
    have hd : ContDiff ℝ 1 (h.tests k) := (h.smooth k).of_le (by norm_num)
    have hc := h.compact_support k
    have hI₁ := integrable_divergencePairing (q := 1) (by norm_num)
      (locallyLq_cutoffCorrection γ α (by norm_num) (by norm_num)) hd hc
    have hI₂ := integrable_divergencePairing (q := 1) (by norm_num)
      (locallyLq_cutoffCorrection γ η (by norm_num) (by norm_num)) hd hc
    simp_rw [finiteAnnularField_eq_cutoffCorrection_sub, map_sub]
    rw [integral_sub hI₁ hI₂, integral_fderiv_cutoffCorrection γ hα hd hc,
      integral_fderiv_cutoffCorrection γ hη hd hc]
    ring
  simp_rw [hEq] at hP
  exact tendsto_nhds_unique hP hRhs

end

end SineBetaDLR

end
