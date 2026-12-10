module

public import SineBetaDLR.PeriodicElectricEnergyIdentityCell

/-! # Removing the vertical cutoff from the periodic pairing -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaDLR
noncomputable section

def periodicElectricVerticalCutoff (R x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x-R) - Real.smoothTransition (-x-R)

theorem contDiff_periodicElectricVerticalCutoff (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricVerticalCutoff R) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))

theorem periodicElectricVerticalCutoff_eq_one {R x : ℝ} (hx : |x| ≤ R) :
    periodicElectricVerticalCutoff R x = 1 := by
  have ha := abs_le.mp hx
  simp [periodicElectricVerticalCutoff, Real.smoothTransition.zero_of_nonpos (by linarith [ha.2] : x-R ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith [ha.1] : -x-R ≤ 0)]

theorem periodicElectricVerticalCutoff_eq_zero {R x : ℝ} (hR : 0 ≤ R) (hx : R+1 ≤ |x|) :
    periodicElectricVerticalCutoff R x = 0 := by
  by_cases hx' : 0 ≤ x
  · rw [abs_of_nonneg hx'] at hx
    simp [periodicElectricVerticalCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x-R),
      Real.smoothTransition.zero_of_nonpos (by linarith : -x-R ≤ 0)]
  · rw [abs_of_neg (lt_of_not_ge hx')] at hx
    simp [periodicElectricVerticalCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -x-R),
      Real.smoothTransition.zero_of_nonpos (by linarith : x-R ≤ 0)]

theorem periodicElectricVerticalCutoff_mem {R x : ℝ} (hR : 0 ≤ R) :
    periodicElectricVerticalCutoff R x ∈ Icc 0 1 := by
  unfold periodicElectricVerticalCutoff
  by_cases hx : 0 ≤ x
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : -x-R ≤ 0), sub_zero]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x-R ≤ 0), sub_zero]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem smoothTransition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt

private theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

private theorem deriv_smoothTransition_eq_zero_left {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  have hz : Iio (0 : ℝ) ⊆ {y | deriv Real.smoothTransition y = 0} := by
    intro y hy
    apply HasDerivAt.deriv
    apply (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hy] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  have hcl := closure_minimal hz (isClosed_eq continuous_deriv_smoothTransition continuous_const)
  rw [closure_Iio] at hcl
  exact hcl hx

private theorem deriv_smoothTransition_eq_zero_right {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  have hz : Ioi (1 : ℝ) ⊆ {y | deriv Real.smoothTransition y = 0} := by
    intro y hy
    apply HasDerivAt.deriv
    apply (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  have hcl := closure_minimal hz (isClosed_eq continuous_deriv_smoothTransition continuous_const)
  rw [closure_Ioi] at hcl
  exact hcl hx

theorem deriv_periodicElectricVerticalCutoff (R x : ℝ) :
    deriv (periodicElectricVerticalCutoff R) x =
      - deriv Real.smoothTransition (x-R) + deriv Real.smoothTransition (-x-R) := by
  have h1 := (smoothTransition_hasDerivAt (x-R)).comp x ((hasDerivAt_id x).sub_const R)
  have h2 := (smoothTransition_hasDerivAt (-x-R)).comp x ((hasDerivAt_id x).neg.sub_const R)
  have h := (((hasDerivAt_const x (1 : ℝ)).sub h1).sub h2).deriv
  change deriv (periodicElectricVerticalCutoff R) x = _ at h
  simpa only [mul_one, mul_neg, zero_sub, sub_neg_eq_add] using h

theorem deriv_periodicElectricVerticalCutoff_eq_zero_inner {R x : ℝ} (hx : |x| ≤ R) :
    deriv (periodicElectricVerticalCutoff R) x = 0 := by
  have ha := abs_le.mp hx
  rw [deriv_periodicElectricVerticalCutoff,
    deriv_smoothTransition_eq_zero_left (by linarith [ha.2]),
    deriv_smoothTransition_eq_zero_left (by linarith [ha.1]), neg_zero, zero_add]

theorem deriv_periodicElectricVerticalCutoff_eq_zero_outer {R x : ℝ} (hR : 0 ≤ R) (hx : R+1 ≤ |x|) :
    deriv (periodicElectricVerticalCutoff R) x = 0 := by
  rw [deriv_periodicElectricVerticalCutoff]
  by_cases hx' : 0 ≤ x
  · rw [abs_of_nonneg hx'] at hx
    rw [deriv_smoothTransition_eq_zero_right (by linarith : 1 ≤ x-R),
      deriv_smoothTransition_eq_zero_left (by linarith : -x-R ≤ 0), neg_zero, zero_add]
  · rw [abs_of_neg (lt_of_not_ge hx')] at hx
    rw [deriv_smoothTransition_eq_zero_left (by linarith : x-R ≤ 0),
      deriv_smoothTransition_eq_zero_right (by linarith : 1 ≤ -x-R), neg_zero, zero_add]

theorem exists_periodicElectricVerticalCutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R x : ℝ, |deriv (periodicElectricVerticalCutoff R) x| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hb (x : ℝ) : |deriv Real.smoothTransition x| ≤ M := by
    by_cases hx : x ∈ Icc 0 1
    · exact hM x hx
    by_cases hz : x ≤ 0
    · rw [deriv_smoothTransition_eq_zero_left hz, abs_zero]
      exact hMp
    · have ho : 1 ≤ x := le_of_not_ge (fun h => hx ⟨le_of_not_ge hz, h⟩)
      rw [deriv_smoothTransition_eq_zero_right ho, abs_zero]
      exact hMp
  refine ⟨M+M, add_nonneg hMp hMp, fun R x => ?_⟩
  rw [deriv_periodicElectricVerticalCutoff]
  exact (abs_add_le ..).trans (add_le_add (by simpa only [abs_neg] using hb (x-R)) (hb (-x-R)))

private theorem vertical_tendsto_energy {μ : Measure Plane} {F : Plane → Plane} (r : ℝ) (hr : 0 ≤ r)
    (hF : AEStronglyMeasurable F μ) (hInt : Integrable (fun X => ‖F X‖^2) μ) :
    Tendsto (fun n : ℕ => ∫ X, periodicElectricVerticalCutoff (r+n) (X 1) * ‖F X‖^2 ∂μ) atTop
      (𝓝 (∫ X, ‖F X‖^2 ∂μ)) := by
  have hR (n : ℕ) : 0 ≤ r + (n:ℝ) := by positivity
  apply tendsto_integral_of_dominated_convergence (fun X => ‖F X‖^2)
  · intro n
    exact (((contDiff_periodicElectricVerticalCutoff _).continuous.comp
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
      (hF.norm.pow 2))
  · exact hInt
  · intro n
    exact ae_of_all _ fun X => by
      have hc := periodicElectricVerticalCutoff_mem (x := X 1) (hR n)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc.1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hc.2 (sq_nonneg _)).trans_eq (one_mul _)
  · apply ae_of_all _
    intro X
    have hev : ∀ᶠ n : ℕ in atTop, |X 1| ≤ r + (n:ℝ) :=
      (tendsto_atTop_add_const_left atTop r (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [periodicElectricVerticalCutoff_eq_one hn, one_mul]

private theorem vertical_tendsto_error {μ : Measure Plane} {F : Plane → Plane} {H : Plane → ℝ}
    (r : ℝ) (hF : AEStronglyMeasurable F μ) (hH : AEStronglyMeasurable H μ)
    (hTail : IntegrableOn (fun X => |H X| * ‖F X‖) {X : Plane | r < |X 1|} μ) :
    Tendsto (fun n : ℕ => ∫ X, deriv (periodicElectricVerticalCutoff (r+n)) (X 1) * H X * F X 1 ∂μ)
      atTop (𝓝 0) := by
  let T : Set Plane := {X : Plane | r < |X 1|}
  have hm : MeasurableSet T := measurableSet_lt measurable_const (by
    have hm' : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
    simpa only [Real.norm_eq_abs] using hm'.norm)
  obtain ⟨C, hC, hb⟩ := exists_periodicElectricVerticalCutoff_deriv_bound
  have hdom := (integrable_indicator_iff hm).mpr (hTail.const_mul C)
  rw [← integral_zero (α := Plane) (μ := μ) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (T.indicator (fun X => C * (|H X| * ‖F X‖)))
  · intro n
    have hd := ((contDiff_periodicElectricVerticalCutoff (r+(n:ℝ))).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).continuous_deriv le_rfl
    exact ((hd.comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul hH).mul
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hF)
  · exact hdom
  · intro n
    apply ae_of_all _
    intro X
    by_cases hx : X ∈ T
    · rw [indicator_of_mem hx]
      simp only [Real.norm_eq_abs, abs_mul]
      have hcoord : |F X 1| ≤ ‖F X‖ := PiLp.norm_apply_le (F X) 1
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _))
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hcoord (mul_nonneg hC (abs_nonneg _)))).trans_eq
        (mul_assoc ..)
    · have hi : |X 1| ≤ r + (n:ℝ) := (le_of_not_gt hx).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      rw [indicator_of_notMem hx, deriv_periodicElectricVerticalCutoff_eq_zero_inner hi, zero_mul, zero_mul, norm_zero]
  · apply ae_of_all _
    intro X
    have hev : ∀ᶠ n : ℕ in atTop, |X 1| ≤ r + (n:ℝ) :=
      (tendsto_atTop_add_const_left atTop r (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [deriv_periodicElectricVerticalCutoff_eq_zero_inner hn, zero_mul, zero_mul]

/-- Remove the vertical cutoff from the cell weak pairings by dominated
convergence. Only the product with the field on the vertical tail is used. -/
theorem periodicElectricCell_pairing_of_verticalCutoffs {N : ℕ} {F : Plane → Plane} {H : Plane → ℝ}
    {r source : ℝ} (hr : 0 ≤ r)
    (hF : AEStronglyMeasurable F (volume.restrict (periodicElectricCell N)))
    (hH : AEStronglyMeasurable H (volume.restrict (periodicElectricCell N)))
    (hInt : IntegrableOn (fun X => ‖F X‖^2) (periodicElectricCell N))
    (hTail : IntegrableOn (fun X => |H X| * ‖F X‖) {X : Plane | r < |X 1|}
      (volume.restrict (periodicElectricCell N)))
    (hPair : ∀ n : ℕ, (∫ X in periodicElectricCell N,
      periodicElectricVerticalCutoff (r+n) (X 1) * ‖F X‖^2 +
        deriv (periodicElectricVerticalCutoff (r+n)) (X 1) * H X * F X 1) = source) :
    (∫ X in periodicElectricCell N, ‖F X‖^2) = source := by
  let μ : Measure Plane := volume.restrict (periodicElectricCell N)
  have hE := vertical_tendsto_energy r hr hF hInt
  have hR := vertical_tendsto_error r hF hH hTail
  have hi (n : ℕ) : Integrable (fun X =>
      periodicElectricVerticalCutoff (r+n) (X 1) * ‖F X‖^2) μ := by
    refine hInt.mono' ((((contDiff_periodicElectricVerticalCutoff _).continuous.comp
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous).aestronglyMeasurable).mul
      (hF.norm.pow 2)) (ae_of_all _ fun X => ?_)
    have hc := periodicElectricVerticalCutoff_mem (x := X 1) (show 0 ≤ r + (n:ℝ) by positivity)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc.1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hc.2 (sq_nonneg _)).trans_eq (one_mul _)
  obtain ⟨C, hC, hb⟩ := exists_periodicElectricVerticalCutoff_deriv_bound
  let T : Set Plane := {X : Plane | r < |X 1|}
  have hm : MeasurableSet T := measurableSet_lt measurable_const (by
    have hm' : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
    simpa only [Real.norm_eq_abs] using hm'.norm)
  have hdom := (integrable_indicator_iff hm).mpr (hTail.const_mul C)
  have hj (n : ℕ) : Integrable (fun X =>
      deriv (periodicElectricVerticalCutoff (r+n)) (X 1) * H X * F X 1) μ := by
    have hd := ((contDiff_periodicElectricVerticalCutoff (r+(n:ℝ))).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).continuous_deriv le_rfl
    refine hdom.mono' (((hd.comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul hH).mul
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hF)) (ae_of_all _ fun X => ?_)
    by_cases hx : X ∈ T
    · rw [indicator_of_mem hx]
      simp only [Real.norm_eq_abs, abs_mul]
      have hcoord : |F X 1| ≤ ‖F X‖ := PiLp.norm_apply_le (F X) 1
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _))
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hcoord (mul_nonneg hC (abs_nonneg _)))).trans_eq
        (mul_assoc ..)
    · have hit : |X 1| ≤ r + (n:ℝ) := (le_of_not_gt hx).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      rw [indicator_of_notMem hx, deriv_periodicElectricVerticalCutoff_eq_zero_inner hit, zero_mul, zero_mul, norm_zero]
  have hval := hE.add hR
  rw [add_zero] at hval
  have hEq : (fun n : ℕ => (∫ X in periodicElectricCell N,
      periodicElectricVerticalCutoff (r+n) (X 1) * ‖F X‖^2) + ∫ X in periodicElectricCell N,
        deriv (periodicElectricVerticalCutoff (r+n)) (X 1) * H X * F X 1) = fun _ => source := by
    funext n
    rw [← integral_add (hi n) (hj n), hPair n]
  rw [hEq] at hval
  exact (tendsto_nhds_unique tendsto_const_nhds hval).symm

end
end SineBetaDLR
end
