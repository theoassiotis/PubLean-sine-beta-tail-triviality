module

public import SineBetaDLR.PeriodicFieldCompactnessFiniteLaw
public import SineBetaDLR.PeriodicFieldCompactnessCharge
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

theorem periodicFieldCell_disjoint {j k : ℤ} (h : j ≠ k) :
    Disjoint (periodicFieldCell j) (periodicFieldCell k) := by
  apply disjoint_left.mpr
  intro X hj hk
  exact h ((mem_periodicFieldCell_iff.mp hj).symm.trans (mem_periodicFieldCell_iff.mp hk))

theorem iUnion_periodicFieldCell : (⋃ j, periodicFieldCell j) = univ := by
  apply eq_univ_of_forall
  intro X
  exact mem_iUnion.mpr ⟨⌊X 0⌋, mem_periodicFieldCell_iff.mpr rfl⟩

theorem exists_periodicFieldCell_finset_cover_closedBall (r : ℝ) :
    ∃ T : Finset ℤ, Metric.closedBall (0 : Plane) r ⊆ ⋃ j ∈ T, periodicFieldCell j := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun X hX => ?_⟩
  have hx : X 0 ∈ Icc (-r) r := closedBall_subset_strip le_rfl hX
  have hL : -(N : ℤ) ≤ ⌊X 0⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith [hx.1]
  have hU : ⌊X 0⌋ ≤ (N : ℤ) := by
    apply Int.floor_le_iff.mpr
    push_cast
    linarith [hx.2]
  exact mem_iUnion.mpr ⟨⌊X 0⌋, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hL,hU⟩,
    mem_periodicFieldCell_iff.mpr rfl⟩⟩

theorem add_onAxis_int_add (X : Plane) (j k : ℤ) :
    (X + onAxis (j : ℝ)) + onAxis (k : ℝ) = X + onAxis ((j + k : ℤ) : ℝ) := by
  ext i
  fin_cases i <;> simp [onAxis, Int.cast_add, add_assoc]

theorem add_onAxis_zero (X : Plane) : X + onAxis 0 = X := by
  ext i
  fin_cases i <;> simp [onAxis]

theorem ae_eq_of_ae_eq_recentered_cells {F G : Plane → Plane}
    (h : ∀ j : ℤ, (fun X => F (X + onAxis (j : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)]
      fun X => G (X + onAxis (j : ℝ))) : F =ᵐ[volume] G := by
  have hCell (j : ℤ) : F =ᵐ[volume.restrict (periodicFieldCell j)] G := by
    have hBack : MeasurePreserving (fun X : Plane => X + onAxis ((-j : ℤ) : ℝ))
        (volume.restrict (periodicFieldCell j)) (volume.restrict (periodicFieldCell 0)) := by
      simpa only [add_neg_cancel] using measurePreserving_periodicFieldCell_add_onAxis j (-j)
    simpa only [Function.comp_def, add_onAxis_int_add, neg_add_cancel, Int.cast_zero,
      add_onAxis_zero] using hBack.quasiMeasurePreserving.ae_eq_comp (h j)
  rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), ← iUnion_periodicFieldCell]
  exact (ae_eq_restrict_iUnion_iff _ _ _).mpr hCell

theorem periodicTruncatedFieldOfCode_sample_ae {Ω : Type*}
    (F : ℕ → Ω × Plane → Plane)
    (hL : ∀ k (j : ℤ) ω, MemLp (fun X => F k (ω, X + onAxis (j : ℝ)))
      2 (volume.restrict (periodicFieldCell 0))) (Γ : Ω → Configuration) (ω : Ω) (k : ℕ) :
    (fun X => periodicTruncatedFieldOfCode k (periodicFieldSampleCode F hL Γ ω, X)) =ᵐ[volume]
      (fun X => F k (ω,X)) := by
  apply ae_eq_of_ae_eq_recentered_cells
  intro j
  simp only [periodicTruncatedFieldOfCode, periodicFieldSampleCode, hilbertWeakCoordinateDecode_coordinates]
  exact (periodicFieldOfRows_shift _ j).trans (periodicFieldCellRow_ae F hL k j ω)

theorem memLp_periodicFieldCell_of_memLp_shift {F : Plane → Plane} (j : ℤ)
    (h : MemLp (fun X => F (X + onAxis (j : ℝ))) 2 (volume.restrict (periodicFieldCell 0))) :
    MemLp F 2 (volume.restrict (periodicFieldCell j)) := by
  have hBack : MeasurePreserving (fun X : Plane => X + onAxis ((-j : ℤ) : ℝ))
      (volume.restrict (periodicFieldCell j)) (volume.restrict (periodicFieldCell 0)) := by
    simpa only [add_neg_cancel] using measurePreserving_periodicFieldCell_add_onAxis j (-j)
  simpa only [Function.comp_def, add_onAxis_int_add, neg_add_cancel, Int.cast_zero,
    add_onAxis_zero] using h.comp_measurePreserving hBack

theorem memLp_periodicFieldOfRows (u : ℤ → PeriodicFieldCellL2) (j : ℤ) :
    MemLp (periodicFieldOfRows u) 2 (volume.restrict (periodicFieldCell j)) :=
  memLp_periodicFieldCell_of_memLp_shift j ((Lp.memLp (u j)).ae_eq
    (periodicFieldOfRows_shift u j).symm)

theorem locallyLq_two_of_cell_memLp {F : Plane → Plane} (hF : Measurable F)
    (hL : ∀ j, MemLp F 2 (volume.restrict (periodicFieldCell j))) :
    LocallyLq 2 F := by
  intro r _
  obtain ⟨T, hT⟩ := exists_periodicFieldCell_finset_cover_closedBall r
  have hSq : IntegrableOn (fun X => ‖F X‖ ^ 2) (⋃ j ∈ T, periodicFieldCell j) :=
    integrableOn_finset_iUnion.2 fun j _ =>
      (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp (hL j)
  simpa using (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr (hSq.mono_set hT)

theorem locallyLq_two_periodicTruncatedFieldOfCode (k : ℕ) (z : PeriodicFieldSample) :
    LocallyLq 2 (fun X => periodicTruncatedFieldOfCode k (z,X)) :=
  locallyLq_two_of_cell_memLp
    ((measurable_periodicTruncatedFieldOfCode k).comp (measurable_const.prodMk measurable_id))
    (memLp_periodicFieldOfRows (fun j => hilbertWeakCoordinateDecode (z.2 (k,j))))

theorem periodicDivergenceCellTest_memLp {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : ℤ) :
    MemLp (fun X => divergenceTestGradient φ (X + onAxis (j : ℝ))) 2
      (volume.restrict (periodicFieldCell 0)) := by
  have h := (continuous_divergenceTestGradient hφ).memLp_of_hasCompactSupport
    (μ := (volume : Measure Plane)) (p := 2) (hasCompactSupport_divergenceTestGradient hc)
  exact (h.comp_measurePreserving (measurePreserving_add_right volume _)).restrict _

/-- The gradient from a test of the exact distributional divergence, recentered in a cell. -/
def periodicDivergenceCellTest (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : ℤ) : PeriodicFieldCellL2 :=
  (periodicDivergenceCellTest_memLp hφ hc j).toLp
    (fun X => divergenceTestGradient φ (X + onAxis (j : ℝ)))

theorem hilbertWeakEmbedding_periodicDivergenceCellTest
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {F : Plane → Plane} (u : PeriodicFieldCellL2) (j : ℤ)
    (hF : (fun X => F (X + onAxis (j : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)] u) :
    hilbertWeakEmbedding u (periodicDivergenceCellTest φ hφ hc j) =
      ∫ X in periodicFieldCell j, fderiv ℝ φ X (F X) := by
  change ⟪u, periodicDivergenceCellTest φ hφ hc j⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def]
  have hMP := measurePreserving_periodicFieldCell_shift j
  rw [← hMP.integral_comp (Homeomorph.addRight (onAxis (j : ℝ))).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hF, (periodicDivergenceCellTest_memLp hφ hc j).coeFn_toLp] with X hX hTest
  change ⟪u X, ((periodicDivergenceCellTest_memLp hφ hc j).toLp _) X⟫_ℝ = _
  rw [hTest, ← hX, real_inner_comm, inner_divergenceTestGradient]

theorem exists_periodicDivergenceCellTest_finset {φ : Plane → ℝ} (hc : HasCompactSupport φ) :
    ∃ T : Finset ℤ, tsupport (divergenceTestGradient φ) ⊆ ⋃ j ∈ T, periodicFieldCell j := by
  obtain ⟨r, _, hr⟩ := (hasCompactSupport_divergenceTestGradient hc).isBounded.subset_closedBall_lt
    (0 : ℝ) (0 : Plane)
  obtain ⟨T, hT⟩ := exists_periodicFieldCell_finset_cover_closedBall r
  exact ⟨T, hr.trans hT⟩

theorem integral_fderiv_eq_sum_periodicDivergenceCellTest
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (T : Finset ℤ) (hT : tsupport (divergenceTestGradient φ) ⊆ ⋃ j ∈ T, periodicFieldCell j)
    {F : Plane → Plane} (hF : Measurable F) (u : ℤ → PeriodicFieldCellL2)
    (hU : ∀ j : ℤ, (fun X => F (X + onAxis (j : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)] u j) :
    (∫ X, fderiv ℝ φ X (F X)) =
      ∑ j ∈ T, hilbertWeakEmbedding (u j) (periodicDivergenceCellTest φ hφ hc j) := by
  have hLoc := locallyLq_two_of_cell_memLp hF fun j =>
    memLp_periodicFieldCell_of_memLp_shift j ((Lp.memLp (u j)).ae_eq (hU j).symm)
  have hInt := integrable_divergencePairing (q := 2) (by norm_num) hLoc hφ hc
  calc
    _ = ∫ X in ⋃ j ∈ T, periodicFieldCell j, fderiv ℝ φ X (F X) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro X hX
      rw [← inner_divergenceTestGradient, image_eq_zero_of_notMem_tsupport (fun h => hX (hT h)), inner_zero_left]
    _ = ∑ j ∈ T, ∫ X in periodicFieldCell j, fderiv ℝ φ X (F X) :=
      integral_biUnion_finset T (fun j _ => measurableSet_periodicFieldCell j)
        (fun _ _ _ _ hjk => periodicFieldCell_disjoint hjk) (fun _ _ => hInt.integrableOn)
    _ = _ := Finset.sum_congr rfl fun j _ =>
      (hilbertWeakEmbedding_periodicDivergenceCellTest hφ hc (u j) j (hU j)).symm

end

end SineBetaDLR

end
