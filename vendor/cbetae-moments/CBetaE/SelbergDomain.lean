/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.InterlacingResidueSurjectivity
public import CBetaE.StrictRows
public import CBetaE.CoefficientMeasure
public import CBetaE.BranchingDensityBound

/-! # Ordered unit chambers and the two interlacing orders in Selberg's recursion -/

@[expose] public section

open Set

namespace CBetaE

/-- The strict ordered unit chamber; its boundary will be dealt with by null-set equality. -/
def orderedUnitRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictAnti x ∧ ∀ i, 0 < x i ∧ x i < 1}

theorem isOpen_orderedUnitRegion (n : ℕ) : IsOpen (orderedUnitRegion n) := by
  have he : orderedUnitRegion n =
      (⋂ i : Fin n, ⋂ j : Fin n, {x | i < j → x j < x i}) ∩
        (⋂ i : Fin n, {x | 0 < x i ∧ x i < 1}) := by
    ext x
    simp only [orderedUnitRegion, mem_ofPred_eq, mem_inter_iff, mem_iInter, StrictAnti]
  rw [he]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using isOpen_lt (continuous_apply j) (continuous_apply i)
    · have hz : {x : Fin n → ℝ | i < j → x j < x i} = Set.univ := by ext x; simp [hij]
      rw [hz]; exact isOpen_univ
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)

theorem interlacingBox_mem_orderedUnitRegion {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : y ∈ orderedUnitRegion (n + 1)) {z : Fin n → ℝ} (hz : z ∈ interlacingBox y) :
    z ∈ orderedUnitRegion n := by
  refine ⟨strictly_interlacing_lower_strictAnti hz, fun i => ?_⟩
  exact ⟨(hy.2 i.succ).1.trans (hz i).1, (hz i).2.trans (hy.2 i.castSucc).2⟩

/-- Endpoint interlacing is equivalent to reversing the two rows inside (0,1). -/
theorem interlacing_endpoint_iff {n : ℕ} (z : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    y ∈ interlacingBox (Continuous.edgeExtension z) ↔
      y ∈ orderedUnitRegion (n + 1) ∧ z ∈ interlacingBox y := by
  constructor
  · intro h
    have hy := strictly_interlacing_lower_strictAnti h
    have hy1 : y 0 < 1 := by
      simpa only [Continuous.edgeExtension, Fin.castSucc_zero, Fin.cons_zero] using (h 0).2
    have hy0 : 0 < y (Fin.last n) := by
      simpa only [Continuous.edgeExtension, Fin.cons_succ, Fin.snoc_last] using (h (Fin.last n)).1
    refine ⟨⟨hy, fun i => ⟨hy0.trans_le (hy.antitone (Fin.le_last i)),
      (hy.antitone (Fin.zero_le i)).trans_lt hy1⟩⟩, ?_⟩
    intro i
    constructor
    · simpa only [Continuous.edgeExtension, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc] using (h i.succ).2
    · simpa only [Continuous.edgeExtension, Fin.cons_succ, Fin.snoc_castSucc] using (h i.castSucc).1
  · rintro ⟨hy, hz⟩
    exact Continuous.strictly_interlaces_edgeExtension hz hy.2

/-- The domain is identical in the two Tonelli orders used in Anderson's proof. -/
theorem selberg_interlacing_domain_iff {n : ℕ} (z : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    (z ∈ orderedUnitRegion n ∧ y ∈ interlacingBox (Continuous.edgeExtension z)) ↔
      (y ∈ orderedUnitRegion (n + 1) ∧ z ∈ interlacingBox y) := by
  rw [interlacing_endpoint_iff]
  exact ⟨fun h => h.2, fun h => ⟨interlacingBox_mem_orderedUnitRegion h.1 h.2, h⟩⟩

theorem edgeExtension_strictAnti_of_orderedUnitRegion {n : ℕ} {z : Fin n → ℝ}
    (hz : z ∈ orderedUnitRegion n) : StrictAnti (Continuous.edgeExtension z) := by
  cases n with
  | zero =>
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    have he : i = 0 := Fin.eq_zero i
    subst i
    change (Fin.snoc z (0 : ℝ) : Fin 1 → ℝ) (Fin.last 0) < 1
    rw [Fin.snoc_last]
    norm_num
  | succ n =>
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (Fin.snoc z (0 : ℝ) : Fin (n + 2) → ℝ) (0 : Fin (n + 2)) < 1
      have he : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [he, Fin.snoc_castSucc]
      exact (hz.2 0).2
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Continuous.edgeExtension, Fin.cons_succ, Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [Fin.succ_last, Fin.snoc_last]
        exact (hz.2 (Fin.last n)).1
      · simp only [Continuous.edgeExtension, Fin.castSucc_succ, Fin.cons_succ]
        simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hz.1 (Fin.castSucc_lt_succ_iff.mpr (le_refl k))

end CBetaE

end
