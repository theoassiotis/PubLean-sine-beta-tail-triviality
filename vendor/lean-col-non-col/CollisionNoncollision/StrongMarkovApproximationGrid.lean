module

public import CollisionNoncollision.StrongMarkovApproximationIntegral

/-! Countable grid-level passage from deterministic past identities to stopped identities. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology
noncomputable section

theorem dyadicGridNNReal_le_iff (n j k : ℕ) :
    dyadicGridNNReal n j ≤ dyadicGridNNReal n k ↔ j ≤ k := by
  rw [← NNReal.coe_le_coe, dyadicGridNNReal_coe, dyadicGridNNReal_coe,
    div_le_div_iff_of_pos_right (by positivity : 0 < (2 : ℝ) ^ n), Nat.cast_le]

theorem dyadicGridNNReal_injective (n : ℕ) : Injective (dyadicGridNNReal n) := by
  intro j k hjk
  exact le_antisymm ((dyadicGridNNReal_le_iff n j k).mp hjk.le)
    ((dyadicGridNNReal_le_iff n k j).mp hjk.ge)

theorem dyadicStopApprox_le_grid_iff (n k : ℕ) (τ : Path → WithTop Time) (ω : Path) :
    dyadicStopApprox n τ ω ≤ (dyadicGridNNReal n k : WithTop Time) ↔
      τ ω ≤ (dyadicGridNNReal n k : WithTop Time) := by
  by_cases ht : τ ω = ⊤
  · simp only [dyadicStopApprox, ht, WithTop.map_top]
  · obtain ⟨t, hτ⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [dyadicStopApprox, ← hτ, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact dyadicCeilTime_le_grid_iff n k t

def dyadicStopCell (n : ℕ) (τ : Path → WithTop Time) (k : ℕ) : Set Path :=
  {ω | τ ω ≤ (dyadicGridNNReal n k : WithTop Time) ∧
    ∀ j : ℕ, j < k → ¬τ ω ≤ (dyadicGridNNReal n j : WithTop Time)}

theorem mem_dyadicStopCell_iff (n k : ℕ) (τ : Path → WithTop Time) (ω : Path) :
    ω ∈ dyadicStopCell n τ k ↔ dyadicStopApprox n τ ω = (dyadicGridNNReal n k : WithTop Time) := by
  constructor
  · intro h
    change τ ω ≤ _ ∧ _ at h
    have ht : τ ω < ⊤ := h.1.trans_lt (WithTop.coe_lt_top _)
    obtain ⟨t, hτ⟩ := WithTop.ne_top_iff_exists.mp ht.ne
    let l := dyadicCeilIndex n t
    have hσ : dyadicStopApprox n τ ω = (dyadicGridNNReal n l : WithTop Time) := by
      rw [dyadicStopApprox, ← hτ, WithTop.map_coe]
      rfl
    have hlk : l ≤ k := (dyadicGridNNReal_le_iff n l k).mp (WithTop.coe_le_coe.mp
      (hσ ▸ (dyadicStopApprox_le_grid_iff n k τ ω).mpr h.1))
    have hkl : k ≤ l := Nat.le_of_not_gt fun hl => h.2 l hl ((le_dyadicStopApprox n τ ω).trans_eq hσ)
    rw [hσ, le_antisymm hlk hkl]
  · intro hσ
    refine ⟨(le_dyadicStopApprox n τ ω).trans_eq hσ, fun j hj hτj => ?_⟩
    have hh := (dyadicStopApprox_le_grid_iff n j τ ω).mpr hτj
    rw [hσ, WithTop.coe_le_coe] at hh
    exact Nat.not_le_of_lt hj ((dyadicGridNNReal_le_iff n k j).mp hh)

theorem dyadicStopCell_eq (n k : ℕ) (τ : Path → WithTop Time) :
    dyadicStopCell n τ k = {ω | τ ω ≤ (dyadicGridNNReal n k : WithTop Time)} ∩
      ⋂ j : Fin k, {ω | τ ω ≤ (dyadicGridNNReal n j.val : WithTop Time)}ᶜ := by
  ext ω
  constructor
  · rintro ⟨ht, hj⟩
    exact ⟨ht, mem_iInter.mpr fun j => hj j.val j.isLt⟩
  · rintro ⟨ht, hj⟩
    exact ⟨ht, fun j hjk => mem_iInter.mp hj ⟨j, hjk⟩⟩

theorem IsBeforeStoppingTime.measurableSet_inter_dyadicStopCell
    {τ : Path → WithTop Time} {A : Set Path} (hA : IsBeforeStoppingTime τ A)
    (hτ : IsPathStoppingTime τ) (n k : ℕ) :
    MeasurableSet[pathFiltration (dyadicGridNNReal n k)] (A ∩ dyadicStopCell n τ k) := by
  rw [dyadicStopCell_eq, ← inter_assoc]
  apply (hA _).inter
  apply MeasurableSet.iInter
  intro j
  exact (pathFiltration_mono ((dyadicGridNNReal_le_iff n j.val k).mpr j.isLt.le) _ (hτ _)).compl

theorem pathFinitePast_eq_iUnion_dyadicStopCell (n : ℕ) (τ : Path → WithTop Time) (A : Set Path) :
    pathFinitePast τ A = ⋃ k : ℕ, A ∩ dyadicStopCell n τ k := by
  ext ω
  constructor
  · rintro ⟨hA, ht⟩
    change τ ω < ⊤ at ht
    obtain ⟨t, hτ⟩ := WithTop.ne_top_iff_exists.mp ht.ne
    refine mem_iUnion.mpr ⟨dyadicCeilIndex n t, hA, ?_⟩
    rw [mem_dyadicStopCell_iff, dyadicStopApprox, ← hτ, WithTop.map_coe]
    rfl
  · intro h
    obtain ⟨k, hA, hcell⟩ := mem_iUnion.mp h
    refine ⟨hA, ?_⟩
    change τ ω < ⊤
    exact hcell.1.trans_lt (WithTop.coe_lt_top _)

theorem pairwiseDisjoint_inter_dyadicStopCell (n : ℕ) (τ : Path → WithTop Time) (A : Set Path) :
    Pairwise (Disjoint on fun k => A ∩ dyadicStopCell n τ k) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  have hEq := ((mem_dyadicStopCell_iff n i τ ω).mp hi.2).symm.trans
    ((mem_dyadicStopCell_iff n j τ ω).mp hj.2)
  exact hij (dyadicGridNNReal_injective n (WithTop.coe_injective hEq))

/-- Exact grid-level Markov identities assemble into the identity at each
rounded-up stopping time, on the original finite-past event. -/
theorem integral_dyadicStopApprox_of_grid_identities {ν : Measure Path} [IsFiniteMeasure ν]
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) {f g : Configuration → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ θ, ‖f θ‖ ≤ C) (hgC : ∀ θ, ‖g θ‖ ≤ C)
    (s : Time) (n : ℕ)
    (hGrid : ∀ k : ℕ, ∀ B : Set Path, MeasurableSet[pathFiltration (dyadicGridNNReal n k)] B →
      (∫ ω in B, onState f (ω.val (dyadicGridNNReal n k + s)) ∂ν) =
        ∫ ω in B, onState g (ω.val (dyadicGridNNReal n k)) ∂ν) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s)) ∂ν) =
      ∫ ω in pathFinitePast τ A, onState g (ω.val ((dyadicStopApprox n τ ω).untopD 0)) ∂ν := by
  let B (k : ℕ) := A ∩ dyadicStopCell n τ k
  have hBm (k : ℕ) : MeasurableSet (B k) := pathFiltration_le _ _
    (hA.measurableSet_inter_dyadicStopCell hτ n k)
  have hBdis := pairwiseDisjoint_inter_dyadicStopCell n τ A
  have hFmeas : Measurable (fun ω : Path => onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s))) :=
    (hf.sumElim measurable_const).comp (measurable_stopped_pathEval (hτ.dyadicApprox n) s)
  have hGmeas := measurable_stopped_pathEval (hτ.dyadicApprox n) 0
  simp only [add_zero] at hGmeas
  have hFI : Integrable (fun ω => onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s))) ν :=
    Integrable.of_bound hFmeas.aestronglyMeasurable C
      (Eventually.of_forall fun ω => norm_onState_le_of_bound hC hfC _)
  have hGI : Integrable (fun ω => onState g (ω.val ((dyadicStopApprox n τ ω).untopD 0))) ν :=
    Integrable.of_bound ((hg.sumElim measurable_const).comp hGmeas).aestronglyMeasurable C
      (Eventually.of_forall fun ω => norm_onState_le_of_bound hC hgC _)
  rw [pathFinitePast_eq_iUnion_dyadicStopCell n τ A,
    integral_iUnion hBm hBdis hFI.integrableOn, integral_iUnion hBm hBdis hGI.integrableOn]
  apply tsum_congr
  intro k
  have hL : (∫ ω in B k, onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s)) ∂ν) =
      ∫ ω in B k, onState f (ω.val (dyadicGridNNReal n k + s)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hBm k)] with ω hω
    rw [(mem_dyadicStopCell_iff n k τ ω).mp hω.2, WithTop.untopD_coe]
  have hR : (∫ ω in B k, onState g (ω.val ((dyadicStopApprox n τ ω).untopD 0)) ∂ν) =
      ∫ ω in B k, onState g (ω.val (dyadicGridNNReal n k)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hBm k)] with ω hω
    rw [(mem_dyadicStopCell_iff n k τ ω).mp hω.2, WithTop.untopD_coe]
  exact hL.trans ((hGrid k (B k) (hA.measurableSet_inter_dyadicStopCell hτ n k)).trans hR.symm)

/-- Deterministic dyadic past identities upgrade to the actual stopping-time
identity for a bounded continuous test and its trajectory-continuous response. -/
theorem integral_stopped_of_grid_identities {ν : Measure Path} [IsFiniteMeasure ν]
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) {f g : Configuration → ℝ} (hf : Continuous f) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ θ, ‖f θ‖ ≤ C) (hgC : ∀ θ, ‖g θ‖ ≤ C) (s : Time)
    (hpath : ∀ᵐ ω ∂ν.restrict (pathFinitePast τ A),
      ContinuousWithinAt (fun t : Time => onState g (ω.val t)) (Ici ((τ ω).untopD 0)) ((τ ω).untopD 0))
    (hGrid : ∀ n k : ℕ, ∀ B : Set Path, MeasurableSet[pathFiltration (dyadicGridNNReal n k)] B →
      (∫ ω in B, onState f (ω.val (dyadicGridNNReal n k + s)) ∂ν) =
        ∫ ω in B, onState g (ω.val (dyadicGridNNReal n k)) ∂ν) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂ν) =
      ∫ ω in pathFinitePast τ A, onState g (ω.val ((τ ω).untopD 0)) ∂ν :=
  integral_stopped_of_dyadic_identities hτ hA hf hg hC hfC hgC s hpath
    (fun n => integral_dyadicStopApprox_of_grid_identities hτ hA hf.measurable hg hC hfC hgC s n (hGrid n))

end
end CollisionNoncollision
