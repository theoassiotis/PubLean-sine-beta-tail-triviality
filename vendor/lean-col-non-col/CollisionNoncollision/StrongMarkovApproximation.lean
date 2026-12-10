module

public import CollisionNoncollision.DeterministicMarkov
public import CollisionNoncollision.DyadicJumpDetection
public import CollisionNoncollision.RecurrentHitCoordinates
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

                                                                           
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section

def dyadicGridNNReal (n k : ℕ) : Time := (dyadicGridTime n k : ℝ).toNNReal

def dyadicCeilIndex (n : ℕ) (t : Time) : ℕ := ⌈(2 : ℝ) ^ n * (t : ℝ)⌉₊

def dyadicCeilTime (n : ℕ) (t : Time) : Time := dyadicGridNNReal n (dyadicCeilIndex n t)

def dyadicStopApprox (n : ℕ) (τ : Path → WithTop Time) (ω : Path) : WithTop Time :=
  (τ ω).map (dyadicCeilTime n)

@[simp] theorem dyadicGridNNReal_coe (n k : ℕ) :
    (dyadicGridNNReal n k : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by
  rw [dyadicGridNNReal, Real.coe_toNNReal _ (by positivity), dyadicGridTime_coe]

theorem le_dyadicCeilTime (n : ℕ) (t : Time) : t ≤ dyadicCeilTime n t := by
  rw [← NNReal.coe_le_coe, dyadicCeilTime, dyadicGridNNReal_coe,
    le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)]
  simpa only [mul_comm, dyadicCeilIndex] using Nat.le_ceil ((2 : ℝ) ^ n * (t : ℝ))

theorem dyadicCeilTime_le_add_mesh (n : ℕ) (t : Time) :
    (dyadicCeilTime n t : ℝ) ≤ (t : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
  rw [dyadicCeilTime, dyadicGridNNReal_coe]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ n * (t : ℝ))).le
  calc
    _ ≤ (2 : ℝ) ^ n * (t : ℝ) + 1 := hc
    _ = _ := by field_simp

theorem dyadicCeilTime_le_grid_iff (n k : ℕ) (t : Time) :
    dyadicCeilTime n t ≤ dyadicGridNNReal n k ↔ t ≤ dyadicGridNNReal n k := by
  rw [← NNReal.coe_le_coe, dyadicCeilTime, dyadicGridNNReal_coe, dyadicGridNNReal_coe,
    div_le_div_iff_of_pos_right (by positivity : 0 < (2 : ℝ) ^ n)]
  rw [Nat.cast_le, dyadicCeilIndex, Nat.ceil_le]
  rw [← NNReal.coe_le_coe, dyadicGridNNReal_coe,
    le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n), mul_comm]

theorem tendsto_dyadicCeilTime (t : Time) :
    Tendsto (fun n => dyadicCeilTime n t) atTop (𝓝[Ici t] t) := by
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hReal : Tendsto (fun n => (dyadicCeilTime n t : ℝ)) atTop (𝓝 (t : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (t : ℝ))).add hmesh)
      (fun n => le_dyadicCeilTime n t) (fun n => dyadicCeilTime_le_add_mesh n t)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => le_dyadicCeilTime n t⟩
  have hh := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hReal
  simpa only [Real.toNNReal_coe, Function.comp_def] using hh

theorem le_dyadicStopApprox (n : ℕ) (τ : Path → WithTop Time) (ω : Path) :
    τ ω ≤ dyadicStopApprox n τ ω := by
  by_cases hτ : τ ω = ⊤
  · simp [dyadicStopApprox, hτ]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ
    rw [dyadicStopApprox, ← ht, WithTop.map_coe, WithTop.coe_le_coe]
    exact le_dyadicCeilTime n t

theorem dyadicStopApprox_lt_top_iff (n : ℕ) (τ : Path → WithTop Time) (ω : Path) :
    dyadicStopApprox n τ ω < ⊤ ↔ τ ω < ⊤ := by
  by_cases hτ : τ ω = ⊤
  · simp [dyadicStopApprox, hτ]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ
    simp only [dyadicStopApprox, ← ht, WithTop.map_coe, WithTop.coe_lt_top]

theorem dyadicStopApprox_le_iff (n : ℕ) (τ : Path → WithTop Time) (ω : Path) (T : Time) :
    dyadicStopApprox n τ ω ≤ (T : WithTop Time) ↔
      ∃ k : ℕ, dyadicGridNNReal n k ≤ T ∧ τ ω ≤ (dyadicGridNNReal n k : WithTop Time) := by
  by_cases hτ : τ ω = ⊤
  · simp only [dyadicStopApprox, hτ, WithTop.map_top, WithTop.not_top_le_coe, and_false, exists_false]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ
    rw [dyadicStopApprox, ← ht, WithTop.map_coe, WithTop.coe_le_coe]
    constructor
    · intro hh
      exact ⟨dyadicCeilIndex n t, hh, WithTop.coe_le_coe.mpr (le_dyadicCeilTime n t)⟩
    · rintro ⟨k, hkT, htk⟩
      exact ((dyadicCeilTime_le_grid_iff n k t).mpr (WithTop.coe_le_coe.mp htk)).trans hkT

/-- Every rounded-up dyadic approximation is a stopping time for the exact
uncompleted coordinate filtration. -/
theorem IsPathStoppingTime.dyadicApprox {τ : Path → WithTop Time}
    (hτ : IsPathStoppingTime τ) (n : ℕ) : IsPathStoppingTime (dyadicStopApprox n τ) := by
  intro T
  have heq : {ω | dyadicStopApprox n τ ω ≤ (T : WithTop Time)} =
      ⋃ k : ℕ, if dyadicGridNNReal n k ≤ T then
        {ω | τ ω ≤ (dyadicGridNNReal n k : WithTop Time)} else ∅ := by
    ext ω
    simp only [dyadicStopApprox_le_iff, mem_iUnion]
    constructor
    · rintro ⟨k, hk, hτk⟩
      refine ⟨k, ?_⟩
      rw [ite_eq_left hk]
      change τ ω ≤ (dyadicGridNNReal n k : WithTop Time)
      exact hτk
    · rintro ⟨k, hk⟩
      split_ifs at hk with hkT
      · exact ⟨k, hkT, hk⟩
      · exact hk.elim
  rw [heq]
  apply MeasurableSet.iUnion
  intro k
  split_ifs with hk
  · exact pathFiltration_mono hk _ (hτ _)
  · exact (@MeasurableSet.empty Path (pathFiltration T))

/-- Events known before the original stopping time remain known before every
rounded-up approximation. -/
theorem IsBeforeStoppingTime.dyadicApprox {τ : Path → WithTop Time} {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) (hτ : IsPathStoppingTime τ) (n : ℕ) :
    IsBeforeStoppingTime (dyadicStopApprox n τ) A := by
  intro T
  have heq : A ∩ {ω | dyadicStopApprox n τ ω ≤ (T : WithTop Time)} =
      (A ∩ {ω | τ ω ≤ (T : WithTop Time)}) ∩ {ω | dyadicStopApprox n τ ω ≤ (T : WithTop Time)} := by
    ext ω
    constructor
    · intro h
      exact ⟨⟨h.1, (le_dyadicStopApprox n τ ω).trans h.2⟩, h.2⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [heq]
  exact (hA T).inter (hτ.dyadicApprox n T)

/-- Stopping times are measurable for the full canonical coordinate space. -/
theorem IsPathStoppingTime.measurable {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) :
    Measurable τ := by
  apply measurable_of_Iic
  intro T
  by_cases hT : T = ⊤
  · subst T; simp
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hT
    rw [← ht]
    exact pathFiltration_le t _ (hτ t)

theorem tendsto_dyadicStopApprox_untopD {τ : Path → WithTop Time} (ω : Path)
    (hτ : τ ω < ⊤) :
    Tendsto (fun n => (dyadicStopApprox n τ ω).untopD (0 : Time)) atTop
      (𝓝[Ici ((τ ω).untopD (0 : Time))] ((τ ω).untopD (0 : Time))) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
  simp only [dyadicStopApprox, ← ht, WithTop.map_coe, WithTop.untopD_coe]
  exact tendsto_dyadicCeilTime t

/-- Right continuity gives the exact stopped-coordinate convergence, including
stopping at zero and every finite duration. -/
theorem tendsto_pathEval_dyadicStopApprox {τ : Path → WithTop Time} (ω : Path)
    (hτ : τ ω < ⊤) (s : Time) :
    Tendsto (fun n => ω.val ((dyadicStopApprox n τ ω).untopD 0 + s)) atTop
      (𝓝 (ω.val ((τ ω).untopD 0 + s))) := by
  have h := tendsto_dyadicStopApprox_untopD ω hτ
  have hAdd : Tendsto (fun n => (dyadicStopApprox n τ ω).untopD 0 + s) atTop
      (𝓝[Ici ((τ ω).untopD 0 + s)] ((τ ω).untopD 0 + s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((tendsto_nhdsWithin_iff.mp h).1.add_const s), ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.mp h).2] with n hn
    exact add_le_add_left hn s
  exact Filter.Tendsto.comp (ω.property.1 _) hAdd

end
end CollisionNoncollision
