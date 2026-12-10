module

public import Mathlib.Data.NNRat.Encodable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-! Adjacent dyadic intervals approaching a positive real time from its two sides. -/

@[expose] public section
namespace CollisionNoncollision
open Filter Set
open scoped Topology NNRat
noncomputable section

/-- The dyadic point with natural index `k` and mesh `2⁻ⁿ`. -/
def dyadicGridTime (n k : ℕ) : ℚ≥0 := (k : ℚ≥0) / (2 : ℚ≥0) ^ n

@[simp] theorem dyadicGridTime_coe (n k : ℕ) :
    (dyadicGridTime n k : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by
  simp [dyadicGridTime]

/-- The left index is chosen strictly to the left even at dyadic times. -/
def dyadicJumpIndex (t : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ n * t⌉₊ - 1

def dyadicJumpLeft (t : ℝ) (n : ℕ) : ℚ≥0 := dyadicGridTime n (dyadicJumpIndex t n)

def dyadicJumpRight (t : ℝ) (n : ℕ) : ℚ≥0 := dyadicGridTime n (dyadicJumpIndex t n + 1)

theorem dyadicJumpIndex_add_one {t : ℝ} (ht : 0 < t) (n : ℕ) :
    dyadicJumpIndex t n + 1 = ⌈(2 : ℝ) ^ n * t⌉₊ := by
  have hpos : 0 < ⌈(2 : ℝ) ^ n * t⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact Nat.sub_add_cancel hpos

theorem dyadicJumpLeft_lt {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (dyadicJumpLeft t n : ℝ) < t := by
  rw [dyadicJumpLeft, dyadicGridTime_coe, div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)]
  have hi : dyadicJumpIndex t n < ⌈(2 : ℝ) ^ n * t⌉₊ := by
    rw [← dyadicJumpIndex_add_one ht n]
    exact Nat.lt_succ_self _
  simpa only [mul_comm] using Nat.lt_ceil.mp hi

theorem le_dyadicJumpRight {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ≤ (dyadicJumpRight t n : ℝ) := by
  rw [dyadicJumpRight, dyadicGridTime_coe, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n),
    dyadicJumpIndex_add_one ht n]
  simpa only [mul_comm] using Nat.le_ceil ((2 : ℝ) ^ n * t)

theorem dyadicJumpRight_le_add_mesh {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (dyadicJumpRight t n : ℝ) ≤ t + ((2 : ℝ) ^ n)⁻¹ := by
  rw [dyadicJumpRight, dyadicGridTime_coe, dyadicJumpIndex_add_one ht n]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
  have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ n * t)).le
  calc
    (⌈(2 : ℝ) ^ n * t⌉₊ : ℝ) ≤ (2 : ℝ) ^ n * t + 1 := hc
    _ = (t + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n := by
      field_simp

theorem dyadicJumpRight_sub_left (t : ℝ) (n : ℕ) :
    (dyadicJumpRight t n : ℝ) - (dyadicJumpLeft t n : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
  simp only [dyadicJumpRight, dyadicJumpLeft, dyadicGridTime_coe, Nat.cast_add, Nat.cast_one]
  ring

theorem sub_mesh_le_dyadicJumpLeft {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t - ((2 : ℝ) ^ n)⁻¹ ≤ (dyadicJumpLeft t n : ℝ) := by
  have hr := le_dyadicJumpRight ht n
  have he := dyadicJumpRight_sub_left t n
  linarith

theorem dyadicJumpIndex_lt_horizon {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : t < N) (n : ℕ) : dyadicJumpIndex t n < N * 2 ^ n := by
  have hc : ⌈(2 : ℝ) ^ n * t⌉₊ ≤ N * 2 ^ n := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hi : dyadicJumpIndex t n < ⌈(2 : ℝ) ^ n * t⌉₊ := by
    rw [← dyadicJumpIndex_add_one ht n]
    exact Nat.lt_succ_self _
  exact hi.trans_le hc

theorem tendsto_dyadicJumpLeft {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (dyadicJumpLeft t n : ℝ)) atTop (𝓝[<] t) := by
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (dyadicJumpLeft_lt ht)⟩
  have hlo := (tendsto_const_nhds (x := t)).sub hmesh
  simp only [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (sub_mesh_le_dyadicJumpLeft ht) (fun n => (dyadicJumpLeft_lt ht n).le)

theorem tendsto_dyadicJumpRight {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (dyadicJumpRight t n : ℝ)) atTop (𝓝[≥] t) := by
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (le_dyadicJumpRight ht)⟩
  have hhi := (tendsto_const_nhds (x := t)).add hmesh
  simp only [add_zero] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
    (le_dyadicJumpRight ht) (dyadicJumpRight_le_add_mesh ht)

/-- A rational trace with its right-limit value at the endpoint also converges
along the closed right filter. This handles dyadic times, where the right grid
sample can equal the endpoint at every sufficiently fine mesh. -/
theorem tendsto_rationalTrace_closedRight_of_right_limit
    {E : Type*} [TopologicalSpace E] {f : ℚ≥0 → E} {t : ℝ} {r : E}
    (hr : Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 r))
    (htrace : ∀ q : ℚ≥0, (q : ℝ) = t → f q = r) :
    Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[≥] t)) (𝓝 r) := by
  rw [← Ioi_union_left, nhdsWithin_union, comap_sup, nhdsWithin_singleton]
  refine hr.sup (tendsto_nhds_of_eventually_eq ?_)
  rw [eventually_comap]
  simpa only [Filter.eventually_pure] using htrace

/-- Any prescribed neighborhoods of the two one-sided trace limits contain
the corresponding adjacent grid samples at every sufficiently fine mesh. -/
theorem eventually_dyadic_adjacent_mem_of_oneSided_limits
    {E : Type*} [TopologicalSpace E] {f : ℚ≥0 → E} {t : ℝ} (ht : 0 < t)
    {l r : E}
    (hl : Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) (𝓝 l))
    (hr : Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 r))
    (htrace : ∀ q : ℚ≥0, (q : ℝ) = t → f q = r)
    {U V : Set E} (hU : U ∈ 𝓝 l) (hV : V ∈ 𝓝 r) :
    ∀ᶠ n : ℕ in atTop, f (dyadicJumpLeft t n) ∈ U ∧ f (dyadicJumpRight t n) ∈ V := by
  have hleft : Tendsto (dyadicJumpLeft t) atTop
      (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) :=
    tendsto_comap_iff.mpr (tendsto_dyadicJumpLeft ht)
  have hright : Tendsto (dyadicJumpRight t) atTop
      (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[≥] t)) :=
    tendsto_comap_iff.mpr (tendsto_dyadicJumpRight ht)
  exact ((hl.comp hleft).eventually hU).and
    (((tendsto_rationalTrace_closedRight_of_right_limit hr htrace).comp hright).eventually hV)

/-- The crossing occurs inside a prescribed finite grid horizon. -/
theorem eventually_exists_dyadic_adjacent_crossing
    {E : Type*} [TopologicalSpace E] {f : ℚ≥0 → E} {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : t < N) {l r : E}
    (hl : Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) (𝓝 l))
    (hr : Tendsto f (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 r))
    (htrace : ∀ q : ℚ≥0, (q : ℝ) = t → f q = r)
    {U V : Set E} (hU : IsOpen U) (hlU : l ∈ U) (hV : IsOpen V) (hrV : r ∈ V) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, k < N * 2 ^ n ∧
      f (dyadicGridTime n k) ∈ U ∧ f (dyadicGridTime n (k + 1)) ∈ V := by
  refine (eventually_dyadic_adjacent_mem_of_oneSided_limits ht hl hr htrace
    (hU.mem_nhds hlU) (hV.mem_nhds hrV)).mono ?_
  intro n hn
  exact ⟨dyadicJumpIndex t n, dyadicJumpIndex_lt_horizon ht hN n, hn⟩

end
end CollisionNoncollision
