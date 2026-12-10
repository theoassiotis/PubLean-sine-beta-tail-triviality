/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousCoefficient

/-! # Measurability and boundary-independent integration for the coefficient -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem continuous_edgeExtension_entry {r : ℕ} (i : Fin (r + 2)) :
    Continuous (fun y : Fin r → ℝ => edgeExtension y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [edgeExtension, Fin.cons_zero]
    exact continuous_const
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [edgeExtension, Fin.cons_succ, Fin.snoc_last]
      exact continuous_const
    · simp only [edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]
      exact continuous_apply j

theorem continuous_leftRow {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) :
    Continuous (fun x : FreeIndex k q → ℝ => leftRow (restore x) r hr) :=
  continuous_pi fun i => continuous_leftRow_entry r hr i

theorem continuous_rightRow {k q : ℕ} (r : ℕ) (hr : r ≤ k * q) :
    Continuous (fun x : FreeIndex k q → ℝ => rightRow (restore x) r hr) :=
  continuous_pi fun i => continuous_rightRow_entry r hr i

theorem continuous_edgeExtension (r : ℕ) : Continuous (@edgeExtension r) :=
  continuous_pi fun i => continuous_edgeExtension_entry i

theorem measurable_arrayDensity (k q : ℕ) (delta : ℝ) (hd : 0 < delta) :
    Measurable (arrayDensity k q delta hd) := by
  have hl (r : Fin (k * q)) : Measurable (fun x : FreeIndex k q → ℝ =>
      branchingDensity delta hd (leftRow (restore x) r.val (by omega))
        (leftRow (restore x) (r.val + 1) r.isLt)) :=
    (measurable_branchingDensity (n := r.val) delta hd).comp
      (f := fun x : FreeIndex k q → ℝ => (leftRow (restore x) r.val (by omega),
        leftRow (restore x) (r.val + 1) r.isLt))
      (((continuous_leftRow (k := k) (q := q) r.val (by omega)).prodMk
        (continuous_leftRow (k := k) (q := q) (r.val + 1) r.isLt)).measurable)
  have hr (r : Fin (k * q)) : Measurable (fun x : FreeIndex k q → ℝ =>
      branchingDensity delta hd (rightRow (restore x) (r.val + 1) r.isLt)
        (edgeExtension (rightRow (restore x) r.val (by omega)))) :=
    (measurable_branchingDensity (n := r.val + 1) delta hd).comp
      (f := fun x : FreeIndex k q → ℝ => (rightRow (restore x) (r.val + 1) r.isLt,
        edgeExtension (rightRow (restore x) r.val (by omega))))
      (((continuous_rightRow (k := k) (q := q) (r.val + 1) r.isLt).prodMk
        ((continuous_edgeExtension r.val).comp (continuous_rightRow (k := k) (q := q) r.val (by omega)))).measurable)
  exact (Finset.measurable_fun_prod Finset.univ (fun r _ => hl r)).mul
    (Finset.measurable_fun_prod Finset.univ (fun r _ => hr r))

theorem leadingCoefficient_eq_strictRegion (k q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient k q beta hb =
      ∫⁻ x in strictRegion k q, arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x := by
  unfold leadingCoefficient
  rw [restrict_region_eq_restrict_strictRegion]

theorem two_mem_admissible (k q : ℕ) : (2 : ℝ) ∈ admissible k q :=
  ⟨by norm_num, leadingCoefficient_two_lt_top k q⟩

/-- The proved null collision boundary also contains the topological frontier. -/
theorem volume_frontier_region (k q : ℕ) : volume (frontier (region k q)) = 0 := by
  apply measure_mono_null (t := region k q \ strictRegion k q)
  · intro x hx
    have hx' : x ∈ region k q ∧ x ∉ interior (region k q) := by
      simpa only [frontier, (isClosed_region k q).closure_eq, Set.mem_sdiff] using hx
    refine ⟨hx'.1, fun hs => hx'.2 ?_⟩
    exact (isOpen_strictRegion k q).subset_interior_iff.mpr
      (strictRegion_subset_region k q) hs
  · exact volume_region_sdiff_strictRegion k q

end CBetaE.Continuous

end
