module

public import SineBetaMom.BrownianAdaptedIntegralValue
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedPartitionSum (P : PhaseModel) (F : ℝ → P.Sample → ℝ × ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range n, ((F (τ i) ω).1 * (noiseIncrement P (τ i) (τ (i+1)) ω).1 +
    (F (τ i) ω).2 * (noiseIncrement P (τ i) (τ (i+1)) ω).2)

def brownianAdaptedRefinementIndex (r : ℕ → ℕ) (n j : ℕ) : ℕ :=
  Nat.findGreatest (fun i ↦ r i ≤ j) n

theorem brownianAdaptedRefinementIndex_left {r : ℕ → ℕ} (hr0 : r 0 = 0) (n j : ℕ) :
    r (brownianAdaptedRefinementIndex r n j) ≤ j :=
  Nat.findGreatest_spec (P := fun i ↦ r i ≤ j) (Nat.zero_le n) (by simpa [hr0])

theorem brownianAdaptedRefinementIndex_lt {r : ℕ → ℕ} (hr0 : r 0 = 0)
    {n j : ℕ} (hj : j < r n) : brownianAdaptedRefinementIndex r n j < n := by
  have hle := Nat.findGreatest_le (P := fun i ↦ r i ≤ j) n
  have hleft := brownianAdaptedRefinementIndex_left hr0 n j
  change Nat.findGreatest (fun i ↦ r i ≤ j) n < n
  apply lt_of_le_of_ne hle
  intro he
  change r (Nat.findGreatest (fun i ↦ r i ≤ j) n) ≤ j at hleft
  rw [he] at hleft
  omega

theorem brownianAdaptedRefinementIndex_right {r : ℕ → ℕ} (hr0 : r 0 = 0)
    {n j : ℕ} (hj : j < r n) : j < r (brownianAdaptedRefinementIndex r n j + 1) := by
  have hi := brownianAdaptedRefinementIndex_lt hr0 hj
  exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun i ↦ r i ≤ j)
    (Nat.lt_succ_self _) (Nat.succ_le_of_lt hi))

theorem brownianAdaptedRefinementIndex_eq {r : ℕ → ℕ} (hr : Monotone r)
    {n i j : ℕ} (hi : i < n) (hL : r i ≤ j) (hR : j < r (i+1)) :
    brownianAdaptedRefinementIndex r n j = i := by
  have hlow := Nat.le_findGreatest (P := fun k ↦ r k ≤ j) (Nat.le_of_lt hi) hL
  change i ≤ brownianAdaptedRefinementIndex r n j at hlow
  apply le_antisymm ?_ hlow
  by_contra hn
  have hlt : i < brownianAdaptedRefinementIndex r n j := Nat.lt_of_not_ge hn
  have hleft : r (brownianAdaptedRefinementIndex r n j) ≤ j :=
    Nat.findGreatest_spec (P := fun k ↦ r k ≤ j) (Nat.le_of_lt hi) hL
  have hmono : r (i+1) ≤ r (brownianAdaptedRefinementIndex r n j) :=
    hr (Nat.succ_le_of_lt hlt)
  omega

private theorem adapted_sum_variable_blocks {r : ℕ → ℕ} (hr : Monotone r)
    (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (r i) (r (i+1)), f j) =
      ∑ j ∈ Finset.Ico (r 0) (r n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_Ico_consecutive f (hr (Nat.zero_le n)) (hr (Nat.le_succ n))]

private theorem adapted_real_partition_refinement (B g : ℝ → ℝ) (τ : ℕ → ℝ)
    {r : ℕ → ℕ} (hr : Monotone r) (hr0 : r 0 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, g (τ (r i)) * (B (τ (r (i+1)))-B (τ (r i)))) =
      ∑ j ∈ Finset.range (r n), g (τ (r (brownianAdaptedRefinementIndex r n j))) *
        (B (τ (j+1))-B (τ j)) := by
  let f (j : ℕ) := g (τ (r (brownianAdaptedRefinementIndex r n j))) *
    (B (τ (j+1))-B (τ j))
  have h := adapted_sum_variable_blocks hr f n
  rw [hr0, Nat.Ico_zero_eq_range] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (∑ j ∈ Finset.Ico (r i) (r (i+1)), f j) =
      ∑ j ∈ Finset.Ico (r i) (r (i+1)), g (τ (r i)) * (B (τ (j+1))-B (τ j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hL,hR⟩
    dsimp [f]
    rw [brownianAdaptedRefinementIndex_eq hr (Finset.mem_range.mp hi) hL hR]
  rw [heq, ← Finset.mul_sum, Finset.sum_Ico_sub (fun j ↦ B (τ j)) (hr (Nat.le_succ i))]

theorem brownianAdaptedPartitionSum_refinement (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) (τ : ℕ → ℝ) {r : ℕ → ℕ}
    (hr : Monotone r) (hr0 : r 0 = 0) (n : ℕ) (ω : P.Sample) :
    brownianAdaptedPartitionSum P F (τ ∘ r) n ω =
      ∑ j ∈ Finset.range (r n),
        ((F (τ (r (brownianAdaptedRefinementIndex r n j))) ω).1 *
          (noiseIncrement P (τ j) (τ (j+1)) ω).1 +
        (F (τ (r (brownianAdaptedRefinementIndex r n j))) ω).2 *
          (noiseIncrement P (τ j) (τ (j+1)) ω).2) := by
  simp only [brownianAdaptedPartitionSum, noiseIncrement, Prod.fst_sub, Prod.snd_sub,
    Finset.sum_add_distrib, Function.comp_apply]
  rw [adapted_real_partition_refinement (fun t ↦ (P.noise t ω).1) (fun t ↦ (F t ω).1) τ hr hr0 n,
    adapted_real_partition_refinement (fun t ↦ (P.noise t ω).2) (fun t ↦ (F t ω).2) τ hr hr0 n]

end SineBetaMom

end
