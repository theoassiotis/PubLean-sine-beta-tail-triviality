module

public import SineBetaMom.BrownianAdaptedIntegralPartition
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Two finite ordered time partitions with the same endpoints admit one
ordered refinement, including repeated times and zero-length intervals. -/
theorem exists_brownianAdaptedCommonRefinement (σ ρ : ℕ → ℝ)
    (hσ : Monotone σ) (hρ : Monotone ρ) (n m : ℕ)
    (hstart : σ 0 = ρ 0) (hend : σ n = ρ m) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (r s : ℕ → ℕ),
      Monotone τ ∧ Monotone r ∧ Monotone s ∧ r 0 = 0 ∧ s 0 = 0 ∧ r n = N ∧ s m = N ∧
      (∀ i ≤ n, τ (r i) = σ i) ∧ (∀ i ≤ m, τ (s i) = ρ i) := by
  classical
  let S := (Finset.range (n+1)).image σ ∪ (Finset.range (m+1)).image ρ
  have hσmem (i : ℕ) (hi : i ≤ n) : σ i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  have hρmem (i : ℕ) (hi : i ≤ m) : ρ i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨σ 0, hσmem 0 (Nat.zero_le _)⟩
  let N := S.card-1
  have hcard : S.card = N+1 := by dsimp [N]; omega
  let e : Fin (N+1) ≃o S := S.orderIsoOfFin hcard
  have hlow (x : S) : σ 0 ≤ (x:ℝ) := by
    rcases Finset.mem_union.mp x.2 with hx | hx
    · obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
      rw [← hix]
      exact hσ (Nat.zero_le i)
    · obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
      rw [← hix]
      rw [hstart]
      exact hρ (Nat.zero_le i)
  have hhigh (x : S) : (x:ℝ) ≤ σ n := by
    rcases Finset.mem_union.mp x.2 with hx | hx
    · obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
      rw [← hix]
      exact hσ (by have := Finset.mem_range.mp hi; omega)
    · obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
      rw [← hix]
      rw [hend]
      exact hρ (by have := Finset.mem_range.mp hi; omega)
  let τ (j : ℕ) : ℝ := (e ⟨min j N, by omega⟩ : ℝ)
  have hτ : Monotone τ := by
    intro i j hij
    exact e.monotone (show (⟨min i N, by omega⟩ : Fin (N+1)) ≤ ⟨min j N, by omega⟩ from
      min_le_min_right N hij)
  have hEval (x : S) : τ ((e.symm x : Fin (N+1)) : ℕ) = (x:ℝ) := by
    have hle : (e.symm x : Fin (N+1)).val ≤ N := Nat.le_of_lt_succ (e.symm x).isLt
    have heq : (⟨min (e.symm x).val N, by omega⟩ : Fin (N+1)) = e.symm x :=
      Fin.ext (Nat.min_eq_left hle)
    change (e (⟨min (e.symm x).val N, by omega⟩ : Fin (N+1)) : ℝ) = _
    rw [heq]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hLeft (x : S) (hx : (x:ℝ) = σ 0) : (e.symm x : Fin (N+1)).val = 0 := by
    have h : e.symm x ≤ (0 : Fin (N+1)) := by
      simpa only [e.symm_apply_apply] using e.symm.monotone (show x ≤ e 0 from by
        change (x:ℝ) ≤ (e 0 : ℝ)
        rw [hx]
        exact hlow (e 0))
    exact Nat.eq_zero_of_le_zero h
  have hRight (x : S) (hx : (x:ℝ) = σ n) : (e.symm x : Fin (N+1)).val = N := by
    have h : (Fin.last N) ≤ e.symm x := by
      simpa only [e.symm_apply_apply] using e.symm.monotone (show e (Fin.last N) ≤ x from by
        change (e (Fin.last N) : ℝ) ≤ (x:ℝ)
        rw [hx]
        exact hhigh (e (Fin.last N)))
    exact le_antisymm (Nat.le_of_lt_succ (e.symm x).isLt) h
  let r (i : ℕ) := (e.symm ⟨σ (min i n), hσmem _ (Nat.min_le_right _ _)⟩).val
  let s (i : ℕ) := (e.symm ⟨ρ (min i m), hρmem _ (Nat.min_le_right _ _)⟩).val
  have hr : Monotone r := by
    intro i j hij
    exact e.symm.monotone (hσ (min_le_min_right n hij))
  have hs : Monotone s := by
    intro i j hij
    exact e.symm.monotone (hρ (min_le_min_right m hij))
  refine ⟨N,τ,r,s,hτ,hr,hs,?_,?_,?_,?_,?_,?_⟩
  · exact hLeft _ (by simp)
  · exact hLeft _ (by simpa only [Nat.zero_min] using hstart.symm)
  · exact hRight _ (by simp)
  · exact hRight _ (by simpa only [Nat.min_self] using hend.symm)
  · intro i hi
    simpa only [r, Nat.min_eq_left hi] using hEval ⟨σ (min i n), hσmem _ (Nat.min_le_right _ _)⟩
  · intro i hi
    simpa only [s, Nat.min_eq_left hi] using hEval ⟨ρ (min i m), hρmem _ (Nat.min_le_right _ _)⟩

end SineBetaMom

end
