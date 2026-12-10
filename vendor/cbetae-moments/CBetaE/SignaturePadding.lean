/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackBranchingRecursion

/-! # Trailing-zero signatures and the unique zero-degree branching edge -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE
namespace Signature

/-- Append a genuine zero entry to a nonnegative signature. -/
def snocZero {n : ℕ} (mu : Signature n) : Signature (n + 1) :=
  ⟨Fin.snoc mu.val 0, by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rw [Fin.snoc_last]
      exact Nat.zero_le _
    · intro hij
      have hi : i.val < n := Nat.lt_of_le_of_lt hij j.isLt
      have he : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
      rw [he, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact mu.property hij⟩

@[simp] theorem snocZero_castSucc {n : ℕ} (mu : Signature n) (i : Fin n) :
    mu.snocZero.val i.castSucc = mu.val i := by
  change (Fin.snoc mu.val 0 : Fin (n + 1) → ℕ) i.castSucc = mu.val i
  exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => ℕ) 0 mu.val i

@[simp] theorem snocZero_last {n : ℕ} (mu : Signature n) :
    mu.snocZero.val (Fin.last n) = 0 := by
  change (Fin.snoc mu.val 0 : Fin (n + 1) → ℕ) (Fin.last n) = 0
  exact Fin.snoc_last (α := fun _ : Fin (n + 1) => ℕ) 0 mu.val

@[simp] theorem rowSum_snocZero {n : ℕ} (mu : Signature n) : rowSum mu.snocZero.val = rowSum mu.val := by
  unfold rowSum
  rw [Fin.sum_univ_castSucc]
  simp only [snocZero_castSucc, snocZero_last, add_zero]

/-- Dropping the last entry retains a signature. -/
def dropLast {n : ℕ} (top : Signature (n + 1)) : Signature n :=
  ⟨fun i => top.val i.castSucc, fun _ _ h => top.property h⟩

@[simp] theorem dropLast_snocZero {n : ℕ} (mu : Signature n) : mu.snocZero.dropLast = mu := by
  apply Subtype.ext
  funext i
  exact snocZero_castSucc mu i

/-- The old signature interlaces its trailing-zero extension. -/
theorem interlaces_snocZero {n : ℕ} (mu : Signature n) : Interlaces mu.val mu.snocZero.val := by
  intro i
  refine ⟨?_, (snocZero_castSucc mu i).ge⟩
  have h := mu.snocZero.property (Fin.castSucc_le_succ i)
  rwa [snocZero_castSucc] at h

end Signature

/-- The prefix edge always has unit source branching weight. -/
theorem branchingProduct_dropLast {n : ℕ} (top : Signature (n + 1)) {delta : ℝ} (hd : 0 < delta) :
    branchingProduct delta top.dropLast.val top.val = 1 := by
  unfold branchingProduct
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  split_ifs with hij
  · apply branchFactor_eq_one_of_top_eq hd
    exact top.property (show i.castSucc ≤ j.castSucc from hij)
  · rfl

/-- The surviving penultimate signature after setting the final variable to zero. -/
def zeroLowerSignature {n : ℕ} (mu : Signature n) : LowerSignature mu.snocZero :=
  ⟨mu, mu.interlaces_snocZero⟩

theorem rowSum_lower_le_snocZero {n : ℕ} {top : Signature n} (mu : LowerSignature top.snocZero) :
    rowSum mu.val.val ≤ rowSum top.val := by
  apply Finset.sum_le_sum
  intro i _
  simpa only [Signature.snocZero_castSucc] using (mu.property i).2

/-- A zero final increment forces the unique unchanged lower signature. -/
theorem lower_eq_of_zero_increment {n : ℕ} {top : Signature n} (mu : LowerSignature top.snocZero)
    (h : rowSum top.snocZero.val - rowSum mu.val.val = 0) : mu = zeroLowerSignature top := by
  have hs : rowSum mu.val.val = rowSum top.val := by
    rw [Signature.rowSum_snocZero] at h
    have hle := rowSum_lower_le_snocZero mu
    omega
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin n)), mu.val.val j ≤ top.val j := by
    intro j _
    simpa only [Signature.snocZero_castSucc] using (mu.property j).2
  exact (Finset.sum_eq_sum_iff_of_le hb).mp hs i (Finset.mem_univ i)

end CBetaE

end
