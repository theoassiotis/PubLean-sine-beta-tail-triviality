/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingWeights

/-!
# Invariance of the branching product under fixed padding

These are algebraic helper lemmas. `RowPadding` records explicit entry
equalities and is discharged from actual pattern coordinates in Lemma 2.7.
-/

@[expose] public section

namespace CBetaE

/-- A row with `d` fixed copies of `N` before a smaller row and zeros after it. -/
def RowPadding {n t : ℕ} (N d : ℕ) (small : Fin t → ℕ) (large : Fin n → ℕ) : Prop :=
  (∀ i, i.val < d → large i = N) ∧
  (∀ i j, i.val = d + j.val → large i = small j) ∧
  (∀ i, d + t ≤ i.val → large i = 0)

namespace RowPadding

theorem middle {n t N d : ℕ} {small : Fin t → ℕ} {large : Fin (n + 2) → ℕ}
    (hp : RowPadding N (d + 1) small large) :
    RowPadding N d small (fun i : Fin n => large ⟨i.val + 1, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact hp.1 _ (by simp only; omega)
  · intro i j hij
    exact hp.2.1 _ j (by simp only; omega)
  · intro i hi
    exact hp.2.2 _ (by simp only; omega)

theorem decompose {n t N d : ℕ} (hn : n = t + 2 * d)
    {small : Fin t → ℕ} {large : Fin (n + 2) → ℕ}
    (hp : RowPadding N (d + 1) small large) :
    large = Fin.cons N (Fin.snoc (fun i : Fin n => large ⟨i.val + 1, by omega⟩) 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
    exact hp.1 0 (by simp only [Fin.val_zero]; omega)
  · rw [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      exact hp.2.2 _ (by simp only [Fin.val_succ, Fin.val_last]; omega)
    · rw [Fin.snoc_castSucc]
      rfl

end RowPadding

/-- Removing equally many fixed entries at both ends preserves the branching product. -/
theorem branchingProduct_padding {n t N d : ℕ} {delta : ℝ} (hd : 0 < delta)
    (hn : n = t + 2 * d) (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (mu₀ : Fin t → ℕ) (lam₀ : Fin (t + 1) → ℕ)
    (hmu : ∀ i, mu i ≤ N) (hpmu : RowPadding N d mu₀ mu)
    (hplam : RowPadding N d lam₀ lam) :
    branchingProduct delta mu lam = branchingProduct delta mu₀ lam₀ := by
  induction d generalizing n with
  | zero =>
    have he : n = t := by omega
    subst n
    have hm : mu = mu₀ := funext fun i => hpmu.2.1 i i (by omega)
    have hl : lam = lam₀ := funext fun i => hplam.2.1 i i (by omega)
    rw [hm, hl]
  | succ d ih =>
    have he : n = (t + 2 * d) + 2 := by omega
    subst n
    let mu' : Fin (t + 2 * d) → ℕ := fun i => mu ⟨i.val + 1, by omega⟩
    let lam' : Fin (t + 2 * d + 1) → ℕ := fun i => lam ⟨i.val + 1, by omega⟩
    have hmu' : ∀ i, mu' i ≤ N := fun i => hmu _
    have hm := hpmu.decompose rfl
    have hl := hplam.decompose (by omega : t + 2 * d + 1 = (t + 1) + 2 * d)
    change mu = Fin.cons N (Fin.snoc mu' 0) at hm
    change lam = Fin.cons N (Fin.snoc lam' 0) at hl
    have hbound : ∀ i, (Fin.snoc mu' 0 : Fin (t + 2 * d + 1) → ℕ) i ≤ N := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact Nat.zero_le N
      · rw [Fin.snoc_castSucc]
        exact hmu' j
    calc
      branchingProduct delta mu lam =
          branchingProduct delta (Fin.cons N (Fin.snoc mu' 0))
            (Fin.cons N (Fin.snoc lam' 0)) := by rw [← hm, ← hl]
      _ = branchingProduct delta (Fin.snoc mu' 0) (Fin.snoc lam' 0) :=
        branchingProduct_cons hd _ _ hbound
      _ = branchingProduct delta mu' lam' := branchingProduct_snoc _ _ _
      _ = branchingProduct delta mu₀ lam₀ :=
        ih rfl mu' lam' hmu' hpmu.middle hplam.middle

end CBetaE

end
