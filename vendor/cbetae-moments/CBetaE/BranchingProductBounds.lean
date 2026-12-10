/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingPowerBounds

/-! # Bounds for a complete branching product, uniform in all array entries -/

@[expose] public section

namespace CBetaE

noncomputable def regularisedBranchingProduct {n : ℕ} (delta : ℝ)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i ≤ j then regularisedBranchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
    else 1

theorem regularisedBranchingProduct_pos {n : ℕ} (delta : ℝ)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) :
    0 < regularisedBranchingProduct delta mu lam := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs
  · exact regularisedBranchFactor_pos _ _ _ _ _
  · exact zero_lt_one

/-- The constants depend only on the parameter and row length, not on the entries
or the top-row bound. The estimate covers every collision pattern. -/
theorem branchingProduct_regularised_bounds {delta : ℝ} (hd : 0 < delta) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ),
        Antitone mu → Interlaces mu lam →
        L * regularisedBranchingProduct delta mu lam ≤ branchingProduct delta mu lam ∧
        branchingProduct delta mu lam ≤ U * regularisedBranchingProduct delta mu lam := by
  choose l hl u hu hbound using branchFactor_regularised_bounds hd
  let lo : Fin n → Fin n → ℝ := fun i j => if i ≤ j then l (j.val - i.val) else 1
  let up : Fin n → Fin n → ℝ := fun i j => if i ≤ j then u (j.val - i.val) else 1
  have hlo (i j : Fin n) : 0 < lo i j := by
    dsimp [lo]
    split_ifs
    · exact hl _
    · exact zero_lt_one
  have hup (i j : Fin n) : 0 < up i j := by
    dsimp [up]
    split_ifs
    · exact hu _
    · exact zero_lt_one
  refine ⟨∏ i, ∏ j, lo i j, Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => hlo i j)),
    ∏ i, ∏ j, up i j, Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => hup i j)), ?_⟩
  intro mu lam hmu hi
  let f : Fin n → Fin n → ℝ := fun i j =>
    if i ≤ j then regularisedBranchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
    else 1
  let g : Fin n → Fin n → ℝ := fun i j =>
    if i ≤ j then branchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
      (j.val - i.val) else 1
  have hf (i j : Fin n) : 0 < f i j := by
    dsimp [f]
    split_ifs
    · exact regularisedBranchFactor_pos _ _ _ _ _
    · exact zero_lt_one
  have hg (i j : Fin n) : 0 < g i j := by
    dsimp [g]
    split_ifs with hij
    · exact branchFactor_pos hd ((hmu hij).trans (hi i).2) (hmu hij)
    · exact zero_lt_one
  have hpoint (i j : Fin n) : lo i j * f i j ≤ g i j ∧ g i j ≤ up i j * f i j := by
    dsimp [lo, up, f, g]
    split_ifs with hij
    · exact hbound _ _ _ _ _ ((hmu hij).trans (hi i).2) (hmu hij) (hi j).1
    · simp
  change (∏ i, ∏ j, lo i j) * (∏ i, ∏ j, f i j) ≤ (∏ i, ∏ j, g i j) ∧
    (∏ i, ∏ j, g i j) ≤ (∏ i, ∏ j, up i j) * (∏ i, ∏ j, f i j)
  have hdist (w : Fin n → Fin n → ℝ) :
      (∏ i, ∏ j, w i j) * (∏ i, ∏ j, f i j) = ∏ i, ∏ j, w i j * f i j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.prod_mul_distrib).symm
  rw [hdist lo, hdist up]
  constructor
  · apply Finset.prod_le_prod₀
    · intro i _
      exact (Finset.prod_pos (fun j _ => mul_pos (hlo i j) (hf i j))).le
    · intro i _
      exact Finset.prod_le_prod₀ (fun j _ => (mul_pos (hlo i j) (hf i j)).le)
        (fun j _ => (hpoint i j).1)
  · apply Finset.prod_le_prod₀
    · intro i _
      exact (Finset.prod_pos (fun j _ => hg i j)).le
    · intro i _
      exact Finset.prod_le_prod₀ (fun j _ => (hg i j).le) (fun j _ => (hpoint i j).2)

end CBetaE

end
