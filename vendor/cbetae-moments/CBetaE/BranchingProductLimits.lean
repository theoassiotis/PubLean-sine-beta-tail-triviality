/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingFactorLimits

/-! # Interior limits of the complete triangular branching product -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

/-- The first product formula for the continuous branching density, retaining
one Gamma normaliser on every diagonal factor. -/
noncomputable def branchingLimitFactor {n : ℕ} (delta : ℝ)
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (i j : Fin n) : ℝ :=
  if i ≤ j then
    ((y i - z j.succ) ^ (delta - 1) /
      (if i = j then Real.Gamma delta else (y i - y j) ^ (delta - 1))) *
    ((z i.castSucc - y j) ^ (delta - 1) /
      (z i.castSucc - z j.succ) ^ (delta - 1))
  else 1

noncomputable def branchingLimitProduct {n : ℕ} (delta : ℝ)
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, ∏ j, branchingLimitFactor delta y z i j

theorem normalised_branchingProduct_eq {n : ℕ} (delta : ℝ) (N : ℕ)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) :
    (∏ i : Fin n, ∏ j : Fin n,
      (if i ≤ j then branchFactor delta (lam i.castSucc) (mu i) (mu j) (lam j.succ)
        (j.val - i.val) else 1) / (if i = j then (N : ℝ) ^ (delta - 1) else 1)) =
      branchingProduct delta mu lam / ((N : ℝ) ^ (delta - 1)) ^ n := by
  simp_rw [Finset.prod_div_distrib]
  congr 1
  simp [Finset.prod_ite_eq]

                                                                                     
                                                                           
                                                           
theorem tendsto_branchingProduct_interior {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : ℕ → Fin n → ℕ) (lam : ℕ → Fin (n + 1) → ℕ)
    (hmu : ∀ N, Antitone (mu N)) (hi : ∀ N, Interlaces (mu N) (lam N))
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (hy : StrictAnti y)
    (hz : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hym : ∀ i, Tendsto (fun N : ℕ => (mu N i : ℝ) / N) atTop (𝓝 (y i)))
    (hzm : ∀ i, Tendsto (fun N : ℕ => (lam N i : ℝ) / N) atTop (𝓝 (z i))) :
    Tendsto (fun N : ℕ => branchingProduct delta (mu N) (lam N) /
      ((N : ℝ) ^ (delta - 1)) ^ n) atTop (𝓝 (branchingLimitProduct delta y z)) := by
  have hp (i j : Fin n) : Tendsto (fun N : ℕ =>
      (if i ≤ j then branchFactor delta (lam N i.castSucc) (mu N i) (mu N j) (lam N j.succ)
        (j.val - i.val) else 1) / (if i = j then (N : ℝ) ^ (delta - 1) else 1))
      atTop (𝓝 (branchingLimitFactor delta y z i j)) := by
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        simp only [le_refl, ite_eq_left, Nat.sub_self, branchingLimitFactor]
        exact tendsto_branchFactor_diagonal hd (fun N => lam N i.castSucc)
          (fun N => mu N i) (fun N => lam N i.succ)
          (fun N => ⟨(hi N i).1, (hi N i).2⟩) (hzm i.castSucc) (hym i) (hzm i.succ)
          (hz i).2 (hz i).1
      · have hij' : i < j := lt_of_le_of_ne hij he
        simp only [ite_eq_left hij, ite_eq_right he, div_one, branchingLimitFactor]
        exact tendsto_branchFactor_offDiagonal hd (j.val - i.val)
          (fun N => lam N i.castSucc) (fun N => mu N i) (fun N => mu N j)
          (fun N => lam N j.succ)
          (fun N => ⟨(hmu N hij).trans (hi N i).2, hmu N hij, (hi N j).1⟩)
          (hzm i.castSucc) (hym i) (hym j) (hzm j.succ)
          ((hy hij').trans (hz i).2) (hy hij') (hz j).1
    · have he : i ≠ j := by intro h; exact hij (h.le)
      simp only [ite_eq_right hij, ite_eq_right he, div_one, branchingLimitFactor]
      exact tendsto_const_nhds
  have h := tendsto_finsetProd Finset.univ (fun i _ =>
    tendsto_finsetProd Finset.univ (fun j _ => hp i j))
  simpa only [normalised_branchingProduct_eq, branchingLimitProduct] using h

end CBetaE

end
