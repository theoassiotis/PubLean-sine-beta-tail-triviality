/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CofinalBranchingLimits
public import CBetaE.BranchingDensityLimit

/-! # Edge-density limits along arbitrary cofinal denominators -/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

theorem tendsto_branchingProduct_interior_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : α → Fin n → ℕ) (lam : α → Fin (n + 1) → ℕ)
    (hmu : ∀ N, Antitone (mu N)) (hi : ∀ N, Interlaces (mu N) (lam N))
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (hy : StrictAnti y)
    (hz : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hym : ∀ i, Tendsto (fun N : α => (mu N i : ℝ) / den N) l (𝓝 (y i)))
    (hzm : ∀ i, Tendsto (fun N : α => (lam N i : ℝ) / den N) l (𝓝 (z i))) :
    Tendsto (fun N : α => branchingProduct delta (mu N) (lam N) /
      ((den N : ℝ) ^ (delta - 1)) ^ n) l (𝓝 (branchingLimitProduct delta y z)) := by
  have hp (i j : Fin n) : Tendsto (fun N : α =>
      (if i ≤ j then branchFactor delta (lam N i.castSucc) (mu N i) (mu N j) (lam N j.succ)
        (j.val - i.val) else 1) / (if i = j then (den N : ℝ) ^ (delta - 1) else 1))
      l (𝓝 (branchingLimitFactor delta y z i j)) := by
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        simp only [le_refl, ite_eq_left, Nat.sub_self, branchingLimitFactor]
        exact tendsto_branchFactor_diagonal_along den hD hd (fun N => lam N i.castSucc)
          (fun N => mu N i) (fun N => lam N i.succ)
          (fun N => ⟨(hi N i).1, (hi N i).2⟩) (hzm i.castSucc) (hym i) (hzm i.succ)
          (hz i).2 (hz i).1
      · have hij' : i < j := lt_of_le_of_ne hij he
        simp only [ite_eq_left hij, ite_eq_right he, div_one, branchingLimitFactor]
        exact tendsto_branchFactor_offDiagonal_along den hD hd (j.val - i.val)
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


theorem tendsto_branchingDensity_along {α : Type*} {l : Filter α}
    (den : α → ℕ) (hD : Tendsto den l atTop) {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : α → Fin n → ℕ) (lam : α → Fin (n + 1) → ℕ)
    (hmu : ∀ N, Antitone (mu N)) (hi : ∀ N, Interlaces (mu N) (lam N))
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) (hy : StrictAnti y)
    (hz : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hym : ∀ i, Tendsto (fun N : α => (mu N i : ℝ) / den N) l (𝓝 (y i)))
    (hzm : ∀ i, Tendsto (fun N : α => (lam N i : ℝ) / den N) l (𝓝 (z i))) :
    Tendsto (fun N : α => branchingProduct delta (mu N) (lam N) /
      (den N : ℝ) ^ ((n : ℝ) * (delta - 1))) l
      (𝓝 (Continuous.branchingDensity delta hd y z).toReal) := by
  rw [branchingDensity_toReal_eq_limit hd hy hz]
  simpa only [denominator_edge_degree] using
    tendsto_branchingProduct_interior_along den hD hd mu lam hmu hi y z hy hz hym hzm


end CBetaE

end
