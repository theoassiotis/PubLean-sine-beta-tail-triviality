/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FinitePatterns

/-!
# Full pattern weights and their transport

The empty-row edge contributes one. Including it permits clean finite products
over row indices and does not change equations (13) or (14).
-/

@[expose] public section

namespace CBetaE

namespace GTPattern

/-- The branching weight of a single edge of a GT pattern. -/
noncomputable def edgeWeight {h : ℕ} (a : GTPattern h) (delta : ℝ)
    (r : ℕ) (hr : r < h) : ℝ :=
  branchingProduct delta (a.row r (by omega)) (a.row (r + 1) hr)

theorem edgeWeight_congr {h : ℕ} (a : GTPattern h) (delta : ℝ)
    {r s : ℕ} (hr : r < h) (hs : s < h) (he : r = s) :
    a.edgeWeight delta r hr = a.edgeWeight delta s hs := by subst s; rfl

/-- The product of all edge weights, including the unit empty-row edge. -/
noncomputable def weight {h : ℕ} (a : GTPattern h) (delta : ℝ) : ℝ :=
  ∏ r : Fin h, a.edgeWeight delta r.val r.isLt

theorem edgeWeight_pos {h : ℕ} (a : GTPattern h) {delta : ℝ} (hd : 0 < delta)
    (r : ℕ) (hr : r < h) : 0 < a.edgeWeight delta r hr :=
  branchingProduct_pos hd (a.antitone_row r (by omega)) (a.interlaces r hr)

theorem weight_pos {h : ℕ} (a : GTPattern h) {delta : ℝ} (hd : 0 < delta) :
    0 < a.weight delta :=
  Finset.prod_pos fun r _ => a.edgeWeight_pos hd r.val r.isLt

end GTPattern

namespace PairedPattern

/-- The increasing-side product times the endpoint-extended decreasing-side product. -/
noncomputable def weight {N m : ℕ} (a : PairedPattern N m) (delta : ℝ) : ℝ :=
  a.left.weight delta * ∏ r : Fin m,
    branchingProduct delta (a.right.row (r.val + 1) r.isLt)
      (edgeExtension N (a.right.row r.val (by omega)))

end PairedPattern

/-- Pointwise transport of the complete product, prior to summing over patterns. -/
theorem rectangular_weight_eq_paired {N m : ℕ} (a : RectangularPattern N m)
    {delta : ℝ} (hd : 0 < delta) : a.toGTPattern.weight delta = a.toPaired.weight delta := by
  unfold GTPattern.weight PairedPattern.weight
  have hdim : 2 * m = m + m := by omega
  have hreindex : (∏ r : Fin (2 * m), a.toGTPattern.edgeWeight delta r.val r.isLt) =
      ∏ r : Fin (m + m), a.toGTPattern.edgeWeight delta r.val (by omega) := by
    apply Fintype.prod_equiv (finCongr hdim)
    intro i
    rfl
  rw [hreindex, Fin.prod_univ_add]
  congr 1
  change (∏ r : Fin m, a.toGTPattern.edgeWeight delta (m + r.val) (by omega)) = _
  rw [← Equiv.prod_comp Fin.revPerm (fun r : Fin m =>
    a.toGTPattern.edgeWeight delta (m + r.val) (by omega))]
  apply Finset.prod_congr rfl
  intro r _
  have he : m + (Fin.revPerm r).val = 2 * m - r.val - 1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [a.toGTPattern.edgeWeight_congr delta _ _ he]
  exact a.upper_branching_product hd r.val r.isLt

/-- The full weighted-sum transport used after Proposition 2.4. -/
theorem constrained_weighted_sum_transport (N k q : ℕ) {delta : ℝ} (hd : 0 < delta) :
    (∑ a : JPattern N k q, a.val.toGTPattern.weight delta) =
      ∑ b : IPattern N k q, b.val.weight delta := by
  apply Fintype.sum_equiv (momentPatternEquiv N k q)
  intro a
  exact rectangular_weight_eq_paired a.val hd

end CBetaE

end
