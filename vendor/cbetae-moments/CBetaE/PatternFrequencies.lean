/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.JackEvaluation

/-!
# The angular frequencies and the moment constraints

A frequency is the difference of successive row-sum deviations at cuts `2*j*q`.
Vanishing of all frequencies is proved equivalent to membership in `J_N(k;q)`.
-/

@[expose] public section

namespace CBetaE.RectangularPattern

theorem rowSum_top {N m : ℕ} (a : RectangularPattern N m) :
    rowSum (a.row (2 * m) le_rfl) = N * m := by
  have he : rowSum (a.row (2 * m) le_rfl) =
      ∑ i : Fin (m + m), if i.val < m then N else 0 := by
    apply Fintype.sum_equiv (finCongr (by omega : 2 * m = m + m))
    intro i
    exact a.top i
  rw [he, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm m N]
  have hz : (∑ i : Fin m, if m + i.val < m then N else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (by omega)
  rw [hz, add_zero]

/-- Deviation of the row sum at the `j`-th cut from its moment constraint. -/
def cutDeviation {N k q : ℕ} (a : RectangularPattern N (k * q))
    (j : ℕ) (hj : j ≤ k) : ℤ :=
  (rowSum (a.row (2 * (j * q)) (by
    have := Nat.mul_le_mul_right q hj
    omega)) : ℤ) - (N * (j * q) : ℕ)

@[simp]
theorem cutDeviation_zero {N k q : ℕ} (a : RectangularPattern N (k * q)) :
    a.cutDeviation 0 (Nat.zero_le k) = 0 := by
  unfold cutDeviation
  have hz : rowSum (a.row (2 * (0 * q)) (by omega)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := i.isLt
    omega
  rw [hz]
  norm_num

@[simp]
theorem cutDeviation_last {N k q : ℕ} (a : RectangularPattern N (k * q)) :
    a.cutDeviation k le_rfl = 0 := by
  unfold cutDeviation
  rw [a.rowSum_top, sub_self]

/-- The integer frequency attached to the next block of repeated angular variables. -/
def blockFrequency {N k q : ℕ} (a : RectangularPattern N (k * q)) : Fin k → ℤ :=
  fun j => a.cutDeviation (j.val + 1) j.isLt - a.cutDeviation j.val (by omega)

/-- Angular Fourier projection picks out exactly the source constraints. -/
theorem blockFrequency_eq_zero_iff {N k q : ℕ} (a : RectangularPattern N (k * q)) :
    a.blockFrequency = 0 ↔ JConstraints a := by
  constructor
  · intro hf
    have hz : ∀ j (hj : j ≤ k), a.cutDeviation j hj = 0 := by
      intro j
      induction j with
      | zero => intro hj; exact a.cutDeviation_zero
      | succ j ih =>
        intro hj
        have he := congrFun hf ⟨j, by omega⟩
        change a.cutDeviation (j + 1) hj - a.cutDeviation j (by omega) = 0 at he
        rw [ih (by omega)] at he
        simpa only [sub_zero] using he
    intro j hj hjk
    have he := hz j (by omega)
    unfold cutDeviation at he
    have he' := sub_eq_zero.mp he
    exact_mod_cast he'
  · intro hJ
    have hz : ∀ j (hj : j ≤ k), a.cutDeviation j hj = 0 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j; exact a.cutDeviation_zero
      by_cases hjk : j = k
      · subst j; exact a.cutDeviation_last
      unfold cutDeviation
      rw [hJ j (by omega) (by omega)]
      exact sub_self _
    funext j
    change a.cutDeviation (j.val + 1) j.isLt - a.cutDeviation j.val (by omega) = 0
    rw [hz, hz, sub_self]

end CBetaE.RectangularPattern

end
