module

public import SineBetaMom.CJGaussianHorizontalConvergenceSqueeze
public import SineBetaMom.CJGaussianPathIdentities
public import SineBetaMom.CJGaussianPhysicalMesh

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem cjGaussianHorizontalConvergence_partial_succ {n k : ℕ} (hk : k < n)
    (f : Fin n → (ℝ × ℝ) → ℝ) (z : Fin n → ℝ × ℝ) :
    cjGaussianHorizontalPartial f (k + 1) z =
      cjGaussianHorizontalPartial f k z + f ⟨k,hk⟩ (z ⟨k,hk⟩) := by
  simpa only [cjGaussianHorizontalPartial, cjHorizontalPartial, one_mul] using
    cjHorizontalPartial_succ hk (fun _ => 1) (fun j => f j (z j))

theorem cjGaussianHorizontalConvergence_partial_trim {m n : ℕ} (hmn : m ≤ n)
    (f : Fin n → (ℝ × ℝ) → ℝ) (z : Fin n → ℝ × ℝ) :
    ∀ k ≤ m, cjGaussianHorizontalPartial (fun j => f (cjGaussianHorizontalPrefixEmbedding hmn j)) k
      (fun j => z (cjGaussianHorizontalPrefixEmbedding hmn j)) = cjGaussianHorizontalPartial f k z := by
  intro k
  induction k with
  | zero => intro _; simp [cjGaussianHorizontalPartial, cjVerticalPrefixIndices]
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    have hkn : k < n := by omega
    rw [cjGaussianHorizontalConvergence_partial_succ hkm,
      cjGaussianHorizontalConvergence_partial_succ hkn, ih (by omega)]
    rfl

/-- Restricting the observed prefix does not alter its original finite-rank
coefficients or horizontal path values. -/
theorem cjGaussianHorizontalConvergence_trim_eq_path_sub (β δ : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (v h : Fin n → ℝ × ℝ) {k : ℕ} (hk : k ≤ m) :
    cjGaussianHorizontalDifference
      (fun j => cjGaussianDiskClock β (cjGaussianHorizontalPrefixEmbedding hmn j))
      (fun j => cjGaussianTrueWeight β v (cjGaussianHorizontalPrefixEmbedding hmn j))
      (fun j => cjGaussianIdealHeight β δ v j.val) k
      (fun j => h (cjGaussianHorizontalPrefixEmbedding hmn j)) =
        cjGaussianTrueHorizontal β v h k - cjGaussianIdealHorizontal β δ v h k := by
  rw [← cjGaussianHorizontalDifference_eq_path_sub β δ v h k]
  exact cjGaussianHorizontalConvergence_partial_trim hmn
    (fun j a => Real.sqrt (cjGaussianDiskClock β j) *
      (cjGaussianTrueWeight β v j * a.1 - cjGaussianIdealHeight β δ v j.val * a.2)) h k hk

theorem measurable_cjGaussianHorizontalConvergence_trueHeight (β : ℝ) (n k : ℕ) :
    Measurable (fun v : Fin n → ℝ × ℝ => cjGaussianTrueHeight β v k) := by
  unfold cjGaussianTrueHeight cjGaussianPairedProduct
  apply Finset.measurable_prod
  intro j _
  unfold cjGaussianVerticalUnscale
  fun_prop

theorem measurable_cjGaussianHorizontalConvergence_idealHeight (β δ : ℝ) (n k : ℕ) :
    Measurable (fun v : Fin n → ℝ × ℝ => cjGaussianIdealHeight β δ v k) := by
  unfold cjGaussianIdealHeight cjGaussianPairedProduct
  apply Finset.measurable_prod
  intro j _
  fun_prop

/-- The trimmed clock sum is the exact existing physical-mesh clock. -/
theorem cjGaussianHorizontalConvergence_sum_clock (β : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j : Fin m, cjGaussianDiskClock β (cjGaussianHorizontalPrefixEmbedding hmn j)) =
      cjGaussianClock β n m := by
  have hTerm (j : Fin m) : cjGaussianDiskClock β (cjGaussianHorizontalPrefixEmbedding hmn j) =
      (4 / β) * (1 / ((n - j.val : ℕ) : ℝ)) := by
    unfold cjGaussianDiskClock
    rw [← cjGaussianClock_succ_sub_eq_shape β (cjGaussianHorizontalPrefixEmbedding hmn j),
      cjGaussianClock_succ_sub]
    change 4 / β / ((n - j.val : ℕ) : ℝ) = (4 / β) * (1 / ((n - j.val : ℕ) : ℝ))
    ring
  simp_rw [hTerm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / ((n - j : ℕ) : ℝ)) m]
  rfl

theorem cjGaussianHorizontalConvergence_sum_clock_le {β T : ℝ}
    (hβ : 0 < β) (hT₀ : 0 ≤ T) (hT : T < 1) (n : ℕ) :
    (∑ j : Fin (finiteJacobiCellIndex (n + 1) T), cjGaussianDiskClock β
      (cjGaussianHorizontalPrefixEmbedding
        (Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)) j)) ≤
      (4 / β) * (T / (1 - T)) := by
  rw [cjGaussianHorizontalConvergence_sum_clock]
  have hCell := (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  have h := coe_cjGaussianGrid_le_compact hβ hT
    (n := n) ⟨finiteJacobiCellIndex (n+1) T, finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T⟩ hCell
  simpa only [coe_cjGaussianGrid hβ] using h

end SineBetaMom

end
