module

public import SineBetaMom.PhaseEuler

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

/-- View the clamped contribution as a full increment on the two
left-truncated endpoints. -/
theorem phaseEulerStep_clamped_eq_min {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) (i : ℕ) (t x : ℝ) (ω : P.Sample) :
    phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i t) x ω =
      phaseEulerStep P β δ spectral (min t (τ i)) (min t (τ (i+1))) x ω := by
  rcases le_total t (τ i) with h | h
  · rw [phaseEulerClampedTime_of_le_left h, min_eq_left h,
      min_eq_left (h.trans (hτ (Nat.le_succ i))), phaseEulerStep_self, phaseEulerStep_self]
  · unfold phaseEulerClampedTime
    rw [min_eq_right h, max_eq_right (le_min h (hτ (Nat.le_succ i)))]

private theorem euler_sum_range_mul_blocks (n r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n*r), f i) = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range r, f (j*r+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

                                                                    
                                                                            
theorem phaseEulerInterpolated_eq_refined_sum {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    (x₀ : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) :
    phaseEulerInterpolated P β δ spectral (fun j => τ (j*r)) n x₀ t ω =
      x₀ ω + ∑ i ∈ Finset.range (n*r),
        phaseEulerStep P β δ spectral (min t (τ i)) (min t (τ (i+1)))
          (phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀ (i/r) ω) ω := by
  let σ (j : ℕ) := τ (j*r)
  let ν (i : ℕ) := min t (τ i)
  let U (j : ℕ) := phaseEulerGrid P β δ spectral σ x₀ j ω
  have hσ : Monotone σ := fun _ _ h => hτ (Nat.mul_le_mul_right r h)
  change x₀ ω + ∑ j ∈ Finset.range n,
      phaseEulerStep P β δ spectral (σ j) (phaseEulerClampedTime σ j t) (U j) ω =
    x₀ ω + ∑ i ∈ Finset.range (n*r),
      phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (U (i/r)) ω
  rw [euler_sum_range_mul_blocks]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [phaseEulerStep_clamped_eq_min hσ]
  have hU (k : ℕ) (hk : k < r) : (j*r+k)/r = j := by
    rw [Nat.mul_comm j r, Nat.mul_add_div hr, Nat.div_eq_of_lt hk, add_zero]
  have hEq : (∑ k ∈ Finset.range r,
      phaseEulerStep P β δ spectral (ν (j*r+k)) (ν (j*r+k+1)) (U ((j*r+k)/r)) ω) =
      ∑ k ∈ Finset.range r,
        phaseEulerStep P β δ spectral (ν (j*r+k)) (ν (j*r+k+1)) (U j) ω := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hU k (Finset.mem_range.mp hk)]
  rw [hEq]
  have hT := sum_phaseEulerStep P β δ spectral (U j) (fun k => ν (j*r+k)) r ω
  simp only [Nat.add_zero] at hT
  change phaseEulerStep P β δ spectral (ν (j*r)) (ν ((j+1)*r)) (U j) ω = _
  rw [show (j+1)*r = j*r+r from Nat.succ_mul _ _]
  simpa only [Nat.add_assoc] using hT.symm

theorem phaseEulerGrid_eq_refined_sum {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    (x₀ : P.Sample → ℝ) (ω : P.Sample) :
    phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀ n ω =
      x₀ ω + ∑ i ∈ Finset.range (n*r),
        phaseEulerStep P β δ spectral (τ i) (τ (i+1))
          (phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀ (i/r) ω) ω := by
  have hσ : Monotone (fun j => τ (j*r)) := fun _ _ h => hτ (Nat.mul_le_mul_right r h)
  rw [← phaseEulerInterpolated_at_grid hσ x₀ (n := n) le_rfl,
    phaseEulerInterpolated_eq_refined_sum hτ hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hie := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [min_eq_right (hτ (Nat.le_of_lt (Finset.mem_range.mp hi))), min_eq_right (hτ hie)]

/-- At a fine grid point only the completed fine steps contribute to the
coarse interpolant. -/
theorem phaseEulerInterpolated_eq_refined_prefix {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) {n j : ℕ} (hj : j ≤ n*r)
    (x₀ : P.Sample → ℝ) (ω : P.Sample) :
    phaseEulerInterpolated P β δ spectral (fun k => τ (k*r)) n x₀ (τ j) ω =
      x₀ ω + ∑ i ∈ Finset.range j,
        phaseEulerStep P β δ spectral (τ i) (τ (i+1))
          (phaseEulerGrid P β δ spectral (fun k => τ (k*r)) x₀ (i/r) ω) ω := by
  rw [phaseEulerInterpolated_eq_refined_sum hτ hr]
  congr 1
  let Y := phaseEulerGrid P β δ spectral (fun k => τ (k*r)) x₀
  calc
    _ = ∑ i ∈ Finset.range j,
        phaseEulerStep P β δ spectral (min (τ j) (τ i)) (min (τ j) (τ (i+1))) (Y (i/r) ω) ω := by
      symm
      apply Finset.sum_subset (Finset.range_mono hj)
      intro i _ hi
      have hji : j ≤ i := by
        exact le_of_not_gt (fun hi' => hi (Finset.mem_range.mpr hi'))
      rw [min_eq_left (hτ hji), min_eq_left (hτ (hji.trans (Nat.le_succ i))), phaseEulerStep_self]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain h := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [min_eq_right (hτ ((Nat.le_succ i).trans h)), min_eq_right (hτ h)]

/-- The coarse interpolant inside one cell is its left grid value plus
one partially completed frozen step. -/
theorem phaseEulerInterpolated_in_cell {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) (x₀ : P.Sample → ℝ) {j n : ℕ} (hj : j < n)
    {t : ℝ} (hL : τ j ≤ t) (hR : t ≤ τ (j+1)) (ω : P.Sample) :
    phaseEulerInterpolated P β δ spectral τ n x₀ t ω =
      phaseEulerGrid P β δ spectral τ x₀ j ω +
        phaseEulerStep P β δ spectral (τ j) t (phaseEulerGrid P β δ spectral τ x₀ j ω) ω := by
  let X := phaseEulerGrid P β δ spectral τ x₀
  let V (i : ℕ) := phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i t) (X i ω) ω
  have hSum : (∑ i ∈ Finset.range n, V i) = ∑ i ∈ Finset.range (j+1), V i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj))
    intro i _ hi
    have hji : j+1 ≤ i := le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    dsimp only [V]
    rw [phaseEulerClampedTime_of_le_left (hR.trans (hτ hji)), phaseEulerStep_self]
  have hPrior : (∑ i ∈ Finset.range j, V i) =
      ∑ i ∈ Finset.range j, phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X i ω) ω := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [V]
    rw [phaseEulerClampedTime_of_le_right hτ ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hL)]
  have hThis : phaseEulerClampedTime τ j t = t := by
    unfold phaseEulerClampedTime
    rw [min_eq_left hR, max_eq_right hL]
  change x₀ ω + ∑ i ∈ Finset.range n, V i = X j ω + _
  rw [hSum, Finset.sum_range_succ, hPrior, ← add_assoc, ← phaseEulerGrid_eq_sum]
  simp only [V, hThis, X]

end SineBetaMom

end
