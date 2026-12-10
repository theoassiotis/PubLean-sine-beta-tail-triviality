module

public import CollisionNoncollision.VandermondeBounds

/-! The internal supercritical/critical reduction in §4 of Assiotis–Suzuki,
arXiv:2607.22333v1. The unit-law identification, correlation identities,
Vandermonde-factor input and closability are supplied explicitly. This file
asserts no external MoM, DLR, rigidity or stochastic construction result. -/

@[expose] public section

namespace CollisionNoncollision

open Set MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

/-- Local Vandermonde majorants for the actual second and third correlations
give Assumption 1.1, including β = 1 and the third exponent `3β`. -/
theorem assumption11_of_vandermonde_majorants
    {β : ℝ} {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0} {ρ₃ : Tuple 3 → ℝ≥0}
    (hβ : 1 ≤ β) (hclos : Closable μ) (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    (h₂ : ∀ a b : ℝ, a < b → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, (ρ₂ (pairTuple x y) : ℝ) ≤ C * |x - y| ^ β)
    (h₃ : ∀ a b : ℝ, a < b → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, (ρ₃ (tripleTuple x y z) : ℝ) ≤
        C * (|x - y| ^ β * |x - z| ^ β * |y - z| ^ β)) :
    Assumption11 μ := by
  refine ⟨hclos, ρ₂, ρ₃, hρ₂, hρ₃, fun a b hab => ?_⟩
  obtain ⟨C₂, hC₂, hB₂⟩ := h₂ a b hab
  obtain ⟨C₃, hC₃, hB₃⟩ := h₃ a b hab
  let C := max C₂ C₃
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  refine ⟨C, 3 * β, by positivity, ?_, ?_⟩
  · intro x hx y hy hxy
    calc
      _ ≤ C₂ * |x - y| ^ β := hB₂ x hx y hy
      _ ≤ C₂ * |x - y| := mul_le_mul_of_nonneg_left (pair_vandermonde_le_linear hβ hxy) hC₂
      _ ≤ C * |x - y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro x hx y hy z hz _
    calc
      _ ≤ C₃ * (|x - y| ^ β * |x - z| ^ β * |y - z| ^ β) := hB₃ x hx y hy z hz
      _ ≤ C₃ * diameter3 x y z ^ (3 * β) :=
        mul_le_mul_of_nonneg_left (triple_vandermonde_le_diameter hβpos) hC₃
      _ ≤ C * diameter3 x y z ^ (3 * β) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by unfold diameter3; positivity) _)

/-- The original continuous-factor reduction supplies those local majorants. -/
theorem assumption11_of_vandermonde_bounds
    {β : ℝ} {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0} {ρ₃ : Tuple 3 → ℝ≥0}
    (hβ : 1 ≤ β) (hclos : Closable μ) (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    (H₂ : Tuple 2 → ℝ) (H₃ : Tuple 3 → ℝ)
    (hFactor₂ : ∀ x y : ℝ, (ρ₂ (pairTuple x y) : ℝ) = |x - y| ^ β * H₂ (pairTuple x y))
    (hFactor₃ : ∀ x y z : ℝ, (ρ₃ (tripleTuple x y z) : ℝ) =
      |x - y| ^ β * |x - z| ^ β * |y - z| ^ β * H₃ (tripleTuple x y z))
    (hBound₂ : ∀ a b : ℝ, a < b → ∃ M : ℝ,
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, H₂ (pairTuple x y) ≤ M)
    (hBound₃ : ∀ a b : ℝ, a < b → ∃ M : ℝ,
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, H₃ (tripleTuple x y z) ≤ M) :
    Assumption11 μ := by
  apply assumption11_of_vandermonde_majorants hβ hclos hρ₂ hρ₃
  · intro a b hab
    obtain ⟨M, hM⟩ := hBound₂ a b hab
    refine ⟨max M 0, le_max_right _ _, fun x hx y hy => ?_⟩
    rw [hFactor₂, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM x hx y hy).trans (le_max_left _ _)) (by positivity)
  · intro a b hab
    obtain ⟨M, hM⟩ := hBound₃ a b hab
    refine ⟨max M 0, le_max_right _ _, fun x hx y hy z hz => ?_⟩
    rw [hFactor₃, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM x hx y hy z hz).trans (le_max_left _ _)) (by positivity)

private theorem exists_box_upper_bound {n : ℕ} {H : Tuple n → ℝ} (hH : Continuous H) (a b : ℝ) :
    ∃ M : ℝ, ∀ q ∈ Set.pi univ (fun _ : Fin n => Icc a b), H q ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hH.continuousOn
  exact ⟨M, fun q hq => (le_abs_self _).trans (hM q hq)⟩

/-- Continuous Vandermonde factors provide all the local bounds required by
the reduction, through compact closed tuple boxes. -/
theorem assumption11_of_continuous_vandermonde_factors
    {β : ℝ} {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0} {ρ₃ : Tuple 3 → ℝ≥0}
    (hβ : 1 ≤ β) (hclos : Closable μ) (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    (H₂ : Tuple 2 → ℝ) (H₃ : Tuple 3 → ℝ) (hH₂ : Continuous H₂) (hH₃ : Continuous H₃)
    (hFactor₂ : ∀ x y : ℝ, (ρ₂ (pairTuple x y) : ℝ) = |x - y| ^ β * H₂ (pairTuple x y))
    (hFactor₃ : ∀ x y z : ℝ, (ρ₃ (tripleTuple x y z) : ℝ) =
      |x - y| ^ β * |x - z| ^ β * |y - z| ^ β * H₃ (tripleTuple x y z)) :
    Assumption11 μ := by
  apply assumption11_of_vandermonde_bounds hβ hclos hρ₂ hρ₃ H₂ H₃ hFactor₂ hFactor₃
  · intro a b _
    obtain ⟨M, hM⟩ := exists_box_upper_bound hH₂ a b
    refine ⟨M, fun x hx y hy => hM (pairTuple x y) ?_⟩
    intro i _
    fin_cases i
    · exact ⟨hx.1.le, hx.2.le⟩
    · exact ⟨hy.1.le, hy.2.le⟩
  · intro a b _
    obtain ⟨M, hM⟩ := exists_box_upper_bound hH₃ a b
    refine ⟨M, fun x hx y hy z hz => hM (tripleTuple x y z) ?_⟩
    intro i _
    fin_cases i
    · exact ⟨hx.1.le, hx.2.le⟩
    · exact ⟨hy.1.le, hy.2.le⟩
    · exact ⟨hz.1.le, hz.2.le⟩

/-- A direct critical β = 1 check: the linear two-point threshold is included
without a limiting argument or a strict-supercritical hypothesis. -/
theorem assumption11_at_beta_one
    {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0} {ρ₃ : Tuple 3 → ℝ≥0}
    (hclos : Closable μ) (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    (H₂ : Tuple 2 → ℝ) (H₃ : Tuple 3 → ℝ) (hH₂ : Continuous H₂) (hH₃ : Continuous H₃)
    (hFactor₂ : ∀ x y : ℝ, (ρ₂ (pairTuple x y) : ℝ) = |x - y| * H₂ (pairTuple x y))
    (hFactor₃ : ∀ x y z : ℝ, (ρ₃ (tripleTuple x y z) : ℝ) =
      |x - y| * |x - z| * |y - z| * H₃ (tripleTuple x y z)) :
    Assumption11 μ := by
  apply assumption11_of_continuous_vandermonde_factors (β := 1) le_rfl
    hclos hρ₂ hρ₃ H₂ H₃ hH₂ hH₃
  · simpa only [Real.rpow_one] using hFactor₂
  · simpa only [Real.rpow_one] using hFactor₃

end
end CollisionNoncollision
