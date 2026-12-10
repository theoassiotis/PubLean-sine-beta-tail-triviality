module

public import SineBetaMom.PhaseEulerCells
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

/-- Project time to a closed interval. -/
def phaseEulerClip (a b t : ℝ) : ℝ := max a (min t b)

theorem monotone_phaseEulerClip (a b : ℝ) : Monotone (phaseEulerClip a b) :=
  fun _ _ h => max_le_max_left a (min_le_min_right b h)

theorem phaseEulerClip_of_le_left {a b t : ℝ} (h : t ≤ a) : phaseEulerClip a b t = a :=
  max_eq_left ((min_le_left _ _).trans h)

theorem phaseEulerClip_of_ge_right {a b t : ℝ} (hab : a ≤ b) (h : b ≤ t) :
    phaseEulerClip a b t = b := by
  unfold phaseEulerClip
  rw [min_eq_right h, max_eq_right hab]

theorem phaseEulerClip_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    phaseEulerClip a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- Left endpoint of the intersection of two cells. -/
def phaseEulerIntersectionStart (a c : ℝ) : ℝ := max a c

/-- Right endpoint, clamped at the left endpoint when the cells do not overlap. -/
def phaseEulerIntersectionEnd (a b c d : ℝ) : ℝ := max (phaseEulerIntersectionStart a c) (min b d)

theorem phaseEulerIntersectionStart_le_end (a b c d : ℝ) :
    phaseEulerIntersectionStart a c ≤ phaseEulerIntersectionEnd a b c d :=
  le_max_left _ _

theorem phaseEulerIntersectionEnd_eq_min {a b c d : ℝ}
    (h : phaseEulerIntersectionStart a c < phaseEulerIntersectionEnd a b c d) :
    phaseEulerIntersectionEnd a b c d = min b d := by
  unfold phaseEulerIntersectionEnd at h ⊢
  rcases le_total (phaseEulerIntersectionStart a c) (min b d) with h₁ | h₁
  · exact max_eq_right h₁
  · rw [max_eq_left h₁] at h
    exact (lt_irrefl _ h).elim

private theorem phaseEuler_intersection_clipped_cases {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (phaseEulerClip a b c = phaseEulerClip a b d ∧
      phaseEulerIntersectionStart a c = phaseEulerIntersectionEnd a b c d) ∨
    (phaseEulerClip a b c = phaseEulerIntersectionStart a c ∧
      phaseEulerClip a b d = phaseEulerIntersectionEnd a b c d) := by
  by_cases hbc : b ≤ c
  · left
    refine ⟨(phaseEulerClip_of_ge_right hab hbc).trans
      (phaseEulerClip_of_ge_right hab (hbc.trans hcd)).symm, ?_⟩
    exact (max_eq_left ((min_le_left b d).trans (hbc.trans (le_max_right a c)))).symm
  by_cases hda : d ≤ a
  · left
    refine ⟨(phaseEulerClip_of_le_left (hcd.trans hda)).trans
      (phaseEulerClip_of_le_left hda).symm, ?_⟩
    exact (max_eq_left ((min_le_right b d).trans (hda.trans (le_max_left a c)))).symm
  right
  have hcb := le_of_not_ge hbc
  have had := le_of_not_ge hda
  have hS : max a c ≤ min b d := max_le (le_min hab had) (le_min hcb hcd)
  simp only [phaseEulerClip, phaseEulerIntersectionEnd, phaseEulerIntersectionStart]
  rw [min_eq_left hcb, max_eq_right hS, min_comm d b, max_eq_right (le_min hab had)]
  exact ⟨rfl, rfl⟩

theorem phaseEulerStep_clipped_eq_intersection (P : PhaseModel) (β δ spectral x : ℝ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (ω : P.Sample) :
    phaseEulerStep P β δ spectral (phaseEulerClip a b c) (phaseEulerClip a b d) x ω =
      phaseEulerStep P β δ spectral (phaseEulerIntersectionStart a c)
        (phaseEulerIntersectionEnd a b c d) x ω := by
  rcases phaseEuler_intersection_clipped_cases hab hcd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂, phaseEulerStep_self, phaseEulerStep_self]
  · rw [h₁,h₂]

theorem phaseEuler_clipped_length_eq_intersection {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    phaseEulerClip a b d - phaseEulerClip a b c =
      phaseEulerIntersectionEnd a b c d - phaseEulerIntersectionStart a c := by
  rcases phaseEuler_intersection_clipped_cases hab hcd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂, sub_self, sub_self]
  · rw [h₁,h₂]

private theorem phaseEulerIntersection_swap (a b c d : ℝ) :
    phaseEulerIntersectionStart c a = phaseEulerIntersectionStart a c ∧
      phaseEulerIntersectionEnd c d a b = phaseEulerIntersectionEnd a b c d := by
  simp only [phaseEulerIntersectionEnd, phaseEulerIntersectionStart]
  constructor
  · exact max_comm _ _
  · rw [max_comm c a, min_comm d b]

/-- The increment of a continuous Euler interpolant over a subinterval
is the frozen sum over the original cells clipped to that subinterval. -/
theorem phaseEulerInterpolated_increment_eq_clipped {P : PhaseModel} {β δ spectral : ℝ}
    {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ) (x₀ : P.Sample → ℝ)
    {c d : ℝ} (hcd : c ≤ d) (ω : P.Sample) :
    phaseEulerInterpolated P β δ spectral τ n x₀ d ω -
      phaseEulerInterpolated P β δ spectral τ n x₀ c ω =
      ∑ i ∈ Finset.range n,
        phaseEulerStep P β δ spectral (phaseEulerClip c d (τ i)) (phaseEulerClip c d (τ (i+1)))
          (phaseEulerGrid P β δ spectral τ x₀ i ω) ω := by
  unfold phaseEulerInterpolated
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x := phaseEulerGrid P β δ spectral τ x₀ i ω
  have hi := hτ (Nat.le_succ i)
  have hEq := phaseEulerStep_add P β δ spectral (τ i)
    (phaseEulerClip (τ i) (τ (i+1)) c) (phaseEulerClip (τ i) (τ (i+1)) d) x ω
  change phaseEulerStep P β δ spectral (τ i) (phaseEulerClip (τ i) (τ (i+1)) d) x ω -
    phaseEulerStep P β δ spectral (τ i) (phaseEulerClip (τ i) (τ (i+1)) c) x ω = _
  rw [← hEq, add_sub_cancel_left,
    phaseEulerStep_clipped_eq_intersection P β δ spectral x hi hcd ω,
    phaseEulerStep_clipped_eq_intersection P β δ spectral x hcd hi ω]
  obtain ⟨hStart, hEnd⟩ := phaseEulerIntersection_swap (τ i) (τ (i+1)) c d
  rw [hStart,hEnd]

/-- Refine one frozen sum by intersecting its cells with the cells of
a second partition of the same interval. -/
theorem sum_phaseEulerStep_intersection {P : PhaseModel} {β δ spectral : ℝ}
    {τ σ : ℕ → ℝ} (hτ : Monotone τ) (hσ : Monotone σ) {n m : ℕ}
    (h0 : τ 0 = σ 0) (h1 : τ n = σ m) (U : ℕ → P.Sample → ℝ) (ω : P.Sample) :
    (∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range m),
        phaseEulerStep P β δ spectral (phaseEulerIntersectionStart (τ p.1) (σ p.2))
          (phaseEulerIntersectionEnd (τ p.1) (τ (p.1+1)) (σ p.2) (σ (p.2+1))) (U p.1 ω) ω := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  let ρ (j : ℕ) := phaseEulerClip (τ i) (τ (i+1)) (σ j)
  have hρ0 : ρ 0 = τ i := phaseEulerClip_of_le_left (h0.ge.trans (hτ (Nat.zero_le _)))
  have hρm : ρ m = τ (i+1) :=
    phaseEulerClip_of_ge_right (hτ (Nat.le_succ i))
      ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq h1)
  have hs := sum_phaseEulerStep P β δ spectral (U i ω) ρ m ω
  rw [hρ0, hρm] at hs
  refine hs.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact phaseEulerStep_clipped_eq_intersection P β δ spectral (U i ω)
    (hτ (Nat.le_succ i)) (hσ (Nat.le_succ j)) ω

theorem sum_phaseEulerStep_intersection_right {P : PhaseModel} {β δ spectral : ℝ}
    {τ σ : ℕ → ℝ} (hτ : Monotone τ) (hσ : Monotone σ) {n m : ℕ}
    (h0 : τ 0 = σ 0) (h1 : τ n = σ m) (V : ℕ → P.Sample → ℝ) (ω : P.Sample) :
    (∑ j ∈ Finset.range m, phaseEulerStep P β δ spectral (σ j) (σ (j+1)) (V j ω) ω) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range m),
        phaseEulerStep P β δ spectral (phaseEulerIntersectionStart (τ p.1) (σ p.2))
          (phaseEulerIntersectionEnd (τ p.1) (τ (p.1+1)) (σ p.2) (σ (p.2+1))) (V p.2 ω) ω := by
  rw [sum_phaseEulerStep_intersection hσ hτ h0.symm h1.symm V ω,
    Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨hStart, hEnd⟩ := phaseEulerIntersection_swap (τ i) (τ (i+1)) (σ j) (σ (j+1))
  rw [hStart,hEnd]

theorem phaseEulerIntersection_total_length {τ σ : ℕ → ℝ} (hτ : Monotone τ) (hσ : Monotone σ)
    {n m : ℕ} (h0 : τ 0 = σ 0) (h1 : τ n = σ m) :
    (∑ p ∈ (Finset.range n ×ˢ Finset.range m),
      (phaseEulerIntersectionEnd (τ p.1) (τ (p.1+1)) (σ p.2) (σ (p.2+1)) -
        phaseEulerIntersectionStart (τ p.1) (σ p.2))) = τ n - τ 0 := by
  rw [Finset.sum_product, ← Finset.sum_range_sub τ n]
  apply Finset.sum_congr rfl
  intro i hi
  let ρ (j : ℕ) := phaseEulerClip (τ i) (τ (i+1)) (σ j)
  have hρ0 : ρ 0 = τ i := phaseEulerClip_of_le_left (h0.ge.trans (hτ (Nat.zero_le _)))
  have hρm : ρ m = τ (i+1) :=
    phaseEulerClip_of_ge_right (hτ (Nat.le_succ i))
      ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq h1)
  calc
    _ = ∑ j ∈ Finset.range m, (ρ (j+1)-ρ j) := Finset.sum_congr rfl fun j _ =>
      (phaseEuler_clipped_length_eq_intersection (hτ (Nat.le_succ i)) (hσ (Nat.le_succ j))).symm
    _ = _ := by rw [Finset.sum_range_sub, hρ0, hρm]

theorem nonoverlappingTimeCells_phaseEulerIntersections {τ σ : ℕ → ℝ}
    (hτ : Monotone τ) (hσ : Monotone σ) (n m : ℕ) :
    NonoverlappingTimeCells ((Finset.range n ×ˢ Finset.range m))
      (fun p => phaseEulerIntersectionStart (τ p.1) (σ p.2))
      (fun p => phaseEulerIntersectionEnd (τ p.1) (τ (p.1+1)) (σ p.2) (σ (p.2+1))) := by
  let S (p : ℕ × ℕ) := phaseEulerIntersectionStart (τ p.1) (σ p.2)
  let E (p : ℕ × ℕ) := phaseEulerIntersectionEnd (τ p.1) (τ (p.1+1)) (σ p.2) (σ (p.2+1))
  have hSE (p : ℕ × ℕ) : S p ≤ E p := phaseEulerIntersectionStart_le_end _ _ _ _
  refine ⟨fun p _ => hSE p, fun p _ q _ hpq => ?_⟩
  change E p ≤ S q ∨ E q ≤ S p ∨ S p = E p ∨ S q = E q
  rcases (hSE p).eq_or_lt with hp | hp
  · exact Or.inr (Or.inr (Or.inl hp))
  rcases (hSE q).eq_or_lt with hq | hq
  · exact Or.inr (Or.inr (Or.inr hq))
  have hb (z : ℕ × ℕ) (hz : S z < E z) : E z = min (τ (z.1+1)) (σ (z.2+1)) :=
    phaseEulerIntersectionEnd_eq_min hz
  rw [hb p hp, hb q hq]
  rcases lt_trichotomy p.1 q.1 with hpq₁ | h₁ | hpq₁
  · exact Or.inl ((min_le_left _ _).trans ((hτ (Nat.succ_le_of_lt hpq₁)).trans (le_max_left _ _)))
  · have h₂ : p.2 ≠ q.2 := fun h₂ => hpq (Prod.ext h₁ h₂)
    rcases lt_or_gt_of_ne h₂ with h₂ | h₂
    · exact Or.inl ((min_le_right _ _).trans ((hσ (Nat.succ_le_of_lt h₂)).trans (le_max_right _ _)))
    · exact Or.inr (Or.inl ((min_le_right _ _).trans ((hσ (Nat.succ_le_of_lt h₂)).trans (le_max_right _ _))))
  · exact Or.inr (Or.inl ((min_le_left _ _).trans ((hτ (Nat.succ_le_of_lt hpq₁)).trans (le_max_left _ _))))

end SineBetaMom

end
