module

public import CollisionNoncollision.DyadicJumpDetection
public import CollisionNoncollision.SeparatingCore

/-! A countable dyadic-crossing criterion for agreement of one-sided state limits. -/

@[expose] public section
namespace CollisionNoncollision
open Filter MeasureTheory Set
open scoped Topology ENNReal NNRat
noncomputable section

/-- A separated scalar crossing in either orientation on one adjacent dyadic edge. -/
def dyadicScalarCrossing {E : Type*} (p : E → ℝ) (a b : ℝ) (N n : ℕ) :
    Set (ℚ≥0 → E) :=
  {ω | ∃ k : ℕ, k < N * 2 ^ n ∧
    ((p (ω (dyadicGridTime n k)) < a ∧ b < p (ω (dyadicGridTime n (k + 1)))) ∨
      (p (ω (dyadicGridTime n (k + 1))) < a ∧ b < p (ω (dyadicGridTime n k))))}

theorem measure_eventually_eq_zero_of_tendsto_measure
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (A : ℕ → Set Ω)
    (hA : Tendsto (fun n => ν (A n)) atTop (𝓝 0)) :
    ν {ω | ∀ᶠ n : ℕ in atTop, ω ∈ A n} = 0 := by
  have hnull (m : ℕ) : ν (⋂ n ≥ m, A n) = 0 := by
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hA
    filter_upwards [eventually_ge_atTop m] with n hn
    exact measure_mono (iInter_subset_of_subset n (iInter_subset _ hn))
  have heq : {ω | ∀ᶠ n : ℕ in atTop, ω ∈ A n} = ⋃ m, ⋂ n ≥ m, A n := by
    ext ω
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [heq]
  exact measure_iUnion_null hnull

/-- The criterion only needs limits of the rational trace; no measurable
choice of its one-sided state limits is required. -/
theorem ae_oneSided_limits_eq_of_dyadic_crossing_null
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ν : Measure (ℚ≥0 → E)) (p : ℕ → E → ℝ) (hp : ∀ i, Continuous (p i))
    (hsep : ∀ x y : E, x ≠ y → ∃ i, p i x ≠ p i y)
    (hnull : ∀ (i : ℕ) (a b : ℚ) (N : ℕ), a < b →
      ν {ω | ∀ᶠ n : ℕ in atTop, ω ∈ dyadicScalarCrossing (p i) a b N n} = 0) :
    ∀ᵐ ω ∂ν, ∀ t : ℝ, 0 < t → ∀ l r : E,
      Tendsto ω (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) (𝓝 l) →
      Tendsto ω (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 r) →
      (∀ q : ℚ≥0, (q : ℝ) = t → ω q = r) → l = r := by
  have hgood (i : ℕ) (a b : ℚ) (N : ℕ) : ∀ᵐ ω ∂ν,
      a < b → ¬ (∀ᶠ n : ℕ in atTop, ω ∈ dyadicScalarCrossing (p i) a b N n) := by
    by_cases hab : a < b
    · have hh : ∀ᵐ ω ∂ν, ¬ (∀ᶠ n : ℕ in atTop, ω ∈ dyadicScalarCrossing (p i) a b N n) :=
        ae_iff.mpr (by simpa only [not_not] using hnull i a b N hab)
      exact hh.mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hab h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun N => hgood i a b N] with ω hω
  intro t ht l r hl hr htrace
  by_contra hne
  obtain ⟨i, hi⟩ := hsep l r hne
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hpl := (hp i).continuousAt.tendsto.comp hl
  have hpr := (hp i).continuousAt.tendsto.comp hr
  have htr : ∀ q : ℚ≥0, (q : ℝ) = t → p i (ω q) = p i r := fun q hq => congrArg (p i) (htrace q hq)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · obtain ⟨a, hla, har⟩ := exists_rat_btwn hlt
    obtain ⟨b, hab, hbr⟩ := exists_rat_btwn har
    have hAB : a < b := by exact_mod_cast hab
    apply hω i a b N hAB
    exact (eventually_exists_dyadic_adjacent_crossing ht hN hpl hpr htr
      isOpen_Iio hla isOpen_Ioi hbr).mono fun n ⟨k, hk, hlo, hhi⟩ => ⟨k, hk, Or.inl ⟨hlo, hhi⟩⟩
  · obtain ⟨a, hra, hal⟩ := exists_rat_btwn hgt
    obtain ⟨b, hab, hbl⟩ := exists_rat_btwn hal
    have hAB : a < b := by exact_mod_cast hab
    apply hω i a b N hAB
    exact (eventually_exists_dyadic_adjacent_crossing ht hN hpl hpr htr
      isOpen_Ioi hbl isOpen_Iio hra).mono fun n ⟨k, hk, hhi, hlo⟩ => ⟨k, hk, Or.inr ⟨hlo, hhi⟩⟩

end
end CollisionNoncollision
