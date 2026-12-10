module

public import SineBetaMom.CJHorizontalPathTightness

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Independent exact Fact 30 row, with N=n+1: n beta-prime vertical
increments and N Pearson horizontal increments. -/
noncomputable def cjHorizontalSourceLaw (β δ : ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) :=
  (cjVerticalSourceLaw β δ n).prod
    (Measure.pi fun j => cjPearsonLaw (cjHorizontalPearsonShape β δ j))

/-- Horizontal coordinate reconstructed from the exact discrete increment
identity, including y_N=0 at the terminal circle step. -/
noncomputable def cjHorizontalSourceX {n : ℕ}
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) (k : ℕ) : ℝ :=
  cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) k a.2

noncomputable def cjHorizontalSourceKappa (t : ℝ) (n : ℕ)
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  max 1 ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k =>
    |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| / cjVerticalSourceBase n k ^ t)

theorem cjHorizontalSourceKappa_pos (t : ℝ) (n : ℕ)
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) :
    0 < cjHorizontalSourceKappa t n a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem measurable_cjHorizontalSourceX (n k : ℕ) :
    Measurable (fun a : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => cjHorizontalSourceX a k) := by
  unfold cjHorizontalSourceX cjHorizontalPartial
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_cjHorizontalSourceCoefficient n j).comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_cjHorizontalSourceKappa (t : ℝ) (n : ℕ) :
    Measurable (cjHorizontalSourceKappa t n) := by
  apply measurable_const.max
  apply Finset.measurable_range_sup''
  intro k _
  have hAbs : Measurable (fun a : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((measurable_cjHorizontalSourceX n (n + 1)).sub (measurable_cjHorizontalSourceX n k)).norm
  exact hAbs.div_const _

theorem cjHorizontalSourceKappa_envelope (t : ℝ) {n k : ℕ} (hk : k ≤ n)
    (a : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) :
    |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| ≤
      cjHorizontalSourceKappa t n a * cjVerticalSourceBase n k ^ t := by
  have hSup : |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| /
      cjVerticalSourceBase n k ^ t ≤ cjHorizontalSourceKappa t n a :=
    (Finset.le_sup' (fun k => |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| /
      cjVerticalSourceBase n k ^ t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (cjVerticalSourceBase_pos hk) _)).mp hSup

theorem cjHorizontalSourceKappa_tail_subset (t : ℝ) {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    {a | R < cjHorizontalSourceKappa t n a} ⊆
      {a | ∃ k < n + 1, R * cjVerticalSourceBase n k ^ t ≤
        |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k|} := by
  intro a ha
  have hs := (lt_max_iff.mp ha).resolve_left (not_lt_of_ge hR)
  have hNot : ¬ ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| /
        cjVerticalSourceBase n k ^ t)) ≤ R := not_le.mpr hs
  rw [Finset.sup'_le_iff] at hNot
  push_neg at hNot
  obtain ⟨k, hk, hkr⟩ := hNot
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact ⟨k, Finset.mem_range.mp hk,
    (lt_div_iff₀ (Real.rpow_pos_of_pos (cjVerticalSourceBase_pos hkn) _)).mp hkr |>.le⟩

/-- Li--Valkó arXiv:2108.11039v1 Proposition 35, real nonnegative tilt.
For every β>0 and 0<t<cδ, these explicit positive measurable constants are
uniformly tight and control every horizontal tail, including the endpoint.
The probability law is the exact independent finite Fact 30 row. -/
theorem cjProposition35_real {β δ t : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (ht : 0 < t) (htc : t < cjVerticalDriftRate β δ) :
    (∀ n, Measurable (cjHorizontalSourceKappa t n)) ∧
    (∀ n a, 0 < cjHorizontalSourceKappa t n a) ∧
    (∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ n,
      cjHorizontalSourceLaw β δ n {a | R < cjHorizontalSourceKappa t n a} ≤ ENNReal.ofReal η) ∧
    (∀ n a k, k ≤ n →
      |cjHorizontalSourceX a (n + 1) - cjHorizontalSourceX a k| ≤
        cjHorizontalSourceKappa t n a * cjVerticalSourceBase n k ^ t) := by
  refine ⟨measurable_cjHorizontalSourceKappa t, cjHorizontalSourceKappa_pos t, ?_, ?_⟩
  · intro η hη
    obtain ⟨R, hR, hTail⟩ := cjHorizontal_source_uniform_tail hβ hδ ht htc η hη
    exact ⟨R, hR, fun n => (measure_mono (cjHorizontalSourceKappa_tail_subset t hR)).trans (hTail n)⟩
  · intro n a k hk
    exact cjHorizontalSourceKappa_envelope t hk a

end SineBetaMom

end
