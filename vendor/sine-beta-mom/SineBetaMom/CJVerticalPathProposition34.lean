module

public import SineBetaMom.CJVerticalPathBound
public import SineBetaMom.CJVerticalPathTightness

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The independent positive vertical increments from Li--Valkó v1 Fact 30,
with matrix size `N=n+1`. There are exactly `n` preterminal disk increments. -/
noncomputable def cjVerticalSourceLaw (β δ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun j => cjBetaPrimeLaw (cjVerticalSourceShape β n j)
    (cjVerticalSourceShape β n j + 2 * δ + 1))

noncomputable def cjVerticalSourceKappa (β δ ε : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  cjVerticalKappa (cjVerticalSourceBase n) (cjVerticalDriftRate β δ) ε x

/-- The source staircase index, at the `N=n+1` mesh. -/
noncomputable def cjVerticalStepIndex (n : ℕ) (t : ℝ) : ℕ := ⌊((n + 1 : ℕ) : ℝ) * t⌋₊

noncomputable def cjVerticalStepTime (n : ℕ) (t : ℝ) : ℝ :=
  (cjVerticalStepIndex n t : ℝ) / (n + 1 : ℕ)

noncomputable def cjVerticalStepY {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  cjVerticalY (cjVerticalStepIndex n t) x

theorem cjVerticalStepIndex_le {n : ℕ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    cjVerticalStepIndex n t ≤ n := by
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlt : cjVerticalStepIndex n t < n + 1 := by
    apply (Nat.floor_lt (mul_nonneg hN.le ht₀)).2
    nlinarith
  omega

theorem cjVerticalY_eq_product {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (k : ℕ) :
    cjVerticalY k x = ∏ j ∈ cjVerticalPrefixIndices n k, x j := by
  apply Finset.prod_congr rfl
  intro j _
  exact abs_of_pos (hx j)

/-- The absolute-value extension used to obtain a pointwise nonnegative
martingale equals the paper's literal product almost everywhere. -/
theorem ae_cjVerticalY_eq_product {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ x ∂cjVerticalSourceLaw β δ n, ∀ k,
      cjVerticalY k x = ∏ j ∈ cjVerticalPrefixIndices n k, x j := by
  have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
    (by positivity : 0 < β / 2).trans_le (cjVerticalSourceShape_ge hβ n j)
  have ht (j : Fin n) : 0 < cjVerticalSourceShape β n j + 2 * δ + 1 := by
    have := hs j
    linarith
  letI : ∀ j : Fin n, IsProbabilityMeasure (cjBetaPrimeLaw (cjVerticalSourceShape β n j)
      (cjVerticalSourceShape β n j + 2 * δ + 1)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  have hx : ∀ᵐ x ∂cjVerticalSourceLaw β δ n, ∀ j, 0 < x j :=
    eventually_all.2 fun j => Measure.tendsto_eval_ae_ae.eventually
      (ae_cjBetaPrime_pos (cjVerticalSourceShape β n j) _)
  exact hx.mono fun x hx k => cjVerticalY_eq_product hx k

/-- Li--Valkó arXiv:2108.11039v1, Proposition 34, real nonnegative tilt:
the explicit positive constants are measurable, uniformly tight in rank, and
give both vertical envelopes, including the last preterminal row `k=n`.
The source matrix size is `N=n+1`. -/
theorem cjProposition34_real {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (_hεc : ε < cjVerticalDriftRate β δ) :
    (∀ n, Measurable (cjVerticalSourceKappa β δ ε n)) ∧
    (∀ n x, 0 < cjVerticalSourceKappa β δ ε n x) ∧
    (∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ n,
      cjVerticalSourceLaw β δ n {x | R < cjVerticalSourceKappa β δ ε n x} ≤ ENNReal.ofReal η) ∧
    (∀ n, ∀ᵐ x ∂cjVerticalSourceLaw β δ n, ∀ k ≤ n,
      (cjVerticalSourceKappa β δ ε n x)⁻¹ * cjVerticalSourceBase n k ^ (cjVerticalDriftRate β δ + ε) ≤
          cjVerticalY k x ∧
      cjVerticalY k x ≤ cjVerticalSourceKappa β δ ε n x *
        cjVerticalSourceBase n k ^ (cjVerticalDriftRate β δ - ε)) := by
  obtain ⟨lam, hlam, C, _, hBound⟩ := exists_cjVerticalPathBound hβ hδ hε
  refine ⟨fun n => measurable_cjVerticalKappa _ _ _ _,
    fun n x => cjVerticalKappa_pos _ _ _ _, ?_, ?_⟩
  · apply cjVertical_tightness_of_tail (cjVerticalSourceLaw β δ) (cjVerticalSourceKappa β δ ε) hlam
    intro n R hR
    exact ((measure_mono (cjVerticalKappa_tail_subset hR
      (fun k hk => cjVerticalSourceBase_pos hk))).trans
      (hBound n R (lt_of_lt_of_le zero_lt_one hR))).trans_eq
      (cjVertical_tail_bound_eq (lt_of_lt_of_le zero_lt_one hR))
  · intro n
    have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
      (by positivity : 0 < β / 2).trans_le (cjVerticalSourceShape_ge hβ n j)
    have ht (j : Fin n) : 0 < cjVerticalSourceShape β n j + 2 * δ + 1 := by
      have := hs j
      linarith
    filter_upwards [ae_cjVerticalY_pos hs ht] with x hx
    intro k hk
    exact cjVerticalKappa_envelopes hk (cjVerticalSourceBase_pos hk) (hx k)

/-- The staircase form of the same envelopes is precisely inequality (51),
with `c₁=cδ−ε`, `c₂=cδ+ε`, for all `0≤t<1`. -/
theorem cjInequality51_real {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hεc : ε < cjVerticalDriftRate β δ) (n : ℕ) :
    ∀ᵐ x ∂cjVerticalSourceLaw β δ n, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (cjVerticalSourceKappa β δ ε n x)⁻¹ * (1 - cjVerticalStepTime n t) ^ (cjVerticalDriftRate β δ + ε) ≤
          cjVerticalStepY x t ∧
      cjVerticalStepY x t ≤ cjVerticalSourceKappa β δ ε n x *
        (1 - cjVerticalStepTime n t) ^ (cjVerticalDriftRate β δ - ε) := by
  filter_upwards [(cjProposition34_real hβ hδ hε hεc).2.2.2 n] with x hx
  intro t ht₀ ht₁
  exact hx (cjVerticalStepIndex n t) (cjVerticalStepIndex_le ht₀ ht₁)

end SineBetaMom

end
