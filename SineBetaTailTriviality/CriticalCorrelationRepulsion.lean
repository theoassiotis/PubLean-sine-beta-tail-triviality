module

public import SineBetaTailTriviality.RawEndpointBridge

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR SineBetaMom

/-- The compact-box Vandermonde estimate retains the exact checked density
version. The constant may depend on the order and on the compact box. -/
def LocalVandermondeBound (β : ℝ) (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  ∀ m, 0 < m → ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ R) →
      ρ m x ≤ C * pairProduct (fun i j => |x i - x j| ^ β)

/-- Continuity of the expectation factor in checked Theorem 1.8 yields a
uniform bound on each compact box without dividing by the Vandermonde. -/
theorem correlationFormula_local_vandermonde {m : ℕ} (hm : 0 < m)
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (β D : ℝ)
    (hFactor : Continuous (correlationFactor hm P ζ β)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ R) →
      correlationFormula hm P ζ β D x ≤ C * pairProduct (fun i j => |x i-x j|^β) := by
  let K : Set (Fin m → ℝ) := Set.pi univ (fun _ => Icc (-R) R)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hCont : Continuous (fun x => |D * correlationFactor hm P ζ β x|) :=
    (hFactor.const_mul D).abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hCont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hxK : x ∈ K := fun i _ => abs_le.mp (hx i)
  have hPref : D * correlationFactor hm P ζ β x ≤ max C 0 :=
    (le_abs_self _).trans ((hC (mem_image_of_mem _ hxK)).trans (le_max_left _ _))
  have hV : 0 ≤ pairProduct (fun i j => |x i-x j|^β) := by
    unfold pairProduct
    positivity
  simpa only [correlationFormula, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hPref hV

/-- A single phase model admits an all-order bounded density family with both
the exact correlation identity and compact Vandermonde repulsion. -/
theorem exists_repulsive_correlation_family_for_phase (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      (∀ m, 0 < m → IsCorrelationDensity S (ρ m)) ∧ LocalVandermondeBound β ρ := by
  classical
  have hEach (m : ℕ) : ∃ f : (Fin m → ℝ) → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
      (0 < m → IsCorrelationDensity S f) ∧
      (0 < m → ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → ℝ,
        (∀ i, |x i| ≤ R) → f x ≤ C * pairProduct (fun i j => |x i-x j|^β)) := by
    by_cases hm : 0 < m
    · obtain ⟨P, ζ, hP, hζ⟩ := zetaExistence_checked β ((m : ℝ)*β/2) hβ (by positivity)
      have h := theorem1_8_checked β m hm hβ S P ζ hS hP hζ
      obtain ⟨C, _, hC⟩ := h.2.1
      refine ⟨_, h.1.1, h.1.2.1, ⟨C, fun x => ?_⟩, fun _ => h.1, fun _ R => ?_⟩
      · rw [abs_of_nonneg (h.1.2.1 x)]; exact hC x
      · exact correlationFormula_local_vandermonde hm P ζ β _ h.2.2.2.1 R
    · exact ⟨fun _ => 1, measurable_const, fun _ => zero_le_one,
        ⟨1, fun _ => by norm_num⟩, fun h => (hm h).elim, fun h => (hm h).elim⟩
  choose ρ hMeas hNonneg hBound hCorr hLocal using hEach
  exact ⟨ρ, hMeas, hNonneg, hBound, hCorr, hLocal⟩

theorem pairProduct_fin_two (f : Fin 2 → Fin 2 → ℝ) : pairProduct f = f 0 1 := by
  norm_num [pairProduct, Fin.prod_univ_succ]

theorem pairProduct_fin_three (f : Fin 3 → Fin 3 → ℝ) :
    pairProduct f = f 0 1 * f 0 2 * f 1 2 := by
  norm_num [pairProduct, Fin.prod_univ_succ]

/-- At beta at least one the two-point density vanishes at least linearly on
each compact box, for pairs at distance at most one. -/
theorem LocalVandermondeBound.two_point_linear {β : ℝ} {ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    (h : LocalVandermondeBound β ρ) (hβ : 1 ≤ β) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ R) →
      |x 0-x 1| ≤ 1 → ρ 2 x ≤ C * |x 0-x 1| := by
  obtain ⟨C, hC, hBound⟩ := h 2 (by decide) R
  refine ⟨C, hC, fun x hx hd => ?_⟩
  have h0 : ρ 2 x ≤ C * |x 0-x 1|^β := by
    simpa only [pairProduct_fin_two] using hBound x hx
  exact h0.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (abs_nonneg _) hd hβ) hC)

/-- If all three pair distances are at most d≤1, the three-point density
vanishes at least cubically in d. In particular d may be the tuple diameter. -/
theorem LocalVandermondeBound.three_point_cubic {β : ℝ} {ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    (h : LocalVandermondeBound β ρ) (hβ : 1 ≤ β) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ R) →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → (∀ i j, |x i-x j| ≤ d) → ρ 3 x ≤ C*d^3 := by
  obtain ⟨C, hC, hBound⟩ := h 3 (by decide) R
  refine ⟨C, hC, fun x hx d hd hd1 hdist => ?_⟩
  have hEach (i j : Fin 3) : |x i-x j|^β ≤ d :=
    (Real.rpow_le_self_of_le_one (abs_nonneg _) ((hdist i j).trans hd1) hβ).trans (hdist i j)
  have hProd : |x 0-x 1|^β * |x 0-x 2|^β * |x 1-x 2|^β ≤ d^3 := by
    calc
      _ ≤ (d*d)*d := mul_le_mul (mul_le_mul (hEach 0 1) (hEach 0 2)
          (Real.rpow_nonneg (abs_nonneg _) _) hd) (hEach 1 2)
          (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg hd hd)
      _ = d^3 := by ring
  have h0 : ρ 3 x ≤ C * (|x 0-x 1|^β * |x 0-x 2|^β * |x 1-x 2|^β) := by
    simpa only [pairProduct_fin_three] using hBound x hx
  exact h0.trans (mul_le_mul_of_nonneg_left hProd hC)

/-- The cubic estimate stated directly with the diameter of the three-point
coordinate range; the exponent is the fixed positive number three. -/
theorem LocalVandermondeBound.three_point_diameter {β : ℝ}
    {ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    (h : LocalVandermondeBound β ρ) (hβ : 1 ≤ β) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ R) →
      Metric.diam (Set.range x) ≤ 1 → ρ 3 x ≤ C * Metric.diam (Set.range x)^3 := by
  obtain ⟨C, hC, hBound⟩ := h.three_point_cubic hβ R
  refine ⟨C, hC, fun x hx hd => hBound x hx _ Metric.diam_nonneg hd ?_⟩
  intro i j
  simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
    (Set.finite_range x).isBounded (mem_range_self i) (mem_range_self j)

/-- The same repulsive density family is a checked raw density certificate for
the actual DLR law scaled by 2π, and has all-order phase correlations. -/
theorem exists_raw_repulsive_correlation_family_for_phase (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      (∀ m, 0 < m → IsCorrelationDensity S (ρ m)) ∧
      RawDisjointRectangleCorrelation
        (((sineBetaLaw β hβ) : Measure Configuration).map
          (Configuration.dilate (2*Real.pi) (by positivity))) ρ ∧
      LocalVandermondeBound β ρ := by
  obtain ⟨ρ, hMeas, hNonneg, hBound, hCorr, hLocal⟩ :=
    exists_repulsive_correlation_family_for_phase β hβ S hS
  exact ⟨ρ, hMeas, hNonneg, hBound, hCorr,
    rawDisjointRectangleCorrelation_of_phase_count_law _ S hS ρ hCorr hBound
      (sineBeta_hasRawPhaseCountLaw β hβ S hS), hLocal⟩

/-- Unconditional local repulsion on a density family for the actual raw Sineβ
law. Both estimates include the critical case β=1. -/
theorem sineBeta_exists_raw_critical_repulsion (β : ℝ) (hβ : 1 ≤ β) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      RawDisjointRectangleCorrelation
        (((sineBetaLaw β (lt_of_lt_of_le zero_lt_one hβ)) : Measure Configuration).map
          (Configuration.dilate (2*Real.pi) (by positivity))) ρ ∧
      (∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 2 → ℝ,
        (∀ i, |x i| ≤ R) → |x 0-x 1| ≤ 1 → ρ 2 x ≤ C * |x 0-x 1|) ∧
      (∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 3 → ℝ,
        (∀ i, |x i| ≤ R) → Metric.diam (Set.range x) ≤ 1 →
          ρ 3 x ≤ C * Metric.diam (Set.range x)^3) := by
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  obtain ⟨S, hS⟩ := phaseExistence_checked β 0 hb le_rfl
  obtain ⟨ρ, hMeas, hNonneg, hBound, _, hRaw, hLocal⟩ :=
    exists_raw_repulsive_correlation_family_for_phase β hb S hS
  exact ⟨ρ, hMeas, hNonneg, hBound, hRaw,
    hLocal.two_point_linear hβ, hLocal.three_point_diameter hβ⟩

end SineBetaTailTriviality

end
