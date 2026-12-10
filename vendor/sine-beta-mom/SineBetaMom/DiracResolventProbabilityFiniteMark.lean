module

public import SineBetaMom.DiracResolventProbabilityMark
public import SineBetaMom.CJHorizontalPathLaw

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem cjVerticalDriftRate_eq_hyperbolicDecayRate (β δ : ℝ) :
    cjVerticalDriftRate β δ = hyperbolicDecayRate β δ := by
  unfold cjVerticalDriftRate hyperbolicDecayRate
  ring

theorem diracStepRadius_eq_cjVerticalSourceBase (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    diracStepRadius (n+1) t = cjVerticalSourceBase n (cjVerticalStepIndex n t) := by
  have hFloor := Int.natCast_floor_eq_floor
    (show 0 ≤ ((n + 1 : ℕ) : ℝ) * t from mul_nonneg (by positivity) ht)
  simp only [diracStepRadius, Nat.add_one_ne_zero, ite_false, cjVerticalSourceBase, cjVerticalStepIndex,
    ← hFloor, Int.cast_natCast]

/-- The Dirac path of the real-tilt finite Fact 30 row in physical time.
The endpoint uses all horizontal increments, including the last circle step. -/
noncomputable def cjHorizontalSourceDiracPath {n : ℕ}
    (a : (Fin n → ℝ) × (Fin (n+1) → ℝ)) : DiracPath where
  x t := cjHorizontalSourceX a (cjVerticalStepIndex n t)
  y t := cjVerticalStepY a.1 t
  endpoint := cjHorizontalSourceX a (n+1)

/-- A single finite envelope for the vertical and horizontal estimates. -/
noncomputable def cjDiracSourceMark (β δ ε : ℝ) (n : ℕ)
    (a : (Fin n → ℝ) × (Fin (n+1) → ℝ)) : ℝ :=
  max (cjVerticalSourceKappa β δ ε n a.1)
    (cjHorizontalSourceKappa (hyperbolicDecayRate β δ-ε) n a)

/-- The exact source rows admit a common positive measurable mark with
uniformly tight upper tails for both of their path coordinates. -/
theorem cjDiracSourceMark_bounds_and_tight {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hεc : ε < hyperbolicDecayRate β δ) :
    (∀ n, Measurable (cjDiracSourceMark β δ ε n)) ∧
    (∀ n a, 0 < cjDiracSourceMark β δ ε n a) ∧
    (∀ n, ∀ᵐ a ∂cjHorizontalSourceLaw β δ n,
      DiracPathBounds (cjHorizontalSourceDiracPath a) (n+1)
        (hyperbolicDecayRate β δ-ε) (hyperbolicDecayRate β δ+ε)
        (hyperbolicDecayRate β δ-ε) (cjDiracSourceMark β δ ε n a)) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ n,
      cjHorizontalSourceLaw β δ n {a | R < cjDiracSourceMark β δ ε n a} ≤ η) := by
  let c := hyperbolicDecayRate β δ
  have hRate : cjVerticalDriftRate β δ = c := cjVerticalDriftRate_eq_hyperbolicDecayRate β δ
  have h34 := cjProposition34_real hβ hδ hε (hRate.symm ▸ hεc)
  have h35 := cjProposition35_real hβ hδ (sub_pos.mpr hεc)
    (hRate.symm ▸ sub_lt_self c hε)
  have hFst (n : ℕ) : MeasurePreserving Prod.fst
      (cjHorizontalSourceLaw β δ n) (cjVerticalSourceLaw β δ n) := by
    let (j : Fin (n+1)) : IsProbabilityMeasure (cjPearsonLaw (cjHorizontalPearsonShape β δ j)) :=
      cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
    exact measurePreserving_fst
  refine ⟨fun n => ((h34.1 n).comp measurable_fst).max (h35.1 n),
    fun n a => (h34.2.1 n a.1).trans_le (le_max_left _ _), ?_, ?_⟩
  · intro n
    filter_upwards [(hFst n).quasiMeasurePreserving.ae (h34.2.2.2 n)] with a ha
    have hLeV : cjVerticalSourceKappa β δ ε n a.1 ≤ cjDiracSourceMark β δ ε n a := le_max_left _ _
    have hLeH : cjHorizontalSourceKappa (c-ε) n a ≤ cjDiracSourceMark β δ ε n a := le_max_right _ _
    have hVpos := h34.2.1 n a.1
    have hMarkPos := hVpos.trans_le hLeV
    have hPow (p : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
        0 ≤ cjVerticalSourceBase n (cjVerticalStepIndex n t) ^ p :=
      Real.rpow_nonneg (cjVerticalSourceBase_pos (cjVerticalStepIndex_le ht.1 ht.2)).le _
    constructor
    · intro t ht
      have h := (ha _ (cjVerticalStepIndex_le ht.1 ht.2)).1
      rw [hRate] at h
      rw [diracStepRadius_eq_cjVerticalSourceBase n ht.1]
      exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hMarkPos hVpos).mpr hLeV)
        (hPow (c+ε) ht)).trans h
    · intro t ht
      have h := (ha _ (cjVerticalStepIndex_le ht.1 ht.2)).2
      rw [hRate] at h
      rw [diracStepRadius_eq_cjVerticalSourceBase n ht.1]
      exact h.trans (mul_le_mul_of_nonneg_right hLeV (hPow (c-ε) ht))
    · intro t ht
      rw [diracStepRadius_eq_cjVerticalSourceBase n ht.1]
      exact (h35.2.2.2 n a _ (cjVerticalStepIndex_le ht.1 ht.2)).trans
        (mul_le_mul_of_nonneg_right hLeH (hPow (c-ε) ht))
  · intro η hη
    by_cases hηTop : η = ∞
    · exact ⟨1, zero_lt_one, fun _ => hηTop ▸ le_top⟩
    let εTail := η.toReal / 2
    have hTail : 0 < εTail := div_pos (ENNReal.toReal_pos hη.ne' hηTop) (by norm_num)
    obtain ⟨RV, hRV, hV⟩ := h34.2.2.1 εTail hTail
    obtain ⟨RH, _, hH⟩ := h35.2.2.1 εTail hTail
    let R := max RV RH
    refine ⟨R, zero_lt_one.trans_le (hRV.trans (le_max_left _ _)), fun n => ?_⟩
    let V : Set (Fin n → ℝ) := {a | RV < cjVerticalSourceKappa β δ ε n a}
    let H : Set ((Fin n → ℝ) × (Fin (n+1) → ℝ)) := {a | RH < cjHorizontalSourceKappa (c-ε) n a}
    have hVmeas : MeasurableSet V := measurableSet_lt measurable_const (h34.1 n)
    have hSub : {a | R < cjDiracSourceMark β δ ε n a} ⊆ Prod.fst ⁻¹' V ∪ H := by
      intro a ha
      change R < max (cjVerticalSourceKappa β δ ε n a.1) (cjHorizontalSourceKappa (c-ε) n a) at ha
      rcases lt_max_iff.mp ha with hv | hh
      · exact Or.inl ((le_max_left RV RH).trans_lt hv)
      · exact Or.inr ((le_max_right RV RH).trans_lt hh)
    have hVMap : cjHorizontalSourceLaw β δ n (Prod.fst ⁻¹' V) = cjVerticalSourceLaw β δ n V := by
      rw [← (hFst n).map_eq, Measure.map_apply (hFst n).measurable hVmeas]
    calc
      _ ≤ cjHorizontalSourceLaw β δ n (Prod.fst ⁻¹' V ∪ H) := measure_mono hSub
      _ ≤ cjHorizontalSourceLaw β δ n (Prod.fst ⁻¹' V) + cjHorizontalSourceLaw β δ n H :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal εTail + ENNReal.ofReal εTail := by
        rw [hVMap]
        exact add_le_add (hV n) (hH n)
      _ = η := by
        rw [← ENNReal.ofReal_add hTail.le hTail.le,
          show εTail + εTail = η.toReal from add_halves _, ENNReal.ofReal_toReal hηTop]

/-- Transport the exact finite bounds to one common coupling that preserves
each independent Fact 30 row. No coupling condition between ranks is needed. -/
theorem cjDiracSourceMark_of_measurePreserving_rows
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hεc : ε < hyperbolicDecayRate β δ)
    {row : (n : ℕ) → Ω → (Fin n → ℝ) × (Fin (n+1) → ℝ)}
    (hRow : ∀ n, MeasurePreserving (row n) μ (cjHorizontalSourceLaw β δ n)) :
    (∀ n, Measurable (fun ω => cjDiracSourceMark β δ ε n (row n ω))) ∧
    (∀ᵐ ω ∂μ, ∀ n, 0 < cjDiracSourceMark β δ ε n (row n ω) ∧
      DiracPathBounds (cjHorizontalSourceDiracPath (row n ω)) (n+1)
        (hyperbolicDecayRate β δ-ε) (hyperbolicDecayRate β δ+ε)
        (hyperbolicDecayRate β δ-ε) (cjDiracSourceMark β δ ε n (row n ω))) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ n,
      μ {ω | R < cjDiracSourceMark β δ ε n (row n ω)} ≤ η) := by
  obtain ⟨hm, hp, hb, ht⟩ := cjDiracSourceMark_bounds_and_tight hβ hδ hε hεc
  refine ⟨fun n => (hm n).comp (hRow n).measurable, ae_all_iff.mpr ?_, ?_⟩
  · intro n
    exact ((hRow n).quasiMeasurePreserving.ae (hb n)).mono fun ω h => ⟨hp n (row n ω), h⟩
  · intro η hη
    obtain ⟨R, hR, hT⟩ := ht η hη
    refine ⟨R, hR, fun n => ?_⟩
    let S := {a | R < cjDiracSourceMark β δ ε n a}
    change μ (row n ⁻¹' S) ≤ η
    rw [← Measure.map_apply (hRow n).measurable (measurableSet_lt measurable_const (hm n)),
      (hRow n).map_eq]
    exact hT n

end SineBetaMom

end
