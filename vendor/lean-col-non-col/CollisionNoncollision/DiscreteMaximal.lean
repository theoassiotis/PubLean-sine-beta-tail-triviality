module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Data.Finset.Sort

/-! Ville's maximal bound for actual nonnegative supermartingales. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem supermartingale_maximal_finite_nat {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Measure Ω} [IsFiniteMeasure ν] {ℱ : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) (hNonneg : ∀ n, 0 ≤ᵐ[ν] Y n)
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ENNReal.ofReal a * ν {ω | ∃ n ≤ N, a ≤ Y n ω} ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂ν) := by
  let τ (ω : Ω) : WithTop ℕ := (hittingBtwn Y (Ici a) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ := hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτN (ω : Ω) : τ ω ≤ N :=
    WithTop.coe_le_coe.mpr (hittingBtwn_le (u := Y) (s := Ici a) (n := 0) (m := N) ω)
  have hInt : Integrable (stoppedValue Y τ) ν := integrable_stoppedValue ℕ hτ hY.integrable hτN
  have hStopNonneg : 0 ≤ᵐ[ν] stoppedValue Y τ := by
    filter_upwards [ae_all_iff.mpr hNonneg] with ω hω
    exact hω _
  have hExpect : (∫ ω, stoppedValue Y τ ω ∂ν) ≤ ∫ ω, Y 0 ω ∂ν := by
    have hh := hY.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun ω => bot_le) hτN
    change (∫ ω, -(Y 0 ω) ∂ν) ≤ ∫ ω, -(stoppedValue Y τ ω) ∂ν at hh
    simpa only [integral_neg, neg_le_neg_iff] using hh
  let E := {ω | ∃ n ≤ N, a ≤ Y n ω}
  have hE : MeasurableSet E := by
    have he : E = ⋃ n : Fin (N + 1), {ω | a ≤ Y n ω} := by
      ext ω
      simp only [E, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn, h⟩ => ⟨⟨n, Nat.lt_succ_of_le hn⟩, h⟩,
        fun ⟨n, h⟩ => ⟨n, Nat.le_of_lt_succ n.2, h⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      ((hY.stronglyMeasurable n).measurable.mono (ℱ.le n) le_rfl)
  have hThreshold (ω : Ω) (hω : ω ∈ E) : a ≤ stoppedValue Y τ ω := by
    change stoppedValue Y (fun ω => (hittingBtwn Y (Ici a) 0 N ω : ℕ)) ω ∈ Ici a
    apply stoppedValue_hittingBtwn_mem
    obtain ⟨n, hn, hωn⟩ := hω
    exact ⟨n, ⟨Nat.zero_le n, hn⟩, hωn⟩
  have hLower := setIntegral_ge_of_const_le_real hE (measure_ne_top _ _) hThreshold hInt.integrableOn
  have hUpper : (∫ ω in E, stoppedValue Y τ ω ∂ν) ≤ ∫ ω, Y 0 ω ∂ν :=
    (setIntegral_le_integral hInt hStopNonneg).trans hExpect
  have hh := ENNReal.ofReal_le_ofReal (hLower.trans hUpper)
  simpa only [Measure.real, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

def filtrationTimeChange {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    (ℱ : Filtration ι m) (r : ℕ → ι) (hr : Monotone r) : Filtration ℕ m :=
  ⟨fun n => ℱ (r n), fun _ _ h => ℱ.mono (hr h), fun n => ℱ.le (r n)⟩

theorem supermartingale_timeChange {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] {ν : Measure Ω} {ℱ : Filtration ι m} {Y : ι → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) (r : ℕ → ι) (hr : Monotone r) :
    Supermartingale (fun n => Y (r n)) (filtrationTimeChange ℱ r hr) ν :=
  ⟨fun n => hY.stronglyAdapted (r n), fun _i _j hij => hY.condExp_ae_le (hr hij),
    fun n => hY.integrable (r n)⟩

/-- The maximal estimate over any finite set of linearly ordered observation
times, with the initial expectation taken at the bottom time. -/
theorem supermartingale_maximal_finset {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) (hNonneg : ∀ t, 0 ≤ᵐ[ν] Y t)
    {a : ℝ} (ha : 0 < a) (s : Finset ι) :
    ENNReal.ofReal a * ν {ω | ∃ t ∈ s, a ≤ Y t ω} ≤ ENNReal.ofReal (∫ ω, Y ⊥ ω ∂ν) := by
  classical
  by_cases hs : s.Nonempty
  · have hc : 0 < s.card := Finset.card_pos.mpr hs
    let idx (n : ℕ) : Fin s.card := ⟨min n (s.card - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hc zero_lt_one)⟩
    let r (n : ℕ) := s.orderEmbOfFin rfl (idx n)
    have hr : Monotone r := fun i j hij => (s.orderEmbOfFin rfl).monotone
      (show idx i ≤ idx j from min_le_min_right _ hij)
    have hSub : {ω | ∃ t ∈ s, a ≤ Y t ω} ⊆ {ω | ∃ n ≤ s.card - 1, a ≤ Y (r n) ω} := by
      rintro ω ⟨t, ht, hω⟩
      have htR : t ∈ range (s.orderEmbOfFin rfl) := by simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using ht
      obtain ⟨i, rfl⟩ := htR
      have hi : i.val ≤ s.card - 1 := Nat.le_sub_one_of_lt i.2
      refine ⟨i.val, hi, ?_⟩
      have he : idx i.val = i := Fin.ext (min_eq_left hi)
      simpa only [r, he] using hω
    have hmax := supermartingale_maximal_finite_nat (supermartingale_timeChange hY r hr)
      (fun n => hNonneg (r n)) ha (s.card - 1)
    have hInitial : (∫ ω, Y (r 0) ω ∂ν) ≤ ∫ ω, Y ⊥ ω ∂ν := by
      simpa only [Measure.restrict_univ] using
        hY.setIntegral_le (show (⊥ : ι) ≤ r 0 from bot_le) MeasurableSet.univ
    exact (mul_le_mul' le_rfl (measure_mono hSub)).trans
      (hmax.trans (ENNReal.ofReal_le_ofReal hInitial))
  · have he : {ω | ∃ t ∈ s, a ≤ Y t ω} = ∅ := by simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [he, measure_empty, mul_zero]
    exact bot_le

/-- Ville's maximal inequality on any countable linearly ordered time set
with a bottom time. Nonnegativity is required only almost everywhere at
each observation time. -/
theorem supermartingale_maximal_countable {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ}
    (hY : Supermartingale Y ℱ ν) (hNonneg : ∀ t, 0 ≤ᵐ[ν] Y t)
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * ν {ω | ∃ t, a ≤ Y t ω} ≤ ENNReal.ofReal (∫ ω, Y ⊥ ω ∂ν) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hEvent : {ω | ∃ t, a ≤ Y t ω} = ⋃ n : ℕ, {ω | a ≤ Y (e n) ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ => by obtain ⟨n, rfl⟩ := he t; exact ⟨n, ht⟩,
      fun ⟨n, hn⟩ => ⟨e n, hn⟩⟩
  rw [hEvent, measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  apply iSup_le
  intro n
  have hFinite : accumulate (fun j : ℕ => {ω | a ≤ Y (e j) ω}) n =
      {ω | ∃ t ∈ (Finset.range (n + 1)).image e, a ≤ Y t ω} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨j, hj, hωj⟩ := mem_accumulate.mp hω
      exact ⟨e j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, hωj⟩
    · rintro ⟨t, ht, hω⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact mem_accumulate.mpr ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hω⟩
  rw [hFinite]
  exact supermartingale_maximal_finset hY hNonneg ha _

/-- An event-integral formulation of the supermartingale property gives the
same maximal estimate, without introducing conditional expectations in the input. -/
theorem maximal_countable_of_setIntegral_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    (ℱ : Filtration ι m) (Y : ι → Ω → ℝ)
    (hMeas : ∀ t, @Measurable Ω ℝ (ℱ t) _ (Y t))
    (hInt : ∀ t, Integrable (Y t) ν) (hNonneg : ∀ t, 0 ≤ᵐ[ν] Y t)
    (hSuper : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, Y t ω ∂ν) ≤ ∫ ω in A, Y s ω ∂ν)
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * ν {ω | ∃ t, a ≤ Y t ω} ≤ ENNReal.ofReal (∫ ω, Y ⊥ ω ∂ν) := by
  have hNeg : Submartingale (-Y) ℱ ν :=
    submartingale_of_setIntegral_le (fun t => (hMeas t).stronglyMeasurable.neg)
      (fun t => (hInt t).neg) (fun s t hst A hA => by
        change (∫ ω in A, -(Y s ω) ∂ν) ≤ ∫ ω in A, -(Y t ω) ∂ν
        simpa only [integral_neg, neg_le_neg_iff] using hSuper s t hst A hA)
  have hY : Supermartingale Y ℱ ν := by simpa only [neg_neg] using hNeg.neg
  exact supermartingale_maximal_countable hY hNonneg ha

end
end CollisionNoncollision
end
