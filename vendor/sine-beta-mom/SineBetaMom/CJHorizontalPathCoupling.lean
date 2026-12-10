module

public import SineBetaMom.CJHorizontalPathHybrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

noncomputable def cjHorizontalHybridMap (T : ℝ) (L : ℕ) {n : ℕ}
    (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if n - j.val < L then cjHorizontalTruncate T (z j) else z j

theorem measurePreserving_cjHorizontalHybridMap {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (T : ℝ) (L n : ℕ) :
    MeasurePreserving (cjHorizontalHybridMap (n := n) T L)
      (Measure.pi fun j => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
      (Measure.pi fun j => cjHorizontalHybridLaw β δ T L j) := by
  let _ (j : Fin (n + 1)) := cjHorizontalHybridLaw_isProbabilityMeasure hβ hδ T L j
  exact measurePreserving_pi _ _ (f := fun (j : Fin (n + 1)) (x : ℝ) => if n - j.val < L then cjHorizontalTruncate T x else x) (fun j => by
    unfold cjHorizontalHybridLaw
    by_cases hj : n - j.val < L
    · simpa only [hj, ite_true] using
      measurePreserving_cjHorizontalTruncate (cjHorizontalPearsonShape β δ j) T
    · simp only [hj, ite_false]
      have hid : (fun x : ℝ => x) = id := by funext x; rfl
      rw [hid]
      exact MeasurePreserving.id (cjPearsonLaw (cjHorizontalPearsonShape β δ j)))

/-- A uniform finite-strip error: the right side has exactly L fixed
Pearson laws and is independent of the row length n. -/
theorem cjHorizontalHybridMap_changed_le {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (T : ℝ) (L n : ℕ) :
    (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
      {z | cjHorizontalHybridMap T L z ≠ z} ≤
      ∑ r : Fin L, cjPearsonLaw (β * (r.val : ℝ) / 2 + δ + 1) {x | T < |x|} := by
  let μ (j : Fin (n + 1)) := cjPearsonLaw (cjHorizontalPearsonShape β δ j)
  let _ (j : Fin (n + 1)) := cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
  let E (r : Fin L) : Set (Fin (n + 1) → ℝ) :=
    {z | ∃ j, n - j.val = r.val ∧ T < |z j|}
  have hSub : {z : Fin (n + 1) → ℝ | cjHorizontalHybridMap T L z ≠ z} ⊆ ⋃ r : Fin L, E r := by
    intro z hz
    have hNe : ∃ j, cjHorizontalHybridMap T L z j ≠ z j := by
      by_contra h
      push_neg at h
      exact hz (funext h)
    obtain ⟨j, hj⟩ := hNe
    have hLow : n - j.val < L := by
      by_contra hh
      exact hj (by simp [cjHorizontalHybridMap, hh])
    have hTail : T < |z j| := by
      by_contra hh
      exact hj (by simp [cjHorizontalHybridMap, hLow, cjHorizontalTruncate, le_of_not_gt hh])
    exact Set.mem_iUnion.mpr ⟨⟨n - j.val, hLow⟩, j, rfl, hTail⟩
  apply (measure_mono hSub).trans ((measure_iUnion_fintype_le (Measure.pi μ) E).trans ?_)
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : r.val ≤ n
  · let j : Fin (n + 1) := ⟨n - r.val, by omega⟩
    have hSet : E r ⊆ {z | T < |z j|} := by
      rintro z ⟨i, hi, hz⟩
      have hij : i = j := Fin.ext (by dsimp [j]; omega)
      change T < |z j|
      simpa only [hij] using hz
    have hAbs : Measurable (fun x : ℝ => |x|) := by
      simpa only [Real.norm_eq_abs, id_eq] using (measurable_id : Measurable (fun x : ℝ => x)).norm
    have hTailSet : MeasurableSet {x : ℝ | T < |x|} := measurableSet_lt measurable_const hAbs
    have hEval := (measurePreserving_eval μ j).measure_preimage hTailSet.nullMeasurableSet
    have hShape : cjHorizontalPearsonShape β δ j = β * (r.val : ℝ) / 2 + δ + 1 := by
      unfold cjHorizontalPearsonShape finiteVerblunskyShape
      dsimp [j]
      rw [Nat.sub_sub_self hr]
    exact (measure_mono hSet).trans_eq (by simpa only [μ, hShape, Set.preimage_setOf_eq, Function.eval] using hEval)
  · have hEmpty : E r = ∅ := by
      ext z
      simp only [E, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, _⟩
      omega
    simp [hEmpty]

/-- Comparing an exact row with its explicit clipping coupling requires no
independence or moment hypothesis on the event. -/
theorem cjHorizontal_coupling_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {f : Ω → Ω} (hf : MeasurePreserving f μ ν)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ E ≤ μ {x | f x ≠ x} + ν E := by
  have hSub : E ⊆ {x | f x ≠ x} ∪ f ⁻¹' E := by
    intro x hx
    by_cases hh : f x = x
    · exact Or.inr (by simpa only [mem_preimage, hh] using hx)
    · exact Or.inl hh
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans_eq
    (congrArg (fun a => μ {x | f x ≠ x} + a) (hf.measure_preimage hE.nullMeasurableSet)))

/-- The clipping coupling commutes with independent sampling of an arbitrary
vertical row. -/
theorem cjHorizontal_product_clipping_event_bound {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (L n : ℕ)
    {E : Set (Y × (Fin (n + 1) → ℝ))} (hE : MeasurableSet E) :
    μ.prod (Measure.pi fun j => cjPearsonLaw (cjHorizontalPearsonShape β δ j)) E ≤
      (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
        {z | cjHorizontalHybridMap T L z ≠ z} +
      μ.prod (Measure.pi fun j => cjHorizontalHybridLaw β δ T L j) E := by
  let ν := Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j)
  let _ (j : Fin (n + 1)) := cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
  have hMap := measurePreserving_cjHorizontalHybridMap hβ hδ T L n
  have hProd := (MeasurePreserving.id μ).prod hMap
  have h := cjHorizontal_coupling_event_bound hProd hE
  have hSet : {a : Y × (Fin (n + 1) → ℝ) | Prod.map id (cjHorizontalHybridMap T L) a ≠ a} =
      Prod.snd ⁻¹' {z | cjHorizontalHybridMap T L z ≠ z} := by
    ext a
    rcases a with ⟨y,z⟩
    simp [Prod.map, id_eq]
  rw [hSet] at h
  have hChanged : MeasurableSet {z | cjHorizontalHybridMap (n := n) T L z ≠ z} :=
    (measurableSet_eq_fun hMap.measurable measurable_id).compl
  rw [(measurePreserving_snd (μ := μ) (ν := ν)).measure_preimage hChanged.nullMeasurableSet] at h
  exact h

end SineBetaMom

end
