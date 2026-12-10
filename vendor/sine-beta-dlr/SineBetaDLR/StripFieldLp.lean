module

public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.EnergyStrip
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace SineBetaDLR

noncomputable section

def fieldStripMeasure (P : PointProcess) (r : ℝ) : Measure (Configuration × Plane) :=
  (P : Measure Configuration).prod ((volume : Measure Plane).restrict (strip r))

abbrev FieldStripLp (P : PointProcess) (r : ℝ) := Lp Plane 2 (fieldStripMeasure P r)

theorem fieldStripMeasure_eq_restrict (P : PointProcess) (r : ℝ) :
    fieldStripMeasure P r =
      ((P : Measure Configuration).prod volume).restrict ((univ : Set Configuration) ×ˢ strip r) := by
  unfold fieldStripMeasure
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem fieldStripMeasure_mono (P : PointProcess) {r R : ℝ} (hr : r ≤ R) :
    fieldStripMeasure P r ≤ fieldStripMeasure P R :=
  Measure.prod_mono le_rfl (Measure.restrict_mono_set (volume : Measure Plane) (strip_mono hr))

def fieldStripLpRestrict (P : PointProcess) {r R : ℝ} (h : r ≤ R) :
    FieldStripLp P R →L[ℝ] FieldStripLp P r :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using fieldStripMeasure_mono P h)

theorem fieldStripLpRestrict_ae (P : PointProcess) {r R : ℝ} (h : r ≤ R)
    (F : FieldStripLp P R) :
    fieldStripLpRestrict P h F =ᵐ[fieldStripMeasure P r] F :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ F

def fieldPairShift (t : ℝ) (z : Configuration × Plane) : Configuration × Plane :=
  (z.1.translate t, z.2 - onAxis t)

theorem measurePreserving_fieldPairShift (P : PointProcess) (hS : IsStationary P) (t : ℝ) :
    MeasurePreserving (fieldPairShift t) ((P : Measure Configuration).prod volume)
      ((P : Measure Configuration).prod volume) := by
  let φ := fun γ : Configuration => γ.translate t
  have hφ : MeasurePreserving φ (P : Measure Configuration) (P : Measure Configuration) :=
    ⟨Configuration.measurable_translate t, hS t⟩
  exact hφ.prod (measurePreserving_sub_right (volume : Measure Plane) (onAxis t))

theorem map_fieldStripMeasure_fieldPairShift_le (P : PointProcess) (hS : IsStationary P)
    (t : ℝ) {r R : ℝ} (h : r + |t| ≤ R) :
    (fieldStripMeasure P r).map (fieldPairShift t) ≤ fieldStripMeasure P R := by
  let μ := (P : Measure Configuration).prod (volume : Measure Plane)
  let S := (univ : Set Configuration) ×ˢ strip r
  let T := (univ : Set Configuration) ×ˢ strip R
  have hp := measurePreserving_fieldPairShift P hS t
  have hT : MeasurableSet T := MeasurableSet.univ.prod (measurableSet_strip R)
  have hs : S ⊆ (fieldPairShift t) ⁻¹' T := by
    rintro ⟨γ, X⟩ ⟨_, hX⟩
    refine ⟨mem_univ _, ?_⟩
    have hx : |X 0| ≤ r := abs_le.mpr hX
    apply abs_le.mp
    change |X 0 - t| ≤ R
    exact (abs_sub _ _).trans ((add_le_add_left hx _).trans h)
  rw [fieldStripMeasure_eq_restrict, fieldStripMeasure_eq_restrict]
  change (μ.restrict S).map (fieldPairShift t) ≤ μ.restrict T
  calc
    _ ≤ (μ.restrict ((fieldPairShift t) ⁻¹' T)).map (fieldPairShift t) :=
      Measure.map_mono (Measure.restrict_mono_set μ hs) hp.measurable
    _ = (μ.map (fieldPairShift t)).restrict T := (Measure.restrict_map hp.measurable hT).symm
    _ = _ := congrArg (fun ν : Measure (Configuration × Plane) => ν.restrict T) hp.map_eq

theorem fieldPairShiftOnStrip_preserving (P : PointProcess) (hS : IsStationary P)
    (t r : ℝ) : MeasurePreserving (fieldPairShift t) (fieldStripMeasure P r)
      ((fieldStripMeasure P r).map (fieldPairShift t)) :=
  ⟨(measurePreserving_fieldPairShift P hS t).measurable, rfl⟩

/-- Translation on a bounded horizontal window is a continuous linear map
from the L² class on any sufficiently large strip. -/
def fieldStripLpShift (P : PointProcess) (hS : IsStationary P) (t : ℝ) {r R : ℝ}
    (h : r + |t| ≤ R) : FieldStripLp P R →L[ℝ] FieldStripLp P r :=
  (Lp.compMeasurePreservingₗᵢ (E := Plane) (p := 2) ℝ (fieldPairShift t)
    (fieldPairShiftOnStrip_preserving P hS t r)).toContinuousLinearMap ∘L
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa using map_fieldStripMeasure_fieldPairShift_le P hS t h)

theorem fieldStripLpShift_ae (P : PointProcess) (hS : IsStationary P) (t : ℝ) {r R : ℝ}
    (h : r + |t| ≤ R) (F : FieldStripLp P R) :
    fieldStripLpShift P hS t h F =ᵐ[fieldStripMeasure P r] F ∘ fieldPairShift t := by
  let μ := fieldStripMeasure P r
  let A := fieldPairShift t
  let b := map_fieldStripMeasure_fieldPairShift_le P hS t h
  let i : FieldStripLp P R →L[ℝ] Lp Plane 2 (μ.map A) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using b)
  refine (Lp.coeFn_compMeasurePreserving (i F) (fieldPairShiftOnStrip_preserving P hS t r)).trans ?_
  exact ae_of_ae_map (fieldPairShiftOnStrip_preserving P hS t r).measurable.aemeasurable
    (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ F)

theorem mem_some_fieldStrip (z : Configuration × Plane) :
    ∃ n : ℕ, z.2 ∈ strip ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |z.2 0|
  exact ⟨n, abs_le.mp (by linarith)⟩

def fieldStripIndex (z : Configuration × Plane) : ℕ :=
  Nat.find (mem_some_fieldStrip z)

private theorem measurable_fieldStripIndex : Measurable fieldStripIndex :=
  measurable_find mem_some_fieldStrip (fun n => (measurableSet_strip ((n : ℝ) + 1)).preimage measurable_snd)

/-- Glue a coherent list of L² strip representatives to one jointly Borel
configuration/plane field. -/
def glueFieldStripLp (P : PointProcess) (u : ∀ n : ℕ, FieldStripLp P ((n : ℝ) + 1))
    (z : Configuration × Plane) : Plane :=
  u (fieldStripIndex z) z

theorem measurable_glueFieldStripLp (P : PointProcess)
    (u : ∀ n : ℕ, FieldStripLp P ((n : ℝ) + 1)) :
    Measurable (glueFieldStripLp P u) := by
  have hu : Measurable (fun z : ℕ × (Configuration × Plane) => u z.1 z.2) :=
    measurable_from_prod_countable_right (fun n => (Lp.stronglyMeasurable (u n)).measurable)
  exact hu.comp (measurable_fieldStripIndex.prodMk measurable_id)

theorem glueFieldStripLp_ae (P : PointProcess)
    (u : ∀ n : ℕ, FieldStripLp P ((n : ℝ) + 1))
    (hu : ∀ (n m : ℕ) (h : n ≤ m),
      fieldStripLpRestrict P (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ h)
        (u m) = u n)
    (m : ℕ) :
    glueFieldStripLp P u =ᵐ[fieldStripMeasure P ((m : ℝ) + 1)] u m := by
  let μ := (P : Measure Configuration).prod (volume : Measure Plane)
  let S (n : ℕ) := (univ : Set Configuration) ×ˢ strip ((n : ℝ) + 1)
  have hS (n : ℕ) : MeasurableSet (S n) := MeasurableSet.univ.prod (measurableSet_strip _)
  have hp (n : ℕ) : ∀ᵐ z ∂μ, n ≤ m → z ∈ S n → u n z = u m z := by
    by_cases hn : n ≤ m
    · have hr : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have he : (fun z => u n z) =ᵐ[μ.restrict (S n)] (fun z => u m z) := by
        rw [← fieldStripMeasure_eq_restrict]
        have hx := fieldStripLpRestrict_ae P hr (u m)
        exact (hu n m hn) ▸ hx
      exact ((ae_restrict_iff' (hS n)).mp he).mono (fun z hz _ hs => hz hs)
    · exact Eventually.of_forall (fun z hz _ => (hn hz).elim)
  have hall : ∀ᵐ z ∂μ, ∀ n : ℕ, n ≤ m → z ∈ S n → u n z = u m z := ae_all_iff.mpr hp
  have hμ : fieldStripMeasure P ((m : ℝ) + 1) ≤ μ.restrict (S m) :=
    (fieldStripMeasure_eq_restrict P _).le
  apply Filter.EventuallyEq.filter_mono (f := glueFieldStripLp P u) (g := (u m : _ → Plane)) _ (ae_mono hμ)
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem (hS m)] with z hz hzm
  have hi : fieldStripIndex z ≤ m := Nat.find_min' (mem_some_fieldStrip z) hzm.2
  exact hz (fieldStripIndex z) hi ⟨mem_univ _, Nat.find_spec (mem_some_fieldStrip z)⟩

end

end SineBetaDLR

end
