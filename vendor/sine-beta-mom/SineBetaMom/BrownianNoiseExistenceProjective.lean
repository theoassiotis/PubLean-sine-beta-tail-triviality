module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Instances.EReal.Lemmas

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SineBetaMom

private theorem isCompactSystem_realClosedCompactCylinders (ι : Type*) :
    IsCompactSystem (closedCompactCylinders (fun _ : ι => ℝ)) := by
  classical
  refine IsCompactSystem.of_nonempty_iInter fun C hC hCn => ?_
  choose I K hKcl hKco hCK using fun n => (mem_closedCompactCylinders (C n)).mp (hC n)
  let lift (n : ℕ) (x : I n → ℝ) (i : I n) : EReal := x i
  let V (n : ℕ) : Set (ι → EReal) := cylinder (I n) (lift n '' K n)
  have hLift (n : ℕ) : Continuous (lift n) :=
    continuous_pi fun _ => continuous_coe_real_ereal.comp (continuous_apply _)
  have hVcl (n : ℕ) : IsClosed (V n) :=
    ((hKco n).image (hLift n)).isClosed.preimage (continuous_pi fun i => continuous_apply i.val)
  have hVn (n : ℕ) : (dissipate V n).Nonempty := by
    obtain ⟨x, hx⟩ := hCn n
    refine ⟨fun i => (x i : EReal), mem_dissipate.mpr fun j hj => ?_⟩
    have hxj := mem_dissipate.mp hx j hj
    rw [hCK j] at hxj
    exact ⟨(I j).restrict x, hxj, rfl⟩
  obtain ⟨z, hz⟩ := (isCompactSystem_isCompact_isClosed (ι → EReal)).nonempty_iInter
    (fun n => ⟨(hVcl n).isCompact, hVcl n⟩) hVn
  refine ⟨fun i => (z i).toReal, mem_iInter.mpr fun n => ?_⟩
  obtain ⟨w, hw, he⟩ := show (I n).restrict z ∈ lift n '' K n from mem_iInter.mp hz n
  rw [hCK n, mem_cylinder]
  have hEq : (I n).restrict (fun i => (z i).toReal) = w := by
    funext i
    have hj : (w i : EReal) = z i.val := congrFun he i
    change (z i.val).toReal = w i
    rw [← hj, EReal.toReal_coe]
  rwa [hEq]

private theorem approx_compactCylinders {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    {S : Set (ι → ℝ)} (hS : S ∈ measurableCylinders (fun _ : ι => ℝ))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K ∈ closedCompactCylinders (fun _ : ι => ℝ), K ⊆ S ∧
      projectiveFamilyContent hP (S \ K) < ε := by
  obtain ⟨I, T, hT, rfl⟩ := (mem_measurableCylinders S).mp hS
  obtain ⟨K, hKT, hKco, hKcl, hD⟩ := hT.exists_isCompact_isClosed_sdiff_lt
    (μ := P I) (measure_lt_top _ _).ne hε.ne'
  refine ⟨cylinder I K, cylinder_mem_closedCompactCylinders (X := fun _ : ι => ℝ) I K hKcl hKco, ?_, ?_⟩
  · exact preimage_mono hKT
  · rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder hP (hT.diff hKcl.measurableSet)]
    exact hD

private theorem geometric_content_budget {ε : ℝ≥0} (hε : 0 < ε) :
    (∑' i : ℕ, (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (i + 2)) < ε := by
  rw [ENNReal.tsum_mul_left]
  have he : (∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 2)) = 2⁻¹ := by
    simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [he]
  have heq : (ε : ℝ≥0∞) * 2⁻¹ = ((ε * (2⁻¹ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    norm_num
  rw [heq, ENNReal.coe_lt_coe]
  exact mul_lt_of_lt_one_right hε (by norm_num)

private theorem projectiveContent_exists_lt_of_iInter_eq_empty {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P)
    {S : ℕ → Set (ι → ℝ)} (hS : ∀ n, S n ∈ measurableCylinders (fun _ : ι => ℝ))
    (hAnti : Antitone S) (hEmpty : (⋂ n, S n) = ∅) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n, projectiveFamilyContent hP (S n) < ε := by
  let v (i : ℕ) : ℝ≥0∞ := ↑ε * (2⁻¹ : ℝ≥0∞) ^ (i + 2)
  have hv (i : ℕ) : 0 < v i := by
    unfold v
    exact ENNReal.mul_pos (by exact_mod_cast hε.ne')
      ((pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))
  choose K hK hKS hDiff using fun n => approx_compactCylinders hP (hS n) (hv n)
  have hEmptyK : (⋂ n, K n) = ∅ := by
    apply subset_empty_iff.mp
    rw [← hEmpty]
    exact iInter_mono hKS
  obtain ⟨n, hn⟩ := isCompactSystem_realClosedCompactCylinders ι K hK hEmptyK
  let D (i : ℕ) := S i \ K i
  have hD (i : ℕ) : D i ∈ measurableCylinders (fun _ : ι => ℝ) :=
    isSetRing_measurableCylinders.sdiff_mem (hS i)
      (mem_measurableCylinders_of_mem_closedCompactCylinders (hK i))
  have hU : (⋃ i ≤ n, D i) ∈ measurableCylinders (fun _ : ι => ℝ) := by
    rw [show (⋃ i ≤ n, D i) = ⋃ i ∈ Finset.range (n + 1), D i by
      simp only [Finset.mem_range, Nat.lt_succ_iff]]
    exact isSetRing_measurableCylinders.biUnion_mem _ (fun i _ => hD i)
  have hSub : S n ⊆ ⋃ i ≤ n, D i := by
    intro x hx
    by_contra hnU
    have hHit : x ∈ dissipate K n := mem_dissipate.mpr fun i hi => by
      by_contra hxi
      exact hnU (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hAnti hi hx, hxi⟩⟩)
    exact (Set.eq_empty_iff_forall_notMem.mp hn) x hHit
  refine ⟨n, ?_⟩
  calc
    _ ≤ projectiveFamilyContent hP (⋃ i ≤ n, D i) := projectiveFamilyContent_mono hP (hS n) hU hSub
    _ ≤ ∑ i ∈ Finset.range (n + 1), projectiveFamilyContent hP (D i) :=
      projectiveFamilyContent_iUnion_le hP hD n
    _ ≤ ∑ i ∈ Finset.range (n + 1), v i := Finset.sum_le_sum (fun i _ => (hDiff i).le)
    _ ≤ ∑' i, v i := ENNReal.sum_le_tsum _
    _ < ε := geometric_content_budget hε

private theorem projectiveContent_sigmaSubadditive {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  intro f hf hUnion
  let m := projectiveFamilyContent hP
  let U := ⋃ n, f n
  let V (n : ℕ) := ⋃ i ≤ n, f i
  let D (n : ℕ) := U \ V n
  have hV (n : ℕ) : V n ∈ measurableCylinders (fun _ : ι => ℝ) := by
    rw [show V n = ⋃ i ∈ Finset.range (n + 1), f i by simp [V]]
    exact isSetRing_measurableCylinders.biUnion_mem _ (fun i _ => hf i)
  have hD (n : ℕ) : D n ∈ measurableCylinders (fun _ : ι => ℝ) :=
    isSetRing_measurableCylinders.sdiff_mem hUnion (hV n)
  have hVSub (n : ℕ) : V n ⊆ U := by
    intro x hx
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hAnti : Antitone D := by
    intro j k hjk x hx
    refine ⟨hx.1, fun hVj => hx.2 ?_⟩
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hVj
    exact mem_iUnion₂.mpr ⟨i, hi.trans hjk, hix⟩
  have hEmpty : (⋂ n, D n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
    exact (mem_iInter.mp hx i).2 (mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := projectiveContent_exists_lt_of_iInter_eq_empty hP hD hAnti hEmpty hε
  change m U ≤ _
  have hUV : U = V n ∪ D n := by
    ext x
    constructor
    · intro hx
      by_cases hVx : x ∈ V n
      · exact Or.inl hVx
      · exact Or.inr ⟨hx, hVx⟩
    · exact fun hx => hx.elim (fun h => hVSub n h) (fun h => h.1)
  calc
    _ ≤ m (V n) + m (D n) := by
      rw [hUV]
      exact addContent_union_le isSetRing_measurableCylinders (hV n) (hD n)
    _ ≤ (∑ i ∈ Finset.range (n + 1), m (f i)) + ε :=
      add_le_add (projectiveFamilyContent_iUnion_le hP hf n) hn.le
    _ ≤ _ := add_le_add (ENNReal.sum_le_tsum _) le_rfl

/-- A compatible family of finite-dimensional probability laws on real
vectors extends to the cylinder sigma-algebra on the full real array. -/
theorem exists_realProjectiveLimit {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    ∃ μ : Measure (ι → ℝ), IsProjectiveLimit (α := fun _ : ι => ℝ) μ P := by
  let m := projectiveFamilyContent hP
  let hC := isSetSemiring_measurableCylinders (α := fun _ : ι => ℝ)
    (mα := fun _ => inferInstance)
  let hGen := (generateFrom_measurableCylinders (α := fun _ : ι => ℝ)).symm
  let hσ := projectiveContent_sigmaSubadditive hP
  refine ⟨m.measure hC hGen.le hσ, ?_⟩
  intro I
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict I) hs]
  change m.measure hC hGen.le hσ (cylinder I s) = _
  rw [m.measure_eq hC hGen hσ ((mem_measurableCylinders _).mpr ⟨I, s, hs, rfl⟩),
    projectiveFamilyContent_cylinder hP hs]

/-- The one-sided Gaussian projective family yields a measurable
coordinate process with the prescribed finite-dimensional Brownian laws. -/
theorem exists_preBrownianReal :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) => ω t) μ := by
  obtain ⟨μ, hμ⟩ := exists_realProjectiveLimit
    ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  refine ⟨μ, hμ.isProbabilityMeasure, ⟨fun I => ⟨(Finset.measurable_restrict I).aemeasurable, hμ I⟩⟩⟩

end SineBetaMom

end
