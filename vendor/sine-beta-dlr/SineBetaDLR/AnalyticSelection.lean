module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
namespace AnalyticSelection

private def cylinder {n : ℕ} (p : Fin n → ℕ) : Set (ℕ → ℕ) :=
  {w | ∀ i : Fin n, w i = p i}

private theorem cylinder_empty (p : Fin 0 → ℕ) : cylinder p = univ := by
  ext w
  simp [cylinder]

private theorem isOpen_cylinder {n : ℕ} (p : Fin n → ℕ) : IsOpen (cylinder p) := by
  have he : cylinder p = ⋂ i : Fin n, (fun w : ℕ → ℕ => w i) ⁻¹' {p i} := by
    ext w
    simp [cylinder]
  rw [he]
  exact isOpen_iInter_of_finite (fun _ =>
    (isOpen_discrete _).preimage (continuous_apply _))

private theorem cylinder_split {n : ℕ} (p : Fin n → ℕ) :
    cylinder p = ⋃ j : ℕ, cylinder (Fin.snoc p j) := by
  ext w
  simp only [mem_iUnion, cylinder, mem_ofPred_eq]
  constructor
  · intro hw
    refine ⟨w n, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using hw j
  · rintro ⟨j, hj⟩ i
    simpa using hj i.castSucc

private def walk (next : ∀ n, (Fin n → ℕ) → ℕ) : (n : ℕ) → Fin n → ℕ
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (walk next n) (next n (walk next n))

private def branch (next : ∀ n, (Fin n → ℕ) → ℕ) (i : ℕ) : ℕ :=
  next i (walk next i)

private theorem branch_mem_cylinder (next : ∀ n, (Fin n → ℕ) → ℕ) (n : ℕ) :
    branch next ∈ cylinder (walk next n) := by
  induction n with
  | zero => rw [cylinder_empty]; trivial
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [walk, branch]
    · simpa [walk] using ih j

private theorem tendsto_of_mem_cylinder {next : ∀ n, (Fin n → ℕ) → ℕ}
    {w : ℕ → ℕ → ℕ} (hw : ∀ n, w n ∈ cylinder (walk next n)) :
    Tendsto w atTop (𝓝 (branch next)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (branch_mem_cylinder next n ⟨i, hn⟩).trans (hw n ⟨i, hn⟩).symm

private theorem branch_eq_of_mem_closure {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (x : X)
    (next : ∀ n, (Fin n → ℕ) → ℕ)
    (hx : ∀ n, x ∈ closure (f '' cylinder (walk next n))) :
    f (branch next) = x := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hu, hv, huv⟩ := t2_separation hne
  have hex (n : ℕ) : ∃ w ∈ cylinder (walk next n), f w ∈ V := by
    obtain ⟨_, hv', ⟨w, hw, rfl⟩⟩ := mem_closure_iff.mp (hx n) V hV hv
    exact ⟨w, hw, hv'⟩
  choose w hw hVw using hex
  have ht := hf.continuousAt.tendsto.comp (tendsto_of_mem_cylinder hw)
  obtain ⟨n, hn⟩ := (ht.eventually (hU.mem_nhds hu)).exists
  exact Set.disjoint_left.mp huv hn (hVw n)

open scoped Classical in
/-- Continuous images of Baire space are measurable for the completion of a
finite measure. The countable hull construction is the Souslin operation. -/
theorem nullMeasurableSet_range {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) : NullMeasurableSet (range f) μ := by
  let A (n : ℕ) (p : Fin n → ℕ) := f '' cylinder p
  let H (n : ℕ) (p : Fin n → ℕ) := toMeasurable μ (A n p) ∩ closure (A n p)
  let D (n : ℕ) (p : Fin n → ℕ) := H n p \ ⋃ j : ℕ, H (n+1) (Fin.snoc p j)
  have hAH (n : ℕ) (p : Fin n → ℕ) : A n p ⊆ H n p :=
    subset_inter (subset_toMeasurable _ _) subset_closure
  have hHm (n : ℕ) (p : Fin n → ℕ) : MeasurableSet (H n p) :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hDm (n : ℕ) (p : Fin n → ℕ) : MeasurableSet (D n p) :=
    (hHm n p).diff (MeasurableSet.iUnion fun j => hHm (n+1) (Fin.snoc p j))
  have hDA (n : ℕ) (p : Fin n → ℕ) : A n p ∩ D n p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, _, hdx⟩
    have hx' : x ∈ ⋃ j : ℕ, A (n+1) (Fin.snoc p j) := by
      simpa only [A, ← image_iUnion, ← cylinder_split] using hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    exact hdx (mem_iUnion.mpr ⟨j, hAH _ _ hj⟩)
  have hD0 (n : ℕ) (p : Fin n → ℕ) : μ (D n p) = 0 := by
    have he : toMeasurable μ (A n p) ∩ D n p = D n p :=
      inter_eq_right.mpr (sdiff_subset.trans inter_subset_left)
    rw [← he, μ.measure_toMeasurable_inter (hDm n p) (measure_ne_top _ _), hDA, measure_empty]
  let N := ⋃ n : ℕ, ⋃ p : Fin n → ℕ, D n p
  have hN : μ N = 0 := measure_iUnion_null fun n => measure_iUnion_null (hD0 n)
  let p₀ : Fin 0 → ℕ := Fin.elim0
  have hroot : A 0 p₀ = range f := by
    change f '' cylinder p₀ = range f
    rw [cylinder_empty, image_univ]
  refine ⟨H 0 p₀, hHm 0 p₀, ?_⟩
  have hNae : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa using hN)
  filter_upwards [hNae] with x hx
  apply propext
  constructor
  · intro h
    exact hAH 0 p₀ (hroot.symm ▸ h)
  · intro hxr
    have hstep (n : ℕ) (p : Fin n → ℕ) (hp : x ∈ H n p) :
        ∃ j : ℕ, x ∈ H (n+1) (Fin.snoc p j) := by
      by_contra! h
      apply hx
      refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨p, hp, ?_⟩⟩
      exact fun hj => let ⟨j, hj⟩ := mem_iUnion.mp hj; h j hj
    let next (n : ℕ) (p : Fin n → ℕ) : ℕ :=
      if h : x ∈ H n p then (hstep n p h).choose else 0
    have hwalk (n : ℕ) : x ∈ H n (walk next n) := by
      induction n with
      | zero => exact hxr
      | succ n ih =>
        simp only [walk, next, dite_eq_left ih]
        exact (hstep n (walk next n) ih).choose_spec
    exact ⟨branch next, branch_eq_of_mem_closure hf x next (fun n => (hwalk n).2)⟩

theorem nullMeasurableSet_of_analytic {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  · exact nullMeasurableSet_range μ hf

/-- A Borel relation has an almost-everywhere measurable selector for a
finite measure, on the entire projection of the relation. The selector uses
the least extending node of a Baire-space parametrization. -/
theorem exists_aemeasurable_selection {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∃ g : X → Y, AEMeasurable g μ ∧ ∀ x ∈ Prod.fst '' S, (x, g x) ∈ S := by
  classical
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  have hs : AnalyticSet S := hS.analyticSet
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, he⟩
  · exact ⟨fun _ => Classical.choice inferInstance, aemeasurable_const, by simp⟩
  let A (n : ℕ) (p : Fin n → ℕ) := (Prod.fst ∘ f) '' cylinder p
  have hAm (n : ℕ) (p : Fin n → ℕ) : NullMeasurableSet (A n p) μ :=
    nullMeasurableSet_of_analytic μ ((isOpen_cylinder p).analyticSet_image (continuous_fst.comp hf))
  let P (n : ℕ) (p : Fin n → ℕ) (x : X) (j : ℕ) : Prop :=
    x ∈ A (n+1) (Fin.snoc p j) ∨ x ∉ A n p ∧ j = 0
  have hP (n : ℕ) (p : Fin n → ℕ) (x : X) : ∃ j, P n p x j := by
    by_cases hx : x ∈ A n p
    · have hx' : x ∈ ⋃ j : ℕ, A (n+1) (Fin.snoc p j) := by
        simpa only [A, ← image_iUnion, ← cylinder_split] using hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr ⟨hx, rfl⟩⟩
  let next (x : X) (n : ℕ) (p : Fin n → ℕ) : ℕ := Nat.find (hP n p x)
  have hnext (n : ℕ) (p : Fin n → ℕ) :
      NullMeasurable (fun x : X => next x n p) μ := by
    apply measurable_find (hP n p)
    intro j
    have heq : {x | P n p x j} =
        A (n+1) (Fin.snoc p j) ∪ ((A n p)ᶜ ∩ {x : X | j = 0}) := by
      ext x
      rfl
    rw [heq]
    exact (hAm _ _).union ((hAm _ _).compl.inter
      (MeasurableSet.nullMeasurableSet (μ := μ) (MeasurableSet.const _)))
  have hnextPair (n : ℕ) : Measurable (fun z : NullMeasurableSpace X μ × (Fin n → ℕ) =>
      next z.1 n z.2) :=
    measurable_from_prod_countable_left (hnext n)
  have hwalk (n : ℕ) : NullMeasurable (fun x : X => walk (next x) n) μ := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hn := (hnextPair n).comp (measurable_id.prodMk ih)
      have hs : Measurable (fun p : (Fin n → ℕ) × ℕ => (Fin.snoc p.1 p.2 : Fin (n+1) → ℕ)) :=
        measurable_of_countable _
      exact hs.comp (Measurable.prodMk ih hn)
  have hb : NullMeasurable (fun x : X => branch (next x)) μ := by
    apply measurable_pi_iff.mpr
    intro i
    exact (hnextPair i).comp (measurable_id.prodMk (hwalk i))
  have hg : NullMeasurable (fun x : X => (f (branch (next x))).2) μ :=
    (continuous_snd.comp hf).measurable.comp hb
  refine ⟨fun x => (f (branch (next x))).2, hg.aemeasurable, ?_⟩
  intro x hx
  have ha (n : ℕ) : x ∈ A n (walk (next x) n) := by
    induction n with
    | zero =>
      change x ∈ (Prod.fst ∘ f) '' cylinder (walk (next x) 0)
      rwa [cylinder_empty, image_univ, Set.range_comp, he]
    | succ n ih =>
      exact (Nat.find_spec (hP n (walk (next x) n) x)).resolve_right
        (fun hr => hr.1 ih)
  have hx' : (f (branch (next x))).1 = x :=
    branch_eq_of_mem_closure (continuous_fst.comp hf) x (next x) (fun n => subset_closure (ha n))
  rw [← he]
  exact ⟨branch (next x), Prod.ext hx' rfl⟩

/-- Measurable projections in standard Borel spaces are measurable for the
completion of every finite measure on the first coordinate. -/
theorem nullMeasurableSet_projection {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    NullMeasurableSet (Prod.fst '' S) μ := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  exact nullMeasurableSet_of_analytic μ
    (hS.analyticSet.image_of_continuous continuous_fst)

end AnalyticSelection
end SineBetaDLR

end
