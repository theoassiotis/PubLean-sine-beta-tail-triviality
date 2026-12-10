module

public import CollisionNoncollision.FormSemigroup
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.SymmDiff

/-! Continuity and order of the form semigroup on indicators. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

noncomputable section

/-- The L² class of the real indicator of a measurable configuration set. -/
def configurationIndicator (μ : Law) {A : Set Configuration} (hA : MeasurableSet A) :
    ConfigurationL2 μ := indicatorConstLp 2 hA (measure_ne_top (μ : Measure Configuration) A) 1

theorem configurationIndicator_coeFn (μ : Law) {A : Set Configuration} (hA : MeasurableSet A) :
    (configurationIndicator μ hA : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)]
      A.indicator (fun _ => 1) := indicatorConstLp_coeFn ..

theorem configurationIndicator_congr (μ : Law) {A B : Set Configuration} (h : A = B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    configurationIndicator μ hA = configurationIndicator μ hB := by subst B; rfl

theorem configurationIndicator_empty (μ : Law) :
    configurationIndicator μ MeasurableSet.empty = 0 := indicatorConstLp_empty ..

theorem configurationIndicator_univ (μ : Law) :
    configurationIndicator μ MeasurableSet.univ = constantL2 μ 1 := by
  apply Lp.ext
  filter_upwards [configurationIndicator_coeFn μ MeasurableSet.univ,
    (memLp_const (μ := (μ : Measure Configuration)) (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp] with θ h₁ h₂
  have ht : configurationIndicator μ MeasurableSet.univ θ = 1 := by simpa using h₁
  exact ht.trans h₂.symm

theorem configurationIndicator_disjoint_union (μ : Law) {A B : Set Configuration}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    configurationIndicator μ (hA.union hB) = configurationIndicator μ hA + configurationIndicator μ hB :=
  indicatorConstLp_disjoint_union hA hB (measure_ne_top _ _) (measure_ne_top _ _) hd 1

theorem configurationIndicator_compl (μ : Law) {A : Set Configuration} (hA : MeasurableSet A) :
    configurationIndicator μ hA.compl = constantL2 μ 1 - configurationIndicator μ hA := by
  rw [eq_sub_iff_add_eq, add_comm, ← configurationIndicator_disjoint_union μ hA hA.compl disjoint_compl_right]
  exact (configurationIndicator_congr μ (union_compl_self A) _ MeasurableSet.univ).trans
    (configurationIndicator_univ μ)

theorem configurationIndicator_mem_Icc (μ : Law) {A : Set Configuration} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration), configurationIndicator μ hA θ ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [configurationIndicator_coeFn μ hA] with θ hθ
  rw [hθ]
  by_cases hh : θ ∈ A <;> simp [hh]

theorem ae_formSemigroup_configurationIndicator_mem_Icc {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : Set Configuration} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration), formSemigroup μ t (configurationIndicator μ hA) θ ∈ Icc (0 : ℝ) 1 :=
  ae_formSemigroup_mem_Icc hcl t _ (configurationIndicator_mem_Icc μ hA)

theorem ae_formSemigroup_configurationIndicator_le {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A B : Set Configuration} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      formSemigroup μ t (configurationIndicator μ hA) θ ≤ formSemigroup μ t (configurationIndicator μ hB) θ := by
  have hu : A ∪ (B \ A) = B := union_sdiff_cancel hAB
  have he : configurationIndicator μ hB =
      configurationIndicator μ hA + configurationIndicator μ (hB.diff hA) := by
    exact (configurationIndicator_congr μ hu.symm hB _).trans
      (configurationIndicator_disjoint_union μ hA (hB.diff hA) disjoint_sdiff_right)
  rw [he, map_add]
  filter_upwards [Lp.coeFn_add
    (formSemigroup μ t (configurationIndicator μ hA)) (formSemigroup μ t (configurationIndicator μ (hB.diff hA))),
    ae_formSemigroup_configurationIndicator_mem_Icc hcl t (hB.diff hA)] with θ hθ hθ'
  rw [hθ, Pi.add_apply]
  exact le_add_of_nonneg_right hθ'.1

theorem tendsto_configurationIndicator_iUnion (μ : Law) {A : ℕ → Set Configuration}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Tendsto (fun n => configurationIndicator μ (hA n)) atTop
      (𝓝 (configurationIndicator μ (.iUnion hA))) := by
  apply tendsto_indicatorConstLp_set (by decide : (2 : ℝ≥0∞) ≠ ⊤)
  let B := ⋃ j, A j
  have he (n : ℕ) : A n ∆ B = B \ A n := symmDiff_of_le (subset_iUnion A n)
  change Tendsto (fun n => (μ : Measure Configuration) (A n ∆ B)) atTop (𝓝 0)
  simp_rw [he]
  have hInt : (⋂ n, B \ A n) = ∅ := by
    ext θ
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp (h 0).1
    exact (h n).2 hn
  have h := tendsto_measure_iInter_atTop (μ := (μ : Measure Configuration))
    (fun n => ((MeasurableSet.iUnion hA).diff (hA n)).nullMeasurableSet)
    (fun i j hij => sdiff_subset_sdiff_right (hmono hij))
    ⟨0, measure_ne_top _ _⟩
  rw [hInt, measure_empty] at h
  exact h

theorem tendsto_configurationIndicator_iInter (μ : Law) {A : ℕ → Set Configuration}
    (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) :
    Tendsto (fun n => configurationIndicator μ (hA n)) atTop
      (𝓝 (configurationIndicator μ (.iInter hA))) := by
  apply tendsto_indicatorConstLp_set (by decide : (2 : ℝ≥0∞) ≠ ⊤)
  let B := ⋂ j, A j
  have he (n : ℕ) : A n ∆ B = A n \ B := symmDiff_of_ge (iInter_subset A n)
  change Tendsto (fun n => (μ : Measure Configuration) (A n ∆ B)) atTop (𝓝 0)
  simp_rw [he]
  have hInt : (⋂ n, A n \ B) = ∅ := by
    ext θ
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro h
    exact (h 0).2 (mem_iInter.mpr fun n => (h n).1)
  have h := tendsto_measure_iInter_atTop (μ := (μ : Measure Configuration))
    (fun n => ((hA n).diff (MeasurableSet.iInter hA)).nullMeasurableSet)
    (fun i j hij => sdiff_subset_sdiff_left (hanti hij))
    ⟨0, measure_ne_top _ _⟩
  rw [hInt, measure_empty] at h
  exact h

private theorem ae_tendsto_of_monotone_L2_limit {μ : Law} {u : ℕ → ConfigurationL2 μ}
    {v : ConfigurationL2 μ} (hlim : Tendsto u atTop (𝓝 v))
    (hmono : ∀ᵐ θ ∂(μ : Measure Configuration), Monotone (fun n => u n θ))
    (hbound : ∀ᵐ θ ∂(μ : Measure Configuration), BddAbove (range (fun n => u n θ))) :
    ∀ᵐ θ ∂(μ : Measure Configuration), Tendsto (fun n => u n θ) atTop (𝓝 (v θ)) := by
  obtain ⟨ns, hns, hp⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hmono, hbound, hp] with θ hm hb hθ
  have h := tendsto_atTop_ciSup hm hb
  have he := tendsto_nhds_unique (h.comp hns.tendsto_atTop) hθ
  rwa [he] at h

private theorem ae_tendsto_of_antitone_L2_limit {μ : Law} {u : ℕ → ConfigurationL2 μ}
    {v : ConfigurationL2 μ} (hlim : Tendsto u atTop (𝓝 v))
    (hmono : ∀ᵐ θ ∂(μ : Measure Configuration), Antitone (fun n => u n θ))
    (hbound : ∀ᵐ θ ∂(μ : Measure Configuration), BddBelow (range (fun n => u n θ))) :
    ∀ᵐ θ ∂(μ : Measure Configuration), Tendsto (fun n => u n θ) atTop (𝓝 (v θ)) := by
  obtain ⟨ns, hns, hp⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hmono, hbound, hp] with θ hm hb hθ
  have h := tendsto_atTop_ciInf hm hb
  have he := tendsto_nhds_unique (h.comp hns.tendsto_atTop) hθ
  rwa [he] at h

theorem ae_tendsto_formSemigroup_configurationIndicator_iUnion {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : ℕ → Set Configuration} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n => formSemigroup μ t (configurationIndicator μ (hA n)) θ) atTop
        (𝓝 (formSemigroup μ t (configurationIndicator μ (.iUnion hA)) θ)) := by
  apply ae_tendsto_of_monotone_L2_limit
    (((formSemigroup μ t).continuous.tendsto _).comp (tendsto_configurationIndicator_iUnion μ hA hmono))
  · exact ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun m =>
      (ae_all_iff (ι := (n ≤ m))).mpr fun hnm =>
        ae_formSemigroup_configurationIndicator_le hcl t (hA n) (hA m) (hmono hnm)))
  · filter_upwards [ae_all_iff.mpr (fun n => ae_formSemigroup_configurationIndicator_mem_Icc hcl t (hA n))]
      with θ hθ
    exact ⟨1, by rintro _ ⟨n, rfl⟩; exact (hθ n).2⟩

theorem ae_tendsto_formSemigroup_configurationIndicator_iInter {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : ℕ → Set Configuration} (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n => formSemigroup μ t (configurationIndicator μ (hA n)) θ) atTop
        (𝓝 (formSemigroup μ t (configurationIndicator μ (.iInter hA)) θ)) := by
  apply ae_tendsto_of_antitone_L2_limit
    (((formSemigroup μ t).continuous.tendsto _).comp (tendsto_configurationIndicator_iInter μ hA hanti))
  · exact ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun m =>
      (ae_all_iff (ι := (n ≤ m))).mpr fun hnm =>
        ae_formSemigroup_configurationIndicator_le hcl t (hA m) (hA n) (hanti hnm)))
  · filter_upwards [ae_all_iff.mpr (fun n => ae_formSemigroup_configurationIndicator_mem_Icc hcl t (hA n))]
      with θ hθ
    exact ⟨0, by rintro _ ⟨n, rfl⟩; exact (hθ n).1⟩

end

end CollisionNoncollision

end
