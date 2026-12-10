module

public import CollisionNoncollision.Configuration
public import SineBetaDLR.ConfigurationVague
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! Vague compactness of closed families with uniformly bounded local counts.
The compact parametrisation retains all particle multiplicities. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Topology Function
open scoped Classical ENNReal BigOperators

noncomputable section

/-- Fixed-count configurations supported on a compact spatial set form a
compact set, including the empty configuration and repeated coordinates. -/
theorem isCompact_configuration_fibre {K : Set ℝ} (hK : IsCompact K)
    (hKm : MeasurableSet K) (n : ℕ) :
    IsCompact (SineBetaDLR.Configuration.fibre K n) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (SineBetaDLR.Configuration.fibre K n) :=
    Function.Surjective.compactSpace
      (SineBetaDLR.Configuration.continuous_fibreTuple K n)
      (SineBetaDLR.Configuration.surjective_fibreTuple hKm n)
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- A finite upper bound on the total number of particles preserves compactness. -/
theorem isCompact_configuration_fibres_le {K : Set ℝ} (hK : IsCompact K)
    (hKm : MeasurableSet K) (N : ℕ) :
    IsCompact (⋃ n ∈ Finset.range (N + 1), SineBetaDLR.Configuration.fibre K n) := by
  exact (Finset.finite_toSet _).isCompact_biUnion fun n _ => isCompact_configuration_fibre hK hKm n

private def compactShell (n : ℕ) : Set ℝ :=
  Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) \ Ioo (-(n : ℝ)) (n : ℝ)

private theorem isCompact_compactShell (n : ℕ) : IsCompact (compactShell n) :=
  isCompact_Icc.diff isOpen_Ioo

private def ShellFactor (N n : ℕ) :=
  Σ k : Fin (N + 1), Fin k.val → compactShell n

private instance shellFactorTopology (N n : ℕ) : TopologicalSpace (ShellFactor N n) :=
  inferInstanceAs (TopologicalSpace (Σ k : Fin (N + 1), Fin k.val → compactShell n))

private instance shellFactorCompact (N n : ℕ) : CompactSpace (ShellFactor N n) := by
  let : CompactSpace (compactShell n) := isCompact_iff_compactSpace.mp (isCompact_compactShell n)
  change CompactSpace (Σ k : Fin (N + 1), Fin k.val → compactShell n)
  infer_instance

private def shellConfiguration {N n : ℕ} (z : ShellFactor N n) : Configuration :=
  SineBetaDLR.Configuration.ofTuple (fun i => (z.2 i : ℝ))

private theorem continuous_shellConfiguration (N n : ℕ) :
    Continuous (@shellConfiguration N n) := by
  apply continuous_sigma
  intro k
  exact (SineBetaDLR.Configuration.continuous_ofTuple k.val).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

private theorem exists_nat_window_of_bounded {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ N : ℕ, B ⊆ window (N : ℝ) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, fun x hx => ?_⟩
  have hxR : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hR x hx
  exact abs_lt.mp (hxR.trans_lt hN)

private theorem shell_not_mem_window {N n : ℕ} (hN : N ≤ n)
    {x : ℝ} (hx : x ∈ compactShell n) : x ∉ window (N : ℝ) := by
  intro hxN
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hN
  exact hx.2 ⟨by linarith [hxN.1], by linarith [hxN.2]⟩

private theorem shellConfiguration_measure_eq_zero {M N n : ℕ}
    (z : ShellFactor M n) (hN : N ≤ n) {B : Set ℝ} (hB : B ⊆ window (N : ℝ)) :
    (shellConfiguration z).measure B = 0 := by
  change (∑ i, Measure.dirac (z.2 i : ℝ)) B = 0
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hnot : (z.2 i : ℝ) ∉ B := fun hx => shell_not_mem_window hN (z.2 i).property (hB hx)
  simp [Measure.dirac_apply, hnot]

private def shellSum (M : ℕ → ℕ) (z : ∀ n, ShellFactor (M n) n) : Configuration where
  measure := Measure.sum fun n => (shellConfiguration (z n)).measure
  naturalMass B hB hb := by
    obtain ⟨N, hN⟩ := exists_nat_window_of_bounded hb
    choose k hk using fun i : Fin N => (shellConfiguration (z i)).naturalMass B hB hb
    refine ⟨∑ i : Fin N, k i, ?_⟩
    rw [Measure.sum_apply _ hB,
      tsum_eq_sum (s := Finset.range N) (fun n hn =>
        shellConfiguration_measure_eq_zero (z n) (by simpa using hn) hN)]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hk, Nat.cast_sum]

private theorem shellConfiguration_integral_eq_zero {M N n : ℕ}
    (z : ShellFactor M n) (hN : N ≤ n) {f : ℝ → ℝ}
    (hf : support f ⊆ window (N : ℝ)) : ∫ x, f x ∂(shellConfiguration z).measure = 0 := by
  rw [shellConfiguration, SineBetaDLR.Configuration.integral_ofTuple]
  apply Finset.sum_eq_zero
  intro i _
  apply notMem_support.mp
  exact fun hx => shell_not_mem_window hN (z.2 i).property (hf hx)

private theorem integral_shellSum (M : ℕ → ℕ) (z : ∀ n, ShellFactor (M n) n)
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {N : ℕ} (hN : support f ⊆ window (N : ℝ)) :
    (∫ x, f x ∂(shellSum M z).measure) =
      ∑ n ∈ Finset.range N, ∫ x, f x ∂(shellConfiguration (z n)).measure := by
  have hi := hf.integrable_of_hasCompactSupport hc (μ := (shellSum M z).measure)
  change (∫ x, f x ∂Measure.sum (fun n => (shellConfiguration (z n)).measure)) = _
  rw [integral_sum_measure hi]
  exact tsum_eq_sum (fun n hn => shellConfiguration_integral_eq_zero (z n) (by simpa using hn) hN)

private theorem continuous_shellSum (M : ℕ → ℕ) : Continuous (shellSum M) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  obtain ⟨N, hN⟩ := exists_nat_window_of_bounded f.property.2.isBounded
  have hN' : support f.val ⊆ window (N : ℝ) := (subset_tsupport f.val).trans hN
  have he : (fun z => ∫ x, f.val x ∂(shellSum M z).measure) =
      fun z => ∑ n ∈ Finset.range N, ∫ x, f.val x ∂(shellConfiguration (z n)).measure := by
    funext z
    exact integral_shellSum M z f.val f.property.1 f.property.2 hN'
  change Continuous (fun z => ∫ x, f.val x ∂(shellSum M z).measure)
  rw [he]
  exact continuous_finsetSum _ fun n _ =>
    (SineBetaDLR.Configuration.continuous_integral_test f.val f.property.1 f.property.2).comp
      ((continuous_shellConfiguration (M n) n).comp (continuous_apply n))

private def splitBox (n : ℕ) : Set ℝ := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

private def splitShell (n : ℕ) : Set ℝ := disjointed splitBox n

private theorem measurableSet_splitShell (n : ℕ) : MeasurableSet (splitShell n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Icc) n

private theorem splitShell_subset_compactShell (n : ℕ) : splitShell n ⊆ compactShell n := by
  intro x hx
  rw [splitShell, disjointed_eq_inter_compl] at hx
  refine ⟨hx.1, ?_⟩
  intro hi
  cases n with
  | zero => simp at hi
  | succ n =>
    have hnot := mem_iInter.mp (mem_iInter.mp hx.2 n) (Nat.lt_succ_self n)
    apply hnot
    change x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hi
    exact ⟨hi.1.le, hi.2.le⟩

private theorem splitShell_subset_window (n : ℕ) : splitShell n ⊆ window ((n : ℝ) + 2) := by
  intro x hx
  have hb := (disjointed_subset splitBox n) hx
  change x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem iUnion_splitShell : (⋃ n, splitShell n) = (univ : Set ℝ) := by
  change (⋃ n, disjointed splitBox n) = (univ : Set ℝ)
  rw [iUnion_disjointed]
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change -((n : ℝ) + 1) ≤ x ∧ x ≤ (n : ℝ) + 1
  obtain ⟨hl, hu⟩ := abs_le.mp hn.le
  constructor <;> linarith

private theorem exists_shellFactor_of_count_bound (γ : Configuration) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, γ.count (window ((n : ℝ) + 2)) ≤ M n) (n : ℕ) :
    ∃ z : ShellFactor (M n) n,
      shellConfiguration z = γ.restrict (splitShell n) (measurableSet_splitShell n) := by
  have hT := measurableSet_splitShell n
  have hTS := splitShell_subset_compactShell n
  have hS := (isCompact_compactShell n).measurableSet
  have hb : Bornology.IsBounded (splitShell n) :=
    (isCompact_compactShell n).isBounded.subset hTS
  obtain ⟨k, hk⟩ := γ.naturalMass (splitShell n) hT hb
  have hkM : k ≤ M n := by
    have hm : (k : ℝ≥0∞) ≤ M n := by
      calc
        (k : ℝ≥0∞) = γ.measure (splitShell n) := hk.symm
        _ ≤ γ.measure (window ((n : ℝ) + 2)) := measure_mono (splitShell_subset_window n)
        _ = γ.count (window ((n : ℝ) + 2)) :=
          γ.measure_eq_count (measurableSet_window _) (Metric.isBounded_Ioo _ _)
        _ ≤ M n := by exact_mod_cast hM n
    exact_mod_cast hm
  have hf : γ.restrict (splitShell n) hT ∈ SineBetaDLR.Configuration.fibre (compactShell n) k := by
    constructor
    · change γ.measure.restrict (splitShell n) (compactShell n)ᶜ = 0
      rw [Measure.restrict_apply hS.compl]
      have he : (compactShell n)ᶜ ∩ splitShell n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hx.1 (hTS hx.2)
      rw [he, measure_empty]
    · change γ.measure.restrict (splitShell n) (compactShell n) = k
      rw [Measure.restrict_apply hS, inter_eq_right.mpr hTS]
      exact hk
  obtain ⟨x, hx⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre hS hf
  exact ⟨⟨⟨k, by omega⟩, x⟩, hx⟩

private theorem mem_range_shellSum_of_count_bound (γ : Configuration) (M : ℕ → ℕ)
    (hM : ∀ n : ℕ, γ.count (window ((n : ℝ) + 2)) ≤ M n) : γ ∈ range (shellSum M) := by
  choose z hz using exists_shellFactor_of_count_bound γ M hM
  refine ⟨z, SineBetaDLR.Configuration.ext_measure ?_⟩
  change Measure.sum (fun n => (shellConfiguration (z n)).measure) = γ.measure
  simp_rw [hz]
  change Measure.sum (fun n => γ.measure.restrict (splitShell n)) = γ.measure
  have hdis : Pairwise (fun n m => Disjoint (splitShell n) (splitShell m)) :=
    disjoint_disjointed splitBox
  rw [← Measure.restrict_iUnion hdis measurableSet_splitShell,
    iUnion_splitShell, Measure.restrict_univ]

/-- A vaguely closed family is compact when every centred bounded interval
has a uniform finite particle-count bound. No simplicity assumption is made. -/
theorem isCompact_of_isClosed_of_uniform_local_count_bound {A : Set Configuration}
    (hA : IsClosed A)
    (hbound : ∀ n : ℕ, ∃ N : ℕ, ∀ γ ∈ A, γ.count (window ((n : ℝ) + 2)) ≤ N) :
    IsCompact A := by
  choose M hM using hbound
  have hcomp : IsCompact (range (shellSum M)) := isCompact_range (continuous_shellSum M)
  apply hcomp.of_isClosed_subset hA
  intro γ hγ
  exact mem_range_shellSum_of_count_bound γ M (fun n => hM n γ hγ)

/-- The same criterion with bounds stated on every positive-radius window. -/
theorem isCompact_of_isClosed_of_bounded_window_counts {A : Set Configuration}
    (hA : IsClosed A)
    (hbound : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ γ ∈ A, γ.count (window r) ≤ N) :
    IsCompact A := by
  apply isCompact_of_isClosed_of_uniform_local_count_bound hA
  intro n
  exact hbound ((n : ℝ) + 2) (by positivity)

end
end CollisionNoncollision

end
