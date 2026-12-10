module

public import SineBetaDLR.SortedConfiguration
public import SineBetaDLR.CyclicGapWrapping
public import SineBetaDLR.CyclicGapSymmetrization
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The positive gap simplex of circumference `n`, including the singleton sector. -/
def positiveGapSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = (n : ℝ)}

theorem measurableSet_positiveGapSimplex (n : ℕ) : MeasurableSet (positiveGapSimplex n) := by
  change MeasurableSet {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i = (n : ℝ)}
  simp only [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)) measurable_const

/-- The forward cyclic spacings of a real tuple in a period of circumference `n`. -/
def tupleCyclicGaps {n : ℕ} [NeZero n] (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => u (i + 1) - u i + if i + 1 = 0 then (n : ℝ) else 0

theorem measurable_tupleCyclicGaps {n : ℕ} [NeZero n] :
    Measurable (@tupleCyclicGaps n _) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)).add_const _

theorem tupleCyclicGaps_sum {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    ∑ i, tupleCyclicGaps u i = (n : ℝ) := by
  have he : ∑ i : Fin n, u (i + 1) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight 1) u
  simp only [tupleCyclicGaps, Finset.sum_add_distrib, Finset.sum_sub_distrib, he, sub_self,
    zero_add]
  have hiff (i : Fin n) : i + 1 = 0 ↔ i = -1 := by constructor <;> intro h <;> grind
  simp_rw [hiff]
  simp

theorem tupleCyclicGaps_pos {n : ℕ} [NeZero n] (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ioo (0 : ℝ) n) (i : Fin n) :
    0 < tupleCyclicGaps u i := by
  by_cases hi : i + 1 = 0
  · simp only [tupleCyclicGaps, hi, ite_true]
    linarith [(hbox 0).1, (hbox i).2]
  · have hlt : i < i + 1 := by
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      by_cases h : i.val + 1 < n
      · have hv := Fin.val_add_one_of_lt' h
        change i.val < (i + 1).val
        omega
      · have hv : i.val + 1 = n := by omega
        have hz : i + 1 = 0 := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
          rw [Nat.add_mod_mod, hv, Nat.mod_self]
        exact (hi hz).elim
    simp only [tupleCyclicGaps, ite_eq_right hi, add_zero]
    exact sub_pos.mpr (hu hlt)

theorem tupleCyclicGaps_mem_simplex {n : ℕ} [NeZero n] (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ioo (0 : ℝ) n) :
    tupleCyclicGaps u ∈ positiveGapSimplex n :=
  ⟨tupleCyclicGaps_pos u hu hbox, tupleCyclicGaps_sum u⟩

/-- The Borel sector admitting the unique ordering used in Section 8.1. -/
def simplePeriodSector (n : ℕ) : Set Configuration :=
  {γ | γ ∈ Configuration.Inside (Ioo (0 : ℝ) n) ∧
    γ.measure (Ioo (0 : ℝ) n) = n ∧ γ.Simple}

theorem measurableSet_simplePeriodSector (n : ℕ) : MeasurableSet (simplePeriodSector n) := by
  simp only [simplePeriodSector, ofPred_and]
  exact (Configuration.measurableSet_inside measurableSet_Ioo).inter
    ((measurableSet_eq_fun (Configuration.measurable_apply measurableSet_Ioo) measurable_const).inter
      Configuration.measurableSet_simple)

/-- The paper's zero-based rooted gap vector, for a counted uniform root rank. -/
def rootedCyclicGaps {n : ℕ} [NeZero n] (γ : Configuration) (J : Fin n) : Fin n → ℝ :=
  if γ ∈ simplePeriodSector n then
    cyclicGapRotate J (tupleCyclicGaps (sortedCoordinates n γ)) else fun _ => 1

theorem measurable_rootedCyclicGaps {n : ℕ} [NeZero n] :
    Measurable (fun p : Configuration × Fin n => rootedCyclicGaps p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro J
  exact Measurable.ite (measurableSet_simplePeriodSector n)
    ((measurable_cyclicGapRotate J).comp
      (measurable_tupleCyclicGaps.comp (measurable_sortedCoordinates n))) measurable_const

theorem positiveGapSimplex_rotate {n : ℕ} [NeZero n] (J : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ positiveGapSimplex n) : cyclicGapRotate J x ∈ positiveGapSimplex n := by
  refine ⟨fun i => hx.1 _, ?_⟩
  exact (Equiv.sum_comp (Equiv.addRight J) x).trans hx.2

theorem rootedCyclicGaps_mem_simplex {n : ℕ} [NeZero n] (γ : Configuration)
    (hi : γ ∈ Configuration.Inside (Ioo (0 : ℝ) n))
    (hn : γ.measure (Ioo (0 : ℝ) n) = n) (hγ : γ.Simple) (J : Fin n) :
    rootedCyclicGaps γ J ∈ positiveGapSimplex n := by
  rw [rootedCyclicGaps, ite_eq_left (show γ ∈ simplePeriodSector n from ⟨hi, hn, hγ⟩)]
  apply positiveGapSimplex_rotate
  apply tupleCyclicGaps_mem_simplex _ (strictMono_sortedCoordinates n γ)
  exact fun i => sortedCoordinates_mem γ measurableSet_Ioo hi hn hγ i

/-- The source's constant extension gives positive-simplex support everywhere. -/
theorem rootedCyclicGaps_mem_simplex_all {n : ℕ} [NeZero n]
    (γ : Configuration) (J : Fin n) : rootedCyclicGaps γ J ∈ positiveGapSimplex n := by
  by_cases hγ : γ ∈ simplePeriodSector n
  · exact rootedCyclicGaps_mem_simplex γ hγ.1 hγ.2.1 hγ.2.2 J
  · simp [rootedCyclicGaps, hγ, positiveGapSimplex]

@[simp] theorem rootedCyclicGaps_one (γ : Configuration) (J : Fin 1) :
    rootedCyclicGaps γ J = fun _ => 1 := by
  by_cases hγ : γ ∈ simplePeriodSector 1
  · simp only [rootedCyclicGaps, ite_eq_left hγ]
    rw [show J = 0 from Subsingleton.elim _ _, cyclicGapRotate_zero]
    ext i
    simp [tupleCyclicGaps, Subsingleton.elim i 0]
  · simp only [rootedCyclicGaps, ite_eq_right hγ]

/-- Finite forward partial sums, with the root at the empty sum. -/
def gapPartialSum {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, x (Fin.ofNat n j)

@[simp] theorem gapPartialSum_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    gapPartialSum x 0 = 0 := by simp [gapPartialSum]

theorem gapPartialSum_succ {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : ℕ) :
    gapPartialSum x (k + 1) = gapPartialSum x k + x (Fin.ofNat n k) := by
  simp [gapPartialSum, Finset.sum_range_succ]

theorem measurable_gapPartialSum {n : ℕ} [NeZero n] (k : ℕ) :
    Measurable (fun x : Fin n → ℝ => gapPartialSum x k) :=
  Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply (Fin.ofNat n j))

/-- Equation (81), realised by lifting one period of its partial sums and
removing the occurrence at zero. Other periodic copies of the root remain. -/
def periodicGapRoot (n : ℕ) [NeZero n] (x : Fin n → ℝ) : Configuration :=
  Configuration.reducedRoot
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
      (fun i : Fin n => gapPartialSum x i.val), 0)

theorem measurable_periodicGapRoot (n : ℕ) [NeZero n] : Measurable (periodicGapRoot n) :=
  Configuration.measurable_reducedRoot.comp
    (((measurable_periodicOfTuple n _ _).comp
      (Measurable.of_eval fun i => measurable_gapPartialSum i.val)).prodMk measurable_const)

private theorem tupleCyclicGaps_mod {n : ℕ} [NeZero n] (u : Fin n → ℝ) (i : Fin n) :
    (tupleCyclicGaps u i : AddCircle (n : ℝ)) =
      (u (i + 1) : AddCircle (n : ℝ)) - (u i : AddCircle (n : ℝ)) := by
  rw [tupleCyclicGaps, AddCircle.coe_add, AddCircle.coe_sub]
  split_ifs <;> simp [AddCircle.coe_period]

/-- Partial sums telescope modulo one period, for every choice of root. -/
theorem gapPartialSum_rotated_tuple_mod {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (J : Fin n) (k : ℕ) :
    (gapPartialSum (cyclicGapRotate J (tupleCyclicGaps u)) k : AddCircle (n : ℝ)) =
      (u ((Fin.ofNat n k) + J) : AddCircle (n : ℝ)) - (u J : AddCircle (n : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gapPartialSum_succ, AddCircle.coe_add, ih]
    change (u ((Fin.ofNat n k) + J) : AddCircle (n : ℝ)) - (u J : AddCircle (n : ℝ)) +
      (tupleCyclicGaps u ((Fin.ofNat n k) + J) : AddCircle (n : ℝ)) = _
    rw [tupleCyclicGaps_mod]
    have hk : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [hk, add_right_comm (Fin.ofNat n k) 1 J]
    abel

/-- The lifted partial-sum tuple is the original periodic tuple recentered at
its selected rank. The proof uses equality modulo the circumference. -/
theorem periodicOfTuple_gapPartialSum_rotate {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (J : Fin n) :
    periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
        (fun i : Fin n => gapPartialSum (cyclicGapRotate J (tupleCyclicGaps u)) i.val) =
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u).translate
        (u J) := by
  rw [periodicOfTuple_translate]
  apply Configuration.ext_measure
  change (∑ i : Fin n, (latticeConfiguration _ _ _).measure) =
    ∑ i : Fin n, (latticeConfiguration _ _ _).measure
  calc
    _ = ∑ i : Fin n,
        (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
          (u (i + J) - u J)).measure := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg Configuration.measure
      apply latticeConfiguration_eq_of_quotient_eq
      rw [gapPartialSum_rotated_tuple_mod, AddCircle.coe_sub]
      simp
    _ = _ := Equiv.sum_comp (Equiv.addRight J)
      (fun i : Fin n => (latticeConfiguration (n : ℝ)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) (u i - u J)).measure)

theorem periodicOfTuple_root_atom {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (J : Fin n) :
    1 ≤ (periodicOfTuple (n : ℝ)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u).measure {u J} := by
  have hlat : 1 ≤ (latticeConfiguration (n : ℝ)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) (u J)).measure {u J} := by
    change 1 ≤ (Measure.count : Measure ℤ).map (fun q : ℤ => u J + (q : ℝ) * n) {u J}
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hsub : ({0} : Set ℤ) ⊆ (fun q : ℤ => u J + (q : ℝ) * n) ⁻¹' {u J} := by
      intro q hq
      have hq0 : q = 0 := hq
      subst q
      simp
    simpa using (measure_mono hsub : (Measure.count : Measure ℤ) {0} ≤ _)
  change 1 ≤ (∑ i, (latticeConfiguration (n : ℝ)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) (u i)).measure) {u J}
  rw [Measure.finsetSum_apply]
  exact hlat.trans (Finset.single_le_sum
    (f := fun i : Fin n => (latticeConfiguration (n : ℝ)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) (u i)).measure {u J})
    (fun _ _ => bot_le) (Finset.mem_univ J))

/-- Gap reconstruction is the actual reduced periodic root of the tuple. -/
theorem periodicGapRoot_rotated_tupleCyclicGaps {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (J : Fin n) :
    periodicGapRoot n (cyclicGapRotate J (tupleCyclicGaps u)) =
      Configuration.reducedRoot
        (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u,
          u J) := by
  rw [periodicGapRoot, periodicOfTuple_gapPartialSum_rotate]
  simpa only [sub_self] using Configuration.reducedRoot_translate_of_atom
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u)
      (u J) (periodicOfTuple_root_atom u J)

/-- Equation (81) applied to extracted gaps recovers the reduced periodic root
of the original configuration's actual sorted tuple. -/
theorem periodicGapRoot_rootedCyclicGaps {n : ℕ} [NeZero n]
    (γ : Configuration) (hγ : γ ∈ simplePeriodSector n) (J : Fin n) :
    periodicGapRoot n (rootedCyclicGaps γ J) =
      Configuration.reducedRoot
        (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
          (sortedCoordinates n γ), sortedCoordinates n γ J) := by
  rw [rootedCyclicGaps, ite_eq_left hγ]
  exact periodicGapRoot_rotated_tupleCyclicGaps _ J

/-- The lifted partial-sum tuple always has its rank-zero occurrence at zero. -/
theorem periodicGapRoot_measure_add_dirac (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    (periodicGapRoot n x).measure + Measure.dirac 0 =
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
        (fun i : Fin n => gapPartialSum x i.val)).measure := by
  have hroot := periodicOfTuple_root_atom (fun i : Fin n => gapPartialSum x i.val) 0
  simp only [Fin.val_zero, gapPartialSum_zero] at hroot
  have h := Configuration.eraseAtom_measure_add_dirac
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
      (fun i : Fin n => gapPartialSum x i.val)) hroot
  have ht (γ : Configuration) : γ.translate 0 = γ := by
    apply Configuration.ext_measure
    change γ.measure.map (fun y : ℝ => y - 0) = γ.measure
    simp only [sub_zero]
    exact Measure.map_id
  change (((periodicOfTuple (n : ℝ) _
    (fun i : Fin n => gapPartialSum x i.val)).eraseAtom 0).translate 0).measure +
      Measure.dirac 0 = _
  rw [ht]
  exact h

                                                                            
                                            
theorem latticeConfiguration_restrict_two_periods (p : ℝ) (hp : 0 < p)
    (s R : ℝ) (hs : s ∈ Ico 0 p) (hRp : R < p) :
    (latticeConfiguration p hp s).measure.restrict (Icc (-R) R) =
      (Measure.dirac s + Measure.dirac (s - p)).restrict (Icc (-R) R) := by
  have hq (q : ℤ) (hq : s + (q : ℝ) * p ∈ Icc (-R) R) : q = 0 ∨ q = -1 := by
    by_contra h
    have hlo : q ≤ -2 ∨ 1 ≤ q := by omega
    rcases hlo with hlo | hhi
    · have hR : (q : ℝ) ≤ -2 := by exact_mod_cast hlo
      have hm := mul_le_mul_of_nonneg_right hR hp.le
      linarith [hq.1, hs.2]
    · have hR : (1 : ℝ) ≤ q := by exact_mod_cast hhi
      have hm := mul_le_mul_of_nonneg_right hR hp.le
      linarith [hq.2, hs.1]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.add_apply]
  change (Measure.count : Measure ℤ).map (fun q : ℤ => s + (q : ℝ) * p)
    (A ∩ Icc (-R) R) = _
  rw [Measure.map_apply (measurable_of_countable _) (hA.inter measurableSet_Icc)]
  have he : (fun q : ℤ => s + (q : ℝ) * p) ⁻¹' (A ∩ Icc (-R) R) =
      (↑(({0, -1} : Finset ℤ).filter fun q : ℤ => s + (q : ℝ) * p ∈ A ∩ Icc (-R) R) : Set ℤ) := by
    ext q
    simp only [mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨hq q h.2, h⟩, fun h => h.2⟩
  rw [he, Measure.count_apply_finset]
  by_cases h0 : s ∈ A ∩ Icc (-R) R <;> by_cases hm : s - p ∈ A ∩ Icc (-R) R <;>
    simp only [Finset.filter_insert, Finset.filter_singleton, Int.cast_zero, zero_mul, add_zero,
      Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
      Measure.dirac_apply' _ (hA.inter measurableSet_Icc),
      indicator_apply, h0, hm, ite_true, ite_false] <;> norm_num

/-- The periodised tuple restricted to a window shorter than its period is a
finite sum of the two adjacent-period representatives. -/
theorem periodicOfTuple_restrict_two_periods {n : ℕ} (p : ℝ) (hp : 0 < p)
    (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Ico 0 p) (R : ℝ) (hRp : R < p) :
    (periodicOfTuple p hp u).measure.restrict (Icc (-R) R) =
      (∑ i, (Measure.dirac (u i) + Measure.dirac (u i - p))).restrict (Icc (-R) R) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    periodicOfTuple, Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun μ : Measure ℝ => μ A)
    (latticeConfiguration_restrict_two_periods p hp (u i) R (hu i) hRp)
  simpa only [Measure.restrict_apply hA] using h

/-- Compactly supported continuous tests of the reduced gap root are the
finite two-period sum with the selected occurrence at zero deleted. -/
theorem integral_periodicGapRoot_two_periods (n : ℕ) [NeZero n]
    (x : Fin n → ℝ) (hbox : ∀ i : Fin n, gapPartialSum x i.val ∈ Ico (0 : ℝ) n)
    (R : ℝ) (hRn : R < n) (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : Function.support f ⊆ Icc (-R) R) :
    (∫ t, f t ∂(periodicGapRoot n x).measure) =
      (∑ i : Fin n, (f (gapPartialSum x i.val) + f (gapPartialSum x i.val - n))) - f 0 := by
  have hfi (γ : Configuration) : Integrable f γ.measure :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp
      hf.continuousOn.integrableOn_Icc
  have hrestrict (μ : Measure ℝ) : (∫ t in Icc (-R) R, f t ∂μ) = ∫ t, f t ∂μ := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : t ∈ Icc (-R) R
    · simp [ht]
    · have hz : f t = 0 := Function.notMem_support.mp (fun h => ht (hsupp h))
      simp [ht, hz]
  have hmain : (∫ t, f t ∂(periodicGapRoot n x).measure) + f 0 =
      ∑ i : Fin n, (f (gapPartialSum x i.val) + f (gapPartialSum x i.val - n)) := by
    calc
      _ = ∫ t, f t ∂(periodicOfTuple (n : ℝ)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
            (fun i : Fin n => gapPartialSum x i.val)).measure := by
        rw [← periodicGapRoot_measure_add_dirac,
          integral_add_measure (hfi _) (integrable_dirac (by finiteness))]
        simp
      _ = ∫ t in Icc (-R) R, f t ∂(periodicOfTuple (n : ℝ)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
            (fun i : Fin n => gapPartialSum x i.val)).measure := (hrestrict _).symm
      _ = ∫ t in Icc (-R) R, f t ∂(∑ i : Fin n,
          (Measure.dirac (gapPartialSum x i.val) + Measure.dirac (gapPartialSum x i.val - n))) := by
        rw [periodicOfTuple_restrict_two_periods _ _ _ hbox R hRn]
      _ = ∫ t, f t ∂(∑ i : Fin n,
          (Measure.dirac (gapPartialSum x i.val) + Measure.dirac (gapPartialSum x i.val - n))) := hrestrict _
      _ = _ := by
        rw [integral_finsetSum_measure]
        · apply Finset.sum_congr rfl
          intro i _
          rw [integral_add_measure (integrable_dirac (by finiteness))
            (integrable_dirac (by finiteness))]
          simp
        · intro i _
          exact (integrable_dirac (by finiteness)).add_measure
            (integrable_dirac (by finiteness))
  linarith

/-- Sampling one uniform rank and extracting its forward cyclic spacings. -/
def rootedCyclicGapKernel (n : ℕ) [NeZero n] : Kernel Configuration (Fin n → ℝ) :=
  ((Kernel.id ×ₖ Kernel.const Configuration (uniformRootRankMeasure n)).map
    (fun p : Configuration × Fin n => rootedCyclicGaps p.1 p.2))

instance rootedCyclicGapKernel_isMarkov (n : ℕ) [NeZero n] :
    IsMarkovKernel (rootedCyclicGapKernel n) := by
  let := uniformRootRankMeasure_probability (Nat.pos_of_ne_zero (NeZero.ne n))
  exact Kernel.IsMarkovKernel.map _ measurable_rootedCyclicGaps

/-- Conditional on the configuration, the root rank is exactly uniform. -/
theorem rootedCyclicGapKernel_apply (n : ℕ) [NeZero n] (γ : Configuration) :
    rootedCyclicGapKernel n γ =
      (uniformRootRankMeasure n).map (rootedCyclicGaps γ) := by
  ext A hA
  rw [rootedCyclicGapKernel, Kernel.map_apply' _ measurable_rootedCyclicGaps _ hA,
    Kernel.id_prod_apply' _ _ (hA.preimage measurable_rootedCyclicGaps),
    Kernel.const_apply,
    Measure.map_apply (measurable_of_countable _) hA]
  rfl

/-- The counted-root law is the normalized sum over all root ranks. -/
theorem rootedCyclicGapKernel_eq_sum (n : ℕ) [NeZero n] (γ : Configuration) :
    rootedCyclicGapKernel n γ =
      (n : ℝ≥0∞)⁻¹ • ∑ J : Fin n, Measure.dirac (rootedCyclicGaps γ J) := by
  rw [rootedCyclicGapKernel_apply, uniformRootRankMeasure,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.count, Measure.sum_fintype,
    Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  simp only [Measure.map_dirac' (measurable_of_countable _)]

/-- Uniform rooting makes the conditional gap law cyclically invariant. -/
theorem rootedCyclicGapKernel_invariant (n : ℕ) [NeZero n]
    (γ : Configuration) (k : Fin n) :
    (rootedCyclicGapKernel n γ).map (cyclicGapRotate k) = rootedCyclicGapKernel n γ := by
  rw [rootedCyclicGapKernel_eq_sum,
    Measure.map_smul _ (measurable_cyclicGapRotate k).aemeasurable,
    Measure.map_finset_sum (measurable_cyclicGapRotate k).aemeasurable]
  simp only [Measure.map_dirac' (measurable_cyclicGapRotate k)]
  have he (J : Fin n) : cyclicGapRotate k (rootedCyclicGaps γ J) =
      rootedCyclicGaps γ (k + J) := by
    by_cases hγ : γ ∈ simplePeriodSector n
    · simp only [rootedCyclicGaps, ite_eq_left hγ, cyclicGapRotate_add]
    · simp only [rootedCyclicGaps, ite_eq_right hγ]
      rfl
  simp_rw [he]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft k) (fun J : Fin n => Measure.dirac (rootedCyclicGaps γ J))

/-- The rooted cyclic-gap law of a configuration law. -/
def rootedCyclicGapLaw (n : ℕ) [NeZero n] (μ : Measure Configuration) :
    Measure (Fin n → ℝ) := rootedCyclicGapKernel n ∘ₘ μ

instance rootedCyclicGapLaw_isProbability (n : ℕ) [NeZero n]
    (μ : Measure Configuration) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rootedCyclicGapLaw n μ) := by
  unfold rootedCyclicGapLaw
  infer_instance

/-- The source's constant extension gives simplex support for every input law. -/
theorem rootedCyclicGapLaw_ae_mem_simplex (n : ℕ) [NeZero n]
    (μ : Measure Configuration) :
    ∀ᵐ x ∂rootedCyclicGapLaw n μ, x ∈ positiveGapSimplex n := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_positiveGapSimplex n)
  apply ae_of_all
  intro γ
  rw [rootedCyclicGapKernel_apply]
  exact (ae_map_iff (measurable_of_countable _).aemeasurable
    (measurableSet_positiveGapSimplex n)).mpr
      (ae_of_all _ fun J => rootedCyclicGaps_mem_simplex_all γ J)

/-- Absolute continuity is preserved by the common uniformly rooted gap kernel. -/
theorem rootedCyclicGapLaw_absolutelyContinuous (n : ℕ) [NeZero n]
    {μ ν : Measure Configuration} (hμν : μ ≪ ν) :
    rootedCyclicGapLaw n μ ≪ rootedCyclicGapLaw n ν :=
  hμν.comp_right (rootedCyclicGapKernel n)

/-- The rooted gap law is invariant under every cyclic shift. -/
theorem rootedCyclicGapLaw_invariant (n : ℕ) [NeZero n]
    (μ : Measure Configuration) (k : Fin n) :
    (rootedCyclicGapLaw n μ).map (cyclicGapRotate k) = rootedCyclicGapLaw n μ := by
  rw [rootedCyclicGapLaw, Measure.map_comp _ _ (measurable_cyclicGapRotate k)]
  have he : (rootedCyclicGapKernel n).map (cyclicGapRotate k) = rootedCyclicGapKernel n := by
    ext γ A hA
    rw [Kernel.map_apply _ (measurable_cyclicGapRotate k), rootedCyclicGapKernel_invariant]
  rw [he]

/-- Equations (65), (66): adding an independent uniform rank and extracting
rooted gaps contracts relative entropy. -/
theorem klDiv_rootedCyclicGapLaw_le (n : ℕ) [NeZero n]
    (μ ν : Measure Configuration) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (rootedCyclicGapLaw n μ) (rootedCyclicGapLaw n ν) ≤
      InformationTheory.klDiv μ ν :=
  InformationTheory.klDiv_comp_right_le μ ν (rootedCyclicGapKernel n)

end
end SineBetaDLR
end
