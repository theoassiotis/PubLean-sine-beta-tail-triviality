module

public import SineBetaDLR.ReducedPalm
public import SineBetaDLR.DilationAlgebra

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
noncomputable section

namespace Configuration

/-- The extended distance from zero to the first strictly positive particle.
It is infinite if there is no positive particle. -/
def successorGap (γ : Configuration) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ γ.measure (Ioc 0 (q : ℝ)) ≠ 0 then ENNReal.ofReal q else ⊤

theorem measurable_successorGap : Measurable successorGap := by
  apply Measurable.iInf
  intro q
  apply Measurable.ite ?_ measurable_const measurable_const
  by_cases hq : 0 < q
  · have hz : MeasurableSet {γ : Configuration | γ.measure (Ioc 0 (q : ℝ)) = 0} :=
      measurableSet_eq_fun (measurable_apply (s := Ioc 0 (q : ℝ)) measurableSet_Ioc) measurable_const
    convert hz.compl using 1
    ext γ
    simp [hq]
  · simp [hq]

private theorem mem_support_of_one_le_singleton (γ : Configuration) {x : ℝ}
    (hx : 1 ≤ γ.measure {x}) : x ∈ γ.measure.support := by
  apply (Measure.mem_support_iff_forall x).mpr
  intro S hS
  exact lt_of_lt_of_le zero_lt_one
    (hx.trans (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hS))))

/-- Local finiteness makes the first positive particle an attained minimum. -/
theorem exists_first_positive (γ : Configuration) (hγ : γ.measure (Ioi 0) ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ 1 ≤ γ.measure {x} ∧
      ∀ y : ℝ, 0 < y → 1 ≤ γ.measure {y} → x ≤ y := by
  obtain ⟨x, hxpos, hxsupp⟩ := γ.measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hγ)
  have hx : 1 ≤ γ.measure {x} := γ.one_le_measure_singleton_of_mem_support hxsupp
  let S : Set ℝ := Ioc 0 x
  have hS : MeasurableSet S := measurableSet_Ioc
  have hb : Bornology.IsBounded S := Metric.isBounded_Ioc _ _
  let η := γ.restrict S hS
  have hηin : η ∈ Inside S := γ.restrict_inside hS
  have hηmass : η.measure S = γ.count S := (γ.restrict_fibre hS hb).2
  have hfin : η.measure.support.Finite := η.finite_support_of_inside hS hηin hηmass
  have heval {z : ℝ} (hz : z ∈ S) : η.measure {z} = γ.measure {z} := by
    change γ.measure.restrict S {z} = _
    rw [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_mem hz]
  have hxS : x ∈ S := ⟨hxpos, le_rfl⟩
  have hxη : 1 ≤ η.measure {x} := by rw [heval hxS]; exact hx
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image η.measure.support id hfin
    ⟨x, η.mem_support_of_one_le_singleton hxη⟩
  have hyS : y ∈ S := η.support_subset_of_inside hηin hy
  have hyη : 1 ≤ η.measure {y} := η.one_le_measure_singleton_of_mem_support hy
  refine ⟨y, hyS.1, ?_, ?_⟩
  · rwa [heval hyS] at hyη
  · intro z hzpos hz
    by_cases hzx : z ≤ x
    · have hzη : 1 ≤ η.measure {z} := by rw [heval ⟨hzpos, hzx⟩]; exact hz
      exact hmin z (η.mem_support_of_one_le_singleton hzη)
    · exact hyS.2.trans (le_of_not_ge hzx)

theorem successorGap_eq_of_first_positive (γ : Configuration) {x : ℝ} (hxpos : 0 < x)
    (hx : 1 ≤ γ.measure {x})
    (hmin : ∀ y : ℝ, 0 < y → 1 ≤ γ.measure {y} → x ≤ y) :
    successorGap γ = ENNReal.ofReal x := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _hfinite
    have hεreal : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨q, hqx, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right x hεreal)
    have hqpos : 0 < q := by exact_mod_cast hxpos.trans hqx
    have hqmass : γ.measure (Ioc 0 (q : ℝ)) ≠ 0 := by
      have hsub : {x} ⊆ Ioc 0 (q : ℝ) := singleton_subset_iff.mpr ⟨hxpos, hqx.le⟩
      have hle := hx.trans (measure_mono hsub)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hle)
    calc
      successorGap γ ≤ ENNReal.ofReal (q : ℝ) := by
        exact (iInf_le (fun r : ℚ => if 0 < r ∧ γ.measure (Ioc 0 (r : ℝ)) ≠ 0
          then ENNReal.ofReal r else ⊤) q).trans_eq (ite_eq_left ⟨hqpos, hqmass⟩)
      _ ≤ ENNReal.ofReal (x + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hqε.le
      _ = ENNReal.ofReal x + ε := by rw [ENNReal.ofReal_add hxpos.le ε.coe_nonneg]; simp
  · apply le_iInf
    intro q
    by_cases hq : 0 < q ∧ γ.measure (Ioc 0 (q : ℝ)) ≠ 0
    · rw [ite_eq_left hq]
      obtain ⟨y, hy, hysupp⟩ := γ.measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hq.2)
      exact ENNReal.ofReal_le_ofReal ((hmin y hy.1
        (γ.one_le_measure_singleton_of_mem_support hysupp)).trans hy.2)
    · simp [hq]

/-- On every configuration with a positive particle, the measurable extended
gap is finite, strictly positive, and attained by a particle. -/
theorem successorGap_pos_ne_top (γ : Configuration) (hγ : γ.measure (Ioi 0) ≠ 0) :
    0 < γ.successorGap ∧ γ.successorGap ≠ ⊤ := by
  obtain ⟨x, hxpos, hx, hmin⟩ := γ.exists_first_positive hγ
  rw [γ.successorGap_eq_of_first_positive hxpos hx hmin]
  exact ⟨ENNReal.ofReal_pos.mpr hxpos, ENNReal.ofReal_ne_top⟩

theorem eq_empty_iff_measure_univ_eq_zero (γ : Configuration) :
    γ = empty ↔ γ.measure univ = 0 := by
  constructor
  · rintro rfl
    simp
  · intro h
    apply ext_measure
    rw [Measure.measure_univ_eq_zero.mp h, empty_measure]

end Configuration

private def rightAlive (a : ℝ) : Set Configuration :=
  {γ | γ.measure (Ioi a) ≠ 0}

private theorem measurableSet_rightAlive (a : ℝ) : MeasurableSet (rightAlive a) :=
  (measurableSet_eq_fun (Configuration.measurable_apply measurableSet_Ioi) measurable_const).compl

private def nonvacuum : Set Configuration := {γ | γ.measure univ ≠ 0}

private theorem rightAlive_subset_nonvacuum (a : ℝ) : rightAlive a ⊆ nonvacuum := by
  intro γ hγ hzero
  exact hγ (measure_mono_null (subset_univ _) hzero)

private theorem measure_rightAlive_eq {P : PointProcess} (hP : IsStationary P) (a : ℝ) :
    (P : Measure Configuration) (rightAlive a) = (P : Measure Configuration) (rightAlive 0) := by
  have heq : Configuration.translate a ⁻¹' rightAlive 0 = rightAlive a := by
    ext γ
    have hm : (γ.translate a).measure (Ioi 0) = γ.measure (Ioi a) := by
      change γ.measure.map (fun x : ℝ => x - a) (Ioi 0) = _
      rw [Measure.map_apply (f := fun x : ℝ => x - a) (measurable_id.sub_const a)
        measurableSet_Ioi]
      congr 1
      ext x
      simp
    simp only [mem_preimage, rightAlive, mem_ofPred_eq, hm]
  rw [← heq, ← Measure.map_apply (Configuration.measurable_translate a)
    (measurableSet_rightAlive 0), hP a]

private theorem iUnion_rightAlive_neg_nat : (⋃ n : ℕ, rightAlive (-(n : ℝ))) = nonvacuum := by
  have hcover : (⋃ n : ℕ, Ioi (-(n : ℝ))) = (univ : Set ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  ext γ
  simp only [mem_iUnion, rightAlive, nonvacuum, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩ hz
    exact hn (measure_mono_null (subset_univ _) hz)
  · intro hγ
    by_contra hnone
    apply hγ
    rw [← hcover]
    apply measure_iUnion_null
    intro n
    by_contra hn
    exact hnone ⟨n, hn⟩

private theorem measure_nonvacuum_eq_rightAlive {P : PointProcess} (hP : IsStationary P) :
    (P : Measure Configuration) nonvacuum = (P : Measure Configuration) (rightAlive 0) := by
  have hmon : Monotone (fun n : ℕ => rightAlive (-(n : ℝ))) := by
    intro i j hij γ hγ
    by_contra hzero
    apply hγ
    have hz : γ.measure (Ioi (-(j : ℝ))) = 0 := by simpa [rightAlive] using hzero
    exact measure_mono_null (Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hij))) hz
  rw [← iUnion_rightAlive_neg_nat, hmon.measure_iUnion]
  simp_rw [measure_rightAlive_eq hP]
  simp

private theorem ae_mem_rightAlive_of_nonvacuum {P : PointProcess} (hP : IsStationary P) (a : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ ∈ nonvacuum → γ ∈ rightAlive a := by
  have hz : (P : Measure Configuration) (nonvacuum \ rightAlive a) = 0 := by
    rw [measure_sdiff (rightAlive_subset_nonvacuum a)
      (measurableSet_rightAlive a).nullMeasurableSet (measure_ne_top _ _),
      measure_nonvacuum_eq_rightAlive hP, measure_rightAlive_eq hP a, tsub_self]
  rw [ae_iff]
  have heq : {γ | ¬(γ ∈ nonvacuum → γ ∈ rightAlive a)} = nonvacuum \ rightAlive a := by
    ext γ
    simp
  rw [heq]
  exact hz

/-- A stationary configuration is either empty or has particles arbitrarily far to the right. -/
theorem ae_empty_or_right_unbounded {P : PointProcess} (hP : IsStationary P) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ = Configuration.empty ∨
      ∀ a : ℝ, γ.measure (Ioi a) ≠ 0 := by
  have hAll : ∀ᵐ γ ∂(P : Measure Configuration),
      ∀ n : ℕ, γ ∈ nonvacuum → γ ∈ rightAlive (n : ℝ) :=
    eventually_countable_forall.mpr fun n => ae_mem_rightAlive_of_nonvacuum hP n
  filter_upwards [hAll] with γ hγ
  by_cases he : γ = Configuration.empty
  · exact Or.inl he
  · refine Or.inr fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt a
    have hnz := hγ n (fun h => he ((Configuration.eq_empty_iff_measure_univ_eq_zero γ).mpr h))
    exact fun hz => hnz (measure_mono_null (Ioi_subset_Ioi hn.le) hz)

private def leftAlive (a : ℝ) : Set Configuration := {γ | γ.measure (Iio a) ≠ 0}

private theorem measurableSet_leftAlive (a : ℝ) : MeasurableSet (leftAlive a) :=
  (measurableSet_eq_fun (Configuration.measurable_apply measurableSet_Iio) measurable_const).compl

private theorem leftAlive_subset_nonvacuum (a : ℝ) : leftAlive a ⊆ nonvacuum := by
  intro γ hγ hzero
  exact hγ (measure_mono_null (subset_univ _) hzero)

private theorem measure_leftAlive_eq {P : PointProcess} (hP : IsStationary P) (a : ℝ) :
    (P : Measure Configuration) (leftAlive a) = (P : Measure Configuration) (leftAlive 0) := by
  have heq : Configuration.translate a ⁻¹' leftAlive 0 = leftAlive a := by
    ext γ
    have hm : (γ.translate a).measure (Iio 0) = γ.measure (Iio a) := by
      change γ.measure.map (fun x : ℝ => x - a) (Iio 0) = _
      rw [Measure.map_apply (f := fun x : ℝ => x - a) (measurable_id.sub_const a)
        measurableSet_Iio]
      congr 1
      ext x
      simp
    simp only [mem_preimage, leftAlive, mem_ofPred_eq, hm]
  rw [← heq, ← Measure.map_apply (Configuration.measurable_translate a)
    (measurableSet_leftAlive 0), hP a]

private theorem measure_nonvacuum_eq_leftAlive {P : PointProcess} (hP : IsStationary P) :
    (P : Measure Configuration) nonvacuum = (P : Measure Configuration) (leftAlive 0) := by
  have hcover : (⋃ n : ℕ, Iio (n : ℝ)) = (univ : Set ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt x
  have hUnion : (⋃ n : ℕ, leftAlive (n : ℝ)) = nonvacuum := by
    ext γ
    simp only [mem_iUnion, leftAlive, nonvacuum, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩ hz
      exact hn (measure_mono_null (subset_univ _) hz)
    · intro hγ
      by_contra hnone
      apply hγ
      rw [← hcover]
      apply measure_iUnion_null
      intro n
      by_contra hn
      exact hnone ⟨n, hn⟩
  have hmon : Monotone (fun n : ℕ => leftAlive (n : ℝ)) := by
    intro i j hij γ hγ
    by_contra hzero
    apply hγ
    have hz : γ.measure (Iio (j : ℝ)) = 0 := by simpa [leftAlive] using hzero
    exact measure_mono_null (Iio_subset_Iio (Nat.cast_le.mpr hij)) hz
  rw [← hUnion, hmon.measure_iUnion]
  simp_rw [measure_leftAlive_eq hP]
  simp

private theorem ae_mem_leftAlive_of_nonvacuum {P : PointProcess} (hP : IsStationary P) (a : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ ∈ nonvacuum → γ ∈ leftAlive a := by
  have hz : (P : Measure Configuration) (nonvacuum \ leftAlive a) = 0 := by
    rw [measure_sdiff (leftAlive_subset_nonvacuum a)
      (measurableSet_leftAlive a).nullMeasurableSet (measure_ne_top _ _),
      measure_nonvacuum_eq_leftAlive hP, measure_leftAlive_eq hP a, tsub_self]
  rw [ae_iff]
  have heq : {γ | ¬(γ ∈ nonvacuum → γ ∈ leftAlive a)} = nonvacuum \ leftAlive a := by
    ext γ
    simp
  rw [heq]
  exact hz

/-- A stationary configuration is either empty or has particles arbitrarily far to the left. -/
theorem ae_empty_or_left_unbounded {P : PointProcess} (hP : IsStationary P) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ = Configuration.empty ∨
      ∀ a : ℝ, γ.measure (Iio a) ≠ 0 := by
  have hAll : ∀ᵐ γ ∂(P : Measure Configuration),
      ∀ n : ℕ, γ ∈ nonvacuum → γ ∈ leftAlive (-(n : ℝ)) :=
    eventually_countable_forall.mpr fun n => ae_mem_leftAlive_of_nonvacuum hP (-n)
  filter_upwards [hAll] with γ hγ
  by_cases he : γ = Configuration.empty
  · exact Or.inl he
  · refine Or.inr fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    have hnz := hγ n (fun h => he ((Configuration.eq_empty_iff_measure_univ_eq_zero γ).mpr h))
    exact fun hz => hnz (measure_mono_null (Iio_subset_Iio (by linarith)) hz)

/-- Stationarity rules out nonempty one-sided configurations; no intensity or
simplicity hypothesis is needed for this fact. -/
theorem ae_empty_or_unbounded_both {P : PointProcess} (hP : IsStationary P) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ = Configuration.empty ∨
      (∀ a : ℝ, γ.measure (Ioi a) ≠ 0) ∧ (∀ a : ℝ, γ.measure (Iio a) ≠ 0) := by
  filter_upwards [ae_empty_or_right_unbounded hP, ae_empty_or_left_unbounded hP] with γ hr hl
  exact hr.elim Or.inl fun hr => hl.elim Or.inl fun hl => Or.inr ⟨hr, hl⟩

namespace Configuration

theorem successorGap_eq_top_of_no_positive (γ : Configuration) (hγ : γ.measure (Ioi 0) = 0) :
    successorGap γ = ⊤ := by
  apply iInf_eq_top.mpr
  intro q
  have hz : γ.measure (Ioc 0 (q : ℝ)) = 0 :=
    measure_mono_null (fun _ hx => hx.1) hγ
  simp [hz]

/-- The gap exceeds a threshold precisely when there is no particle up to
and including that threshold. This fixes the successor-cell endpoint convention. -/
theorem ofReal_lt_successorGap_iff (γ : Configuration) (t : ℝ) :
    ENNReal.ofReal t < γ.successorGap ↔ γ.measure (Ioc 0 t) = 0 := by
  by_cases hγ : γ.measure (Ioi 0) = 0
  · rw [γ.successorGap_eq_top_of_no_positive hγ]
    exact iff_of_true ENNReal.ofReal_lt_top (measure_mono_null (fun _ hx => hx.1) hγ)
  · obtain ⟨x, hxpos, hx, hmin⟩ := γ.exists_first_positive hγ
    rw [γ.successorGap_eq_of_first_positive hxpos hx hmin, ENNReal.ofReal_lt_ofReal_iff hxpos]
    constructor
    · intro htx
      by_contra hm
      obtain ⟨y, hy, hysupp⟩ := γ.measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hm)
      have hxy := hmin y hy.1 (γ.one_le_measure_singleton_of_mem_support hysupp)
      linarith [hy.2]
    · intro hm
      by_contra htx
      have hsub : {x} ⊆ Ioc 0 t := singleton_subset_iff.mpr ⟨hxpos, le_of_not_gt htx⟩
      have hle := hx.trans (measure_mono hsub)
      simp only [hm] at hle
      exact not_le_of_gt zero_lt_one hle

theorem eraseAtom_apply_of_not_mem (γ : Configuration) (x : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hx : x ∉ S) : (γ.eraseAtom x).measure S = γ.measure S := by
  by_cases hp : 1 ≤ γ.measure {x}
  · change (if 1 ≤ γ.measure {x} then γ.measure - Measure.dirac x else γ.measure) S = _
    rw [ite_eq_left hp, Measure.sub_apply hS (γ.dirac_le_of_one_le_singleton hp)]
    simp [Measure.dirac_apply' x hS, hx]
  · simp [eraseAtom, hp]

theorem reducedRoot_positive_tail (γ : Configuration) (x : ℝ) :
    (reducedRoot (γ, x)).measure (Ioi 0) = γ.measure (Ioi x) := by
  change (γ.eraseAtom x).measure.map (fun y : ℝ => y - x) (Ioi 0) = _
  rw [Measure.map_apply (f := fun y : ℝ => y - x) (measurable_id.sub_const x) measurableSet_Ioi]
  have heq : (fun y : ℝ => y - x) ⁻¹' Ioi 0 = Ioi x := by ext y; simp
  rw [heq, γ.eraseAtom_apply_of_not_mem x measurableSet_Ioi (by simp)]

/-- A nonempty left tail supplies a last particle at or before the origin. -/
theorem exists_predecessor_zero (γ : Configuration) (hγ : γ.measure (Iio 0) ≠ 0) :
    ∃ x : ℝ, x ≤ 0 ∧ 1 ≤ γ.measure {x} ∧ γ.measure (Ioc x 0) = 0 := by
  obtain ⟨x, hxneg, hxsupp⟩ := γ.measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hγ)
  have hx : 1 ≤ γ.measure {x} := γ.one_le_measure_singleton_of_mem_support hxsupp
  let S : Set ℝ := Icc x 0
  have hS : MeasurableSet S := measurableSet_Icc
  let η := γ.restrict S hS
  have hηin : η ∈ Inside S := γ.restrict_inside hS
  have hηmass : η.measure S = γ.count S :=
    (γ.restrict_fibre hS (Metric.isBounded_Icc _ _)).2
  have hfin := η.finite_support_of_inside hS hηin hηmass
  have heval {z : ℝ} (hz : z ∈ S) : η.measure {z} = γ.measure {z} := by
    change γ.measure.restrict S {z} = _
    rw [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_mem hz]
  have hxη : 1 ≤ η.measure {x} := by rw [heval ⟨le_rfl, hxneg.le⟩]; exact hx
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image η.measure.support id hfin
    ⟨x, η.mem_support_of_one_le_singleton hxη⟩
  have hyS : y ∈ S := η.support_subset_of_inside hηin hy
  have hyη : 1 ≤ η.measure {y} := η.one_le_measure_singleton_of_mem_support hy
  have hyγ : 1 ≤ γ.measure {y} := by rwa [heval hyS] at hyη
  have hlast (z : ℝ) (hz0 : z ≤ 0) (hz : 1 ≤ γ.measure {z}) : z ≤ y := by
    by_cases hxz : x ≤ z
    · have hzη : 1 ≤ η.measure {z} := by rw [heval ⟨hxz, hz0⟩]; exact hz
      exact hmax z (η.mem_support_of_one_le_singleton hzη)
    · exact (le_of_not_ge hxz).trans hyS.1
  refine ⟨y, hyS.2, hyγ, ?_⟩
  by_contra hmass
  obtain ⟨z, hz, hzsupp⟩ := γ.measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hmass)
  exact (not_le_of_gt hz.1) (hlast z hz.2 (γ.one_le_measure_singleton_of_mem_support hzsupp))

theorem predecessor_zero_unique (γ : Configuration) {x y : ℝ}
    (hx : x ≤ 0 ∧ 1 ≤ γ.measure {x} ∧ γ.measure (Ioc x 0) = 0)
    (hy : y ≤ 0 ∧ 1 ≤ γ.measure {y} ∧ γ.measure (Ioc y 0) = 0) : x = y := by
  have hle {a b : ℝ}
      (ha : a ≤ 0 ∧ 1 ≤ γ.measure {a} ∧ γ.measure (Ioc a 0) = 0)
      (hb : b ≤ 0 ∧ 1 ≤ γ.measure {b} ∧ γ.measure (Ioc b 0) = 0) : a ≤ b := by
    by_contra hab
    have hsub : {a} ⊆ Ioc b 0 := singleton_subset_iff.mpr ⟨lt_of_not_ge hab, ha.1⟩
    have hmass := ha.2.1.trans (measure_mono hsub)
    rw [hb.2.2] at hmass
    exact not_le_of_gt zero_lt_one hmass
  exact le_antisymm (hle hx hy) (hle hy hx)

theorem reducedRoot_interval_to_origin (γ : Configuration) (x : ℝ) :
    (reducedRoot (γ, x)).measure (Ioc 0 (-x)) = γ.measure (Ioc x 0) := by
  change (γ.eraseAtom x).measure.map (fun y : ℝ => y - x) (Ioc 0 (-x)) = _
  rw [Measure.map_apply (f := fun y : ℝ => y - x) (measurable_id.sub_const x) measurableSet_Ioc]
  have heq : (fun y : ℝ => y - x) ⁻¹' Ioc 0 (-x) = Ioc x 0 := by
    ext y
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [heq, γ.eraseAtom_apply_of_not_mem x measurableSet_Ioc (by simp)]

/-- The half-open successor cell rooted at `x` contains the origin. -/
def originCell (γ : Configuration) (x : ℝ) : Prop :=
  x ≤ 0 ∧ ENNReal.ofReal (-x) < (reducedRoot (γ, x)).successorGap

theorem originCell_iff (γ : Configuration) (x : ℝ) :
    originCell γ x ↔ x ≤ 0 ∧ γ.measure (Ioc x 0) = 0 := by
  rw [originCell, ofReal_lt_successorGap_iff, reducedRoot_interval_to_origin]

theorem measurableSet_originCell : MeasurableSet {p : Configuration × ℝ | originCell p.1 p.2} :=
  (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_lt measurable_snd.neg.ennreal_ofReal
      (measurable_successorGap.comp measurable_reducedRoot))

/-- Exactly one particle's successor cell contains the origin. Simplicity
makes its counting mass one. -/
theorem measure_originCell_eq_one (γ : Configuration) (hs : γ.Simple)
    (hγ : γ.measure (Iio 0) ≠ 0) : γ.measure {x | originCell γ x} = 1 := by
  obtain ⟨y, hy⟩ := γ.exists_predecessor_zero hγ
  have hycell : originCell γ y := (originCell_iff γ y).mpr ⟨hy.1, hy.2.2⟩
  have heq : {x | originCell γ x} =ᵐ[γ.measure] {y} := by
    filter_upwards [Measure.support_mem_ae (μ := γ.measure)] with x hx
    simp only [mem_singleton_iff]
    apply propext
    constructor
    · intro hcell
      obtain ⟨hx0, hxnone⟩ := (originCell_iff γ x).mp hcell
      exact γ.predecessor_zero_unique
        ⟨hx0, γ.one_le_measure_singleton_of_mem_support hx, hxnone⟩ hy
    · rintro rfl
      exact hycell
  rw [measure_congr heq]
  exact le_antisymm (hs y) hy.2.1

/-- Restore a point at the origin of a reduced rooted configuration. -/
def addOrigin (η : Configuration) : Configuration :=
  η.add (ofTuple (n := 1) (fun _ => 0))

theorem addOrigin_measure (η : Configuration) : (addOrigin η).measure = η.measure + Measure.dirac 0 := by
  simp [addOrigin, add, ofTuple]

theorem measurable_addOrigin : Measurable addOrigin :=
  measurable_add.comp (measurable_id.prodMk measurable_const)

theorem addOrigin_reducedRoot (γ : Configuration) {x : ℝ} (hx : 1 ≤ γ.measure {x}) :
    addOrigin (reducedRoot (γ, x)) = γ.translate x := by
  apply ext_measure
  rw [addOrigin_measure]
  change (γ.eraseAtom x).measure.map (fun y : ℝ => y - x) + Measure.dirac 0 =
    γ.measure.map (fun y : ℝ => y - x)
  have hd : (Measure.dirac x).map (fun y : ℝ => y - x) = Measure.dirac 0 := by
    rw [Measure.map_dirac' (f := fun y : ℝ => y - x) (measurable_id.sub_const x) x]
    simp
  rw [← hd, ← Measure.map_add _ _ (f := fun y : ℝ => y - x) (measurable_id.sub_const x),
    γ.eraseAtom_measure_add_dirac hx]

theorem translate_zero (γ : Configuration) : γ.translate 0 = γ := by
  apply ext_measure
  change γ.measure.map (fun x : ℝ => x - 0) = γ.measure
  simp

theorem restore_originCell (γ : Configuration) {x : ℝ} (hx : 1 ≤ γ.measure {x}) :
    (addOrigin (reducedRoot (γ, x))).translate (-x) = γ := by
  rw [γ.addOrigin_reducedRoot hx, translate_translate, add_neg_cancel, translate_zero]

/-- The occupation integrand of the successor cell, with its half-open endpoints. -/
def occupationIntegrand (F : Configuration → ℝ≥0∞) (p : Configuration × ℝ) : ℝ≥0∞ :=
  if 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < p.1.successorGap
    then F ((addOrigin p.1).translate p.2) else 0

theorem measurable_occupationIntegrand {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    Measurable (occupationIntegrand F) := by
  apply Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd.ennreal_ofReal (measurable_successorGap.comp measurable_fst)))
  · exact hF.comp (measurable_translate_joint.comp
      ((measurable_addOrigin.comp measurable_fst).prodMk measurable_snd))
  · exact measurable_const

theorem lintegral_occupation_root (γ : Configuration) (hs : γ.Simple)
    (hγ : γ.measure (Iio 0) ≠ 0) (F : Configuration → ℝ≥0∞) :
    (∫⁻ x, occupationIntegrand F (reducedRoot (γ, x), -x) ∂γ.measure) = F γ := by
  have heq : (fun x => occupationIntegrand F (reducedRoot (γ, x), -x)) =ᵐ[γ.measure]
      {x | originCell γ x}.indicator (fun _ => F γ) := by
    filter_upwards [Measure.support_mem_ae (μ := γ.measure)] with x hx
    have hrestore := γ.restore_originCell (γ.one_le_measure_singleton_of_mem_support hx)
    by_cases hcell : originCell γ x
    · simp [occupationIntegrand, originCell] at hcell ⊢
      simp [hcell, hrestore]
    · have hc : ¬(0 ≤ -x ∧ ENNReal.ofReal (-x) < (reducedRoot (γ, x)).successorGap) := by
        simpa only [neg_nonneg, originCell] using hcell
      change (if 0 ≤ -x ∧ ENNReal.ofReal (-x) < (reducedRoot (γ, x)).successorGap
        then F ((addOrigin (reducedRoot (γ, x))).translate (-x)) else 0) = _
      rw [ite_eq_right hc, indicator_of_notMem hcell]
  have hCell : MeasurableSet {x | originCell γ x} :=
    measurable_prodMk_left measurableSet_originCell
  rw [lintegral_congr_ae heq,
    lintegral_indicator_const hCell (F γ),
    γ.measure_originCell_eq_one hs hγ, mul_one]

end Configuration

/-- The reduced Palm law of a stationary process has a genuine finite,
strictly positive successor gap. No simplicity assumption is needed. -/
theorem reducedPalmMeasure_ae_gap {P : PointProcess} (hP : IsStationary P) :
    ∀ᵐ η ∂reducedPalmMeasure P, 0 < η.successorGap ∧ η.successorGap ≠ ⊤ := by
  have hSet : MeasurableSet {η : Configuration | 0 < η.successorGap ∧ η.successorGap ≠ ⊤} :=
    (measurableSet_lt measurable_const Configuration.measurable_successorGap).inter
      (measurableSet_eq_fun Configuration.measurable_successorGap measurable_const).compl
  rw [reducedPalmMeasure, ae_map_iff Configuration.measurable_reducedRoot.aemeasurable hSet]
  apply Measure.ae_compProd_of_ae_ae (hSet.preimage Configuration.measurable_reducedRoot)
  filter_upwards [ae_empty_or_right_unbounded hP] with γ hγ
  change ∀ᵐ x ∂γ.measure.restrict (Ico 0 1), _
  rcases hγ with he | hr
  · subst γ
    simp
  · apply ae_of_all
    intro x
    apply Configuration.successorGap_pos_ne_top
    rw [Configuration.reducedRoot_positive_tail]
    exact hr x

/-- Occupation of the successor cell of a reduced Palm configuration. -/
def palmOccupation (F : Configuration → ℝ≥0∞) (η : Configuration) : ℝ≥0∞ :=
  ∫⁻ t, Configuration.occupationIntegrand F (η, t) ∂(volume : Measure ℝ)

theorem measurable_palmOccupation {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    Measurable (palmOccupation F) :=
  (Configuration.measurable_occupationIntegrand hF).lintegral_prod_right'

private theorem measurableSet_vacuum : MeasurableSet ({Configuration.empty} : Set Configuration) := by
  have heq : ({Configuration.empty} : Set Configuration) = {γ | γ.measure univ = 0} := by
    ext γ
    exact Configuration.eq_empty_iff_measure_univ_eq_zero γ
  rw [heq]
  exact measurableSet_eq_fun (Configuration.measurable_apply MeasurableSet.univ) measurable_const

/-- The nonvacuum part of a stationary simple unit-intensity process is the
successor-cell occupation of its reduced Palm probability. -/
theorem lintegral_palmOccupation {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ γ in ({Configuration.empty} : Set Configuration)ᶜ, F γ ∂(P : Measure Configuration)) =
      ∫⁻ η, palmOccupation F η ∂reducedPalmMeasure P := by
  let := reducedPalmMeasure_isProbability P hP
  let G : ℝ × Configuration → ℝ≥0∞ := fun p =>
    Configuration.occupationIntegrand F (p.2, -p.1)
  have hG : Measurable G := (Configuration.measurable_occupationIntegrand hF).comp
    (measurable_snd.prodMk measurable_fst.neg)
  calc
    _ = ∫⁻ γ, ∫⁻ x, G (x, Configuration.reducedRoot (γ, x)) ∂γ.measure
        ∂(P : Measure Configuration) := by
      rw [← lintegral_indicator measurableSet_vacuum.compl]
      apply lintegral_congr_ae
      filter_upwards [hs, ae_empty_or_left_unbounded hS] with γ hsimple hγ
      rcases hγ with he | hl
      · subst γ
        simp
      · have he : γ ≠ Configuration.empty := by
          intro he
          subst γ
          simpa using hl 0
        rw [indicator_of_mem (by simpa using he)]
        exact (γ.lintegral_occupation_root hsimple (hl 0) F).symm
    _ = ∫⁻ x, ∫⁻ η, G (x, η) ∂reducedPalmMeasure P ∂(volume : Measure ℝ) :=
      lintegral_campbell_rooted hS hP hG
    _ = ∫⁻ η, ∫⁻ x, G (x, η) ∂(volume : Measure ℝ) ∂reducedPalmMeasure P :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro η
      have hm : Measurable (fun t : ℝ => Configuration.occupationIntegrand F (η, t)) :=
        (Configuration.measurable_occupationIntegrand hF).comp (measurable_const.prodMk measurable_id)
      change (∫⁻ x, Configuration.occupationIntegrand F (η, -x) ∂(volume : Measure ℝ)) = _
      rw [← lintegral_map' (f := fun t : ℝ => Configuration.occupationIntegrand F (η, t))
        (g := fun x : ℝ => -x) hm.aemeasurable measurable_neg.aemeasurable,
        Measure.map_neg_eq_self (volume : Measure ℝ)]
      rfl

/-- Palm inversion, including the vacuum atom, for every nonnegative Borel test. -/
theorem lintegral_palm_inversion {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ γ, F γ ∂(P : Measure Configuration)) =
      (P : Measure Configuration) {Configuration.empty} * F Configuration.empty +
        ∫⁻ η, palmOccupation F η ∂reducedPalmMeasure P := by
  rw [← lintegral_add_compl F measurableSet_vacuum,
    lintegral_singleton' hF Configuration.empty, lintegral_palmOccupation hS hP hs hF, mul_comm]

theorem palmOccupation_eq_interval (F : Configuration → ℝ≥0∞) (η : Configuration)
    (hη : η.successorGap ≠ ⊤) :
    palmOccupation F η = ∫⁻ t in Ico 0 η.successorGap.toReal,
      F ((Configuration.addOrigin η).translate t) ∂(volume : Measure ℝ) := by
  have hcond (t : ℝ) : (0 ≤ t ∧ ENNReal.ofReal t < η.successorGap) ↔
      t ∈ Ico 0 η.successorGap.toReal := by
    constructor
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hη).mp hg⟩
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hη).mpr hg⟩
  rw [palmOccupation, ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ico 0 η.successorGap.toReal
  · rw [indicator_of_mem ht]
    exact ite_eq_left ((hcond t).mpr ht)
  · rw [indicator_of_notMem ht]
    exact ite_eq_right (fun h => ht ((hcond t).mp h))

theorem palmOccupation_one_eq_gap (η : Configuration) (hη : η.successorGap ≠ ⊤) :
    palmOccupation (fun _ => 1) η = η.successorGap := by
  rw [palmOccupation_eq_interval _ _ hη]
  simp [Real.volume_Ico, ENNReal.ofReal_toReal hη]

/-- The mean successor length accounts exactly for the nonvacuum mass. -/
theorem vacuum_add_meanGap_eq_one {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (P : Measure Configuration) {Configuration.empty} +
      (∫⁻ η, η.successorGap ∂reducedPalmMeasure P) = 1 := by
  have h := (lintegral_palm_inversion hS hP hs (F := fun _ => 1) measurable_const).symm
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [lintegral_congr_ae ((reducedPalmMeasure_ae_gap hS).mono fun η hη =>
    palmOccupation_one_eq_gap η hη.2)] at h
  exact h

theorem meanGap_lt_top {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (∫⁻ η, η.successorGap ∂reducedPalmMeasure P) < ⊤ := by
  have h := vacuum_add_meanGap_eq_one hS hP hs
  have hle : (∫⁻ η, η.successorGap ∂reducedPalmMeasure P) ≤ 1 := by
    rw [← h]
    exact le_add_left le_rfl
  exact hle.trans_lt ENNReal.one_lt_top

theorem vacuumMass_eq_one_sub_meanGap {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (P : Measure Configuration) {Configuration.empty} =
      1 - ∫⁻ η, η.successorGap ∂reducedPalmMeasure P :=
  ENNReal.eq_sub_of_add_eq (meanGap_lt_top hS hP hs).ne
    (vacuum_add_meanGap_eq_one hS hP hs)

                                                                             
                                                                                     
theorem pointProcess_eq_of_reducedPalmMeasure_eq {P Q : PointProcess}
    (hSP : IsStationary P) (hSQ : IsStationary Q) (hP : UnitIntensity P) (hQ : UnitIntensity Q)
    (hsP : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (hsQ : ∀ᵐ γ ∂(Q : Measure Configuration), γ.Simple)
    (hPalm : reducedPalmMeasure P = reducedPalmMeasure Q) : P = Q := by
  have hVac : (P : Measure Configuration) {Configuration.empty} =
      (Q : Measure Configuration) {Configuration.empty} := by
    rw [vacuumMass_eq_one_sub_meanGap hSP hP hsP,
      vacuumMass_eq_one_sub_meanGap hSQ hQ hsQ, hPalm]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro B hB
  let F : Configuration → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hB
  calc
    (P : Measure Configuration) B = ∫⁻ γ, F γ ∂(P : Measure Configuration) := by
      simp [F, lintegral_indicator_const hB]
    _ = (P : Measure Configuration) {Configuration.empty} * F Configuration.empty +
        ∫⁻ η, palmOccupation F η ∂reducedPalmMeasure P := lintegral_palm_inversion hSP hP hsP hF
    _ = (Q : Measure Configuration) {Configuration.empty} * F Configuration.empty +
        ∫⁻ η, palmOccupation F η ∂reducedPalmMeasure Q := by rw [hVac, hPalm]
    _ = ∫⁻ γ, F γ ∂(Q : Measure Configuration) := (lintegral_palm_inversion hSQ hQ hsQ hF).symm
    _ = (Q : Measure Configuration) B := by simp [F, lintegral_indicator_const hB]

/-- Successor-cell times in the configuration-time product. -/
def occupationSet : Set (Configuration × ℝ) :=
  {p | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < p.1.successorGap}

private theorem measurableSet_occupationSet : MeasurableSet occupationSet :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd.ennreal_ofReal
      (Configuration.measurable_successorGap.comp measurable_fst))

/-- Insert the root and translate by an occupation time. -/
def restoreAt (p : Configuration × ℝ) : Configuration :=
  (Configuration.addOrigin p.1).translate p.2

private theorem measurable_restoreAt : Measurable restoreAt :=
  Configuration.measurable_translate_joint.comp
    ((Configuration.measurable_addOrigin.comp measurable_fst).prodMk measurable_snd)

/-- Palm law times Lebesgue measure restricted to successor cells. -/
def occupationBaseMeasure (P : PointProcess) : Measure (Configuration × ℝ) :=
  ((reducedPalmMeasure P).prod (volume : Measure ℝ)).restrict occupationSet

/-- The measure obtained by occupying every successor cell of the reduced Palm law. -/
def palmOccupationMeasure (P : PointProcess) : Measure Configuration :=
  (occupationBaseMeasure P).map restoreAt

theorem lintegral_palmOccupationMeasure (P : PointProcess) {F : Configuration → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ γ, F γ ∂palmOccupationMeasure P) = ∫⁻ η, palmOccupation F η ∂reducedPalmMeasure P := by
  rw [palmOccupationMeasure, lintegral_map' hF.aemeasurable measurable_restoreAt.aemeasurable,
    occupationBaseMeasure, ← lintegral_indicator measurableSet_occupationSet]
  have heq : occupationSet.indicator (fun p => F (restoreAt p)) =
      Configuration.occupationIntegrand F := by
    funext p
    by_cases hp : 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < p.1.successorGap
    · rw [indicator_of_mem (show p ∈ occupationSet from hp)]
      exact (ite_eq_left hp).symm
    · rw [indicator_of_notMem (show p ∉ occupationSet from hp)]
      exact (ite_eq_right hp).symm
  rw [heq, lintegral_prod (fun p => Configuration.occupationIntegrand F p)
    (Configuration.measurable_occupationIntegrand hF).aemeasurable]
  rfl

/-- Measure form of Palm inversion, retaining the possible vacuum atom. -/
theorem measure_palm_inversion {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (P : Measure Configuration) = (P : Measure Configuration) {Configuration.empty} •
      Measure.dirac Configuration.empty + palmOccupationMeasure P := by
  apply Measure.ext
  intro B hB
  let F : Configuration → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hB
  have h := lintegral_palm_inversion hS hP hs hF
  rw [← lintegral_palmOccupationMeasure P hF] at h
  simpa [F, lintegral_indicator_const hB, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' Configuration.empty hB, Pi.one_def] using h

private theorem occupationBaseMeasure_finite {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    IsFiniteMeasure (occupationBaseMeasure P) := by
  constructor
  have hm : occupationBaseMeasure P univ = ∫⁻ η, η.successorGap ∂reducedPalmMeasure P := by
    calc
      _ = palmOccupationMeasure P univ := by
        rw [palmOccupationMeasure, Measure.map_apply measurable_restoreAt MeasurableSet.univ,
          preimage_univ]
      _ = ∫⁻ η, palmOccupation (fun _ => 1) η ∂reducedPalmMeasure P := by
        simpa using lintegral_palmOccupationMeasure P (F := fun _ => 1) measurable_const
      _ = _ := lintegral_congr_ae ((reducedPalmMeasure_ae_gap hS).mono fun η hη =>
        palmOccupation_one_eq_gap η hη.2)
  rw [hm]
  exact meanGap_lt_top hS hP hs

private theorem integral_conditional_eq_interval (F : Configuration → ℝ) (η : Configuration)
    (hη : η.successorGap ≠ ⊤) :
    (∫ t : ℝ, (if 0 ≤ t ∧ ENNReal.ofReal t < η.successorGap
      then F ((Configuration.addOrigin η).translate t) else 0)) =
      ∫ t in Ico 0 η.successorGap.toReal, F ((Configuration.addOrigin η).translate t) := by
  have hcond (t : ℝ) : (0 ≤ t ∧ ENNReal.ofReal t < η.successorGap) ↔
      t ∈ Ico 0 η.successorGap.toReal := by
    constructor
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hη).mp hg⟩
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hη).mpr hg⟩
  rw [← integral_indicator measurableSet_Ico]
  congr 1
  funext t
  by_cases ht : t ∈ Ico 0 η.successorGap.toReal
  · rw [indicator_of_mem ht, ite_eq_left ((hcond t).mpr ht)]
  · rw [indicator_of_notMem ht, ite_eq_right (fun h => ht ((hcond t).mp h))]

theorem integral_palmOccupationMeasure {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {F : Configuration → ℝ} (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    (∫ γ, F γ ∂palmOccupationMeasure P) =
      ∫ η, ∫ t in Ico 0 η.successorGap.toReal,
        F ((Configuration.addOrigin η).translate t) ∂(volume : Measure ℝ) ∂reducedPalmMeasure P := by
  let := reducedPalmMeasure_isProbability P hP
  let := occupationBaseMeasure_finite hS hP hs
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  have hi : Integrable (fun p => F (restoreAt p)) (occupationBaseMeasure P) :=
    Integrable.of_bound (hF.comp measurable_restoreAt).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _ (mem_range_self _))
  have hi' : Integrable (occupationSet.indicator (fun p => F (restoreAt p)))
      ((reducedPalmMeasure P).prod (volume : Measure ℝ)) := by
    have hiOn : IntegrableOn (fun p => F (restoreAt p)) occupationSet
        ((reducedPalmMeasure P).prod (volume : Measure ℝ)) := hi
    exact hiOn.integrable_indicator measurableSet_occupationSet
  rw [palmOccupationMeasure, integral_map measurable_restoreAt.aemeasurable hF.aestronglyMeasurable,
    occupationBaseMeasure, ← integral_indicator measurableSet_occupationSet,
    integral_prod (f := fun p => occupationSet.indicator (fun p => F (restoreAt p)) p) hi']
  apply integral_congr_ae
  filter_upwards [reducedPalmMeasure_ae_gap hS] with η hη
  rw [← integral_conditional_eq_interval F η hη.2]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change occupationSet.indicator (fun p => F (restoreAt p)) (η, t) =
    (if 0 ≤ t ∧ ENNReal.ofReal t < η.successorGap
      then F ((Configuration.addOrigin η).translate t) else 0)
  by_cases ht : 0 ≤ t ∧ ENNReal.ofReal t < η.successorGap
  · rw [indicator_of_mem (show (η, t) ∈ occupationSet from ht), ite_eq_left ht]
    rfl
  · rw [indicator_of_notMem (show (η, t) ∉ occupationSet from ht), ite_eq_right ht]

/-- Equation (99), unit-intensity form, for every bounded Borel real test;
the vacuum coefficient is the actual mass of the empty configuration. -/
theorem integral_palm_inversion {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {F : Configuration → ℝ} (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    (∫ γ, F γ ∂(P : Measure Configuration)) =
      ((P : Measure Configuration) {Configuration.empty}).toReal * F Configuration.empty +
        ∫ η, ∫ t in Ico 0 η.successorGap.toReal,
          F ((Configuration.addOrigin η).translate t) ∂(volume : Measure ℝ) ∂reducedPalmMeasure P := by
  let := occupationBaseMeasure_finite hS hP hs
  have hoccFinite : IsFiniteMeasure (palmOccupationMeasure P) := by
    unfold palmOccupationMeasure
    infer_instance
  let : IsFiniteMeasure (palmOccupationMeasure P) := hoccFinite
  let c : ℝ≥0∞ := (P : Measure Configuration) {Configuration.empty}
  have hc : c ≠ ⊤ := measure_ne_top _ _
  let : IsFiniteMeasure (c • Measure.dirac Configuration.empty) :=
    ⟨by simpa [Measure.smul_apply, smul_eq_mul] using hc.lt_top⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  have hi (μ : Measure Configuration) [IsFiniteMeasure μ] : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun γ => hC _ (mem_range_self _))
  nth_rw 1 [measure_palm_inversion hS hP hs]
  rw [integral_add_measure (hi (c • Measure.dirac Configuration.empty)) (hi (palmOccupationMeasure P)),
    integral_smul_measure, integral_dirac' F Configuration.empty hF.stronglyMeasurable,
    integral_palmOccupationMeasure hS hP hs hF hB]
  rfl

theorem vacuumMassReal_eq_one_sub_meanGap {P : PointProcess} (hS : IsStationary P)
    (hP : UnitIntensity P) (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    ((P : Measure Configuration) {Configuration.empty}).toReal =
      1 - ∫ η, η.successorGap.toReal ∂reducedPalmMeasure P := by
  have hmean : (∫ η, η.successorGap.toReal ∂reducedPalmMeasure P) =
      (∫⁻ η, η.successorGap ∂reducedPalmMeasure P).toReal :=
    integral_toReal Configuration.measurable_successorGap.aemeasurable
      ((reducedPalmMeasure_ae_gap hS).mono fun _ hη => hη.2.lt_top)
  have hsum := congrArg ENNReal.toReal (vacuum_add_meanGap_eq_one hS hP hs)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (meanGap_lt_top hS hP hs).ne] at hsum
  simp only [ENNReal.toReal_one] at hsum
  rw [hmean]
  linarith

/-- The explicit mean-gap coefficient in the unit-intensity specialization of (99). -/
theorem integral_palm_inversion_eq99 {P : PointProcess} (hS : IsStationary P) (hP : UnitIntensity P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {F : Configuration → ℝ} (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    (∫ γ, F γ ∂(P : Measure Configuration)) =
      (1 - ∫ η, η.successorGap.toReal ∂reducedPalmMeasure P) * F Configuration.empty +
        ∫ η, ∫ t in Ico 0 η.successorGap.toReal,
          F ((Configuration.addOrigin η).translate t) ∂(volume : Measure ℝ) ∂reducedPalmMeasure P := by
  rw [← vacuumMassReal_eq_one_sub_meanGap hS hP hs]
  exact integral_palm_inversion hS hP hs hF hB

end
end SineBetaDLR

end
