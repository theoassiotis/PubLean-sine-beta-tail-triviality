module

public import SineBetaMom.ProbabilityRecouplingCells
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The uniform probability on the half-open unit interval, represented on
the real line. -/
noncomputable def probabilityRecouplingUniformLaw : Measure ℝ :=
  volume.restrict (Ico 0 1)

instance isProbabilityMeasure_probabilityRecouplingUniformLaw :
    IsProbabilityMeasure probabilityRecouplingUniformLaw := by
  constructor
  simp [probabilityRecouplingUniformLaw, Real.volume_Ico]

private theorem measureReal_binaryPrefixCell_children (ν : Measure (ℕ → Bool))
    [IsFiniteMeasure ν] (p : List Bool) :
    ν.real (binaryPrefixCell (false :: p)) + ν.real (binaryPrefixCell (true :: p)) =
      ν.real (binaryPrefixCell p) := by
  rw [← measureReal_union (binaryPrefixCell_children_disjoint p)
    (measurableSet_binaryPrefixCell _), binaryPrefixCell_children_union]

/-- The left endpoint of the interval assigned to a binary prefix. -/
noncomputable def binaryCodeLeft (ν : Measure (ℕ → Bool)) : List Bool → ℝ
  | [] => 0
  | false :: p => binaryCodeLeft ν p
  | true :: p => binaryCodeLeft ν p + ν.real (binaryPrefixCell (false :: p))

noncomputable def binaryCodeSplit (ν : Measure (ℕ → Bool)) (p : List Bool) : ℝ :=
  binaryCodeLeft ν p + ν.real (binaryPrefixCell (false :: p))

noncomputable def binaryCodeRight (ν : Measure (ℕ → Bool)) (p : List Bool) : ℝ :=
  binaryCodeLeft ν p + ν.real (binaryPrefixCell p)

/-- Half-open intervals have exact cell mass under the uniform law. A
zero-mass cell has an empty interval. -/
noncomputable def binaryCodeInterval (ν : Measure (ℕ → Bool)) (p : List Bool) : Set ℝ :=
  Ico (binaryCodeLeft ν p) (binaryCodeRight ν p)

private theorem binaryCodeInterval_nil (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν] :
    binaryCodeInterval ν [] = Ico 0 1 := by
  simp [binaryCodeInterval, binaryCodeLeft, binaryCodeRight, binaryPrefixCell, measureReal_def]

private theorem binaryCodeInterval_false (ν : Measure (ℕ → Bool)) (p : List Bool) :
    binaryCodeInterval ν (false :: p) = Ico (binaryCodeLeft ν p) (binaryCodeSplit ν p) := rfl

private theorem binaryCodeInterval_true (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν] (p : List Bool) :
    binaryCodeInterval ν (true :: p) = Ico (binaryCodeSplit ν p) (binaryCodeRight ν p) := by
  unfold binaryCodeInterval binaryCodeRight
  change Ico (binaryCodeSplit ν p) (binaryCodeSplit ν p + ν.real (binaryPrefixCell (true :: p))) = _
  unfold binaryCodeSplit
  rw [add_assoc, measureReal_binaryPrefixCell_children]

private theorem binaryCodeInterval_cons_subset (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (b : Bool) (p : List Bool) : binaryCodeInterval ν (b :: p) ⊆ binaryCodeInterval ν p := by
  have hLeft : binaryCodeLeft ν p ≤ binaryCodeSplit ν p :=
    le_add_of_nonneg_right measureReal_nonneg
  have hRight : binaryCodeSplit ν p ≤ binaryCodeRight ν p := by
    unfold binaryCodeSplit binaryCodeRight
    rw [← measureReal_binaryPrefixCell_children ν p, ← add_assoc]
    exact le_add_of_nonneg_right measureReal_nonneg
  cases b
  · rw [binaryCodeInterval_false, binaryCodeInterval]
    exact Ico_subset_Ico le_rfl hRight
  · rw [binaryCodeInterval_true, binaryCodeInterval]
    exact Ico_subset_Ico hLeft le_rfl

theorem binaryCodeInterval_subset_unit (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν]
    (p : List Bool) : binaryCodeInterval ν p ⊆ Ico 0 1 := by
  induction p with
  | nil => rw [binaryCodeInterval_nil]
  | cons b p ih => exact (binaryCodeInterval_cons_subset ν b p).trans ih

noncomputable def sampledBinaryPrefix (ν : Measure (ℕ → Bool)) (u : ℝ) : ℕ → List Bool
  | 0 => []
  | n+1 =>
      if u < binaryCodeSplit ν (sampledBinaryPrefix ν u n)
      then false :: sampledBinaryPrefix ν u n
      else true :: sampledBinaryPrefix ν u n

/-- The binary code selected by repeatedly splitting its current interval
in the proportions of the child cells. -/
noncomputable def sampledBinaryCode (ν : Measure (ℕ → Bool)) (u : ℝ) (n : ℕ) : Bool :=
  if u < binaryCodeSplit ν (sampledBinaryPrefix ν u n) then false else true

private theorem binaryPrefix_sampledBinaryCode (ν : Measure (ℕ → Bool)) (u : ℝ) (n : ℕ) :
    binaryPrefix (sampledBinaryCode ν u) n = sampledBinaryPrefix ν u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binaryPrefix, sampledBinaryCode, sampledBinaryPrefix, ih]
    split <;> rfl

theorem measurable_sampledBinaryCode (ν : Measure (ℕ → Bool)) : Measurable (sampledBinaryCode ν) := by
  let : MeasurableSpace (List Bool) := ⊤
  have hSplit : Measurable (binaryCodeSplit ν) := measurable_of_countable _
  have hPrefix (n : ℕ) : Measurable (fun u => sampledBinaryPrefix ν u n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact Measurable.ite (measurableSet_lt measurable_id (hSplit.comp ih))
        ((measurable_of_countable (List.cons false)).comp ih)
        ((measurable_of_countable (List.cons true)).comp ih)
  exact Measurable.of_eval fun n => Measurable.ite
    (measurableSet_lt measurable_id (hSplit.comp (hPrefix n))) measurable_const measurable_const

/-- An input in the unit interval selects the given prefix exactly when
it lies in that prefix's assigned interval. -/
theorem sampledBinaryCode_mem_cell_iff (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (p : List Bool) :
    sampledBinaryCode ν u ∈ binaryPrefixCell p ↔ u ∈ binaryCodeInterval ν p := by
  induction p with
  | nil => simp only [binaryPrefixCell, mem_univ, binaryCodeInterval_nil, true_iff]; exact hu
  | cons b p ih =>
    have hP (h : sampledBinaryCode ν u ∈ binaryPrefixCell p) :
        sampledBinaryPrefix ν u p.length = p :=
      (binaryPrefix_sampledBinaryCode ν u p.length).symm.trans (mem_binaryPrefixCell.mp h)
    change (sampledBinaryCode ν u ∈ binaryPrefixCell p ∧ sampledBinaryCode ν u p.length = b) ↔ _
    constructor
    · rintro ⟨hCell,hBit⟩
      have huP := ih.mp hCell
      have h := hP hCell
      have hBit' : (if u < binaryCodeSplit ν p then false else true) = b := by
        simpa only [sampledBinaryCode,h] using hBit
      rcases lt_or_ge u (binaryCodeSplit ν p) with hL | hR
      · rw [ite_eq_left hL] at hBit'
        rw [← hBit', binaryCodeInterval_false]
        exact ⟨huP.1,hL⟩
      · rw [ite_eq_right (not_lt_of_ge hR)] at hBit'
        rw [← hBit', binaryCodeInterval_true]
        exact ⟨hR,huP.2⟩
    · intro hI
      have hCell := ih.mpr (binaryCodeInterval_cons_subset ν b p hI)
      refine ⟨hCell,?_⟩
      unfold sampledBinaryCode
      rw [hP hCell]
      cases b
      · rw [binaryCodeInterval_false] at hI
        exact ite_eq_left hI.2
      · rw [binaryCodeInterval_true] at hI
        exact ite_eq_right (not_lt_of_ge hI.1)

/-- The uniform sampling map has exactly the measure used to assign the
binary prefix intervals. -/
theorem map_sampledBinaryCode (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν] :
    probabilityRecouplingUniformLaw.map (sampledBinaryCode ν) = ν := by
  apply measure_eq_of_binaryPrefixCell
  intro p
  have hMeas := measurable_sampledBinaryCode ν (measurableSet_binaryPrefixCell p)
  have hEq : (sampledBinaryCode ν) ⁻¹' binaryPrefixCell p ∩ Ico 0 1 =
      binaryCodeInterval ν p := by
    ext x
    constructor
    · rintro ⟨hCode,hUnit⟩
      exact (sampledBinaryCode_mem_cell_iff ν hUnit p).mp hCode
    · intro hInt
      have hUnit := binaryCodeInterval_subset_unit ν p hInt
      exact ⟨(sampledBinaryCode_mem_cell_iff ν hUnit p).mpr hInt,hUnit⟩
  rw [Measure.map_apply (measurable_sampledBinaryCode ν) (measurableSet_binaryPrefixCell p),
    probabilityRecouplingUniformLaw, Measure.restrict_apply hMeas, hEq, binaryCodeInterval,
    binaryCodeRight, Real.volume_Ico, add_sub_cancel_left, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-- Convergence of all prefix masses makes the coupled codes eventually
agree at every fixed finite depth, on one almost-sure event. -/
theorem ae_sampledBinaryCode_prefix_eventually_eq
    (ν : ℕ → Measure (ℕ → Bool)) (ν₀ : Measure (ℕ → Bool))
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν₀]
    (hMass : ∀ p, Tendsto (fun n => (ν n).real (binaryPrefixCell p)) atTop
      (𝓝 (ν₀.real (binaryPrefixCell p)))) :
    ∀ᵐ u ∂probabilityRecouplingUniformLaw, ∀ k : ℕ, ∀ᶠ n in atTop,
      binaryPrefix (sampledBinaryCode (ν n) u) k = binaryPrefix (sampledBinaryCode ν₀ u) k := by
  have hLeft (p : List Bool) : Tendsto (fun n => binaryCodeLeft (ν n) p) atTop
      (𝓝 (binaryCodeLeft ν₀ p)) := by
    induction p with
    | nil => exact tendsto_const_nhds
    | cons b p ih =>
      cases b
      · exact ih
      · exact ih.add (hMass (false :: p))
  have hRight (p : List Bool) : Tendsto (fun n => binaryCodeRight (ν n) p) atTop
      (𝓝 (binaryCodeRight ν₀ p)) := (hLeft p).add (hMass p)
  have hNull (x : ℝ) : probabilityRecouplingUniformLaw {x} = 0 := by
    apply le_antisymm _ (zero_le)
    exact (Measure.restrict_le_self (s := Ico 0 1) (μ := (volume : Measure ℝ)) {x}).trans_eq
      (measure_singleton x)
  have hSafe : ∀ᵐ u ∂probabilityRecouplingUniformLaw, ∀ p : List Bool, u ≠ binaryCodeLeft ν₀ p := by
    apply ae_all_iff.mpr
    intro p
    exact (measure_eq_zero_iff_ae_notMem.mp (hNull _)).mono fun _ h => h
  filter_upwards [hSafe, ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0 : ℝ)) (b := 1))]
    with u hs hu k
  let p := binaryPrefix (sampledBinaryCode ν₀ u) k
  have hp : p.length = k := binaryPrefix_length _ _
  have hν : sampledBinaryCode ν₀ u ∈ binaryPrefixCell p := mem_binaryPrefixCell.mpr (by rw [hp])
  have huI := (sampledBinaryCode_mem_cell_iff ν₀ hu p).mp hν
  have hLt : binaryCodeLeft ν₀ p < u := lt_of_le_of_ne huI.1 (hs p).symm
  filter_upwards [(hLeft p).eventually_lt_const hLt, (hRight p).eventually_const_lt huI.2]
    with n hnLeft hnRight
  have hN := (sampledBinaryCode_mem_cell_iff (ν n) hu p).mpr ⟨hnLeft.le,hnRight⟩
  have hEq := mem_binaryPrefixCell.mp hN
  rwa [hp] at hEq

end SineBetaMom

end
