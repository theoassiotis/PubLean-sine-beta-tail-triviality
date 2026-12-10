module

public import SineBetaDLR.CircularLift
public import SineBetaDLR.ReducedPalm
public import SineBetaDLR.FiniteConfigurations
public import Mathlib.Data.Finset.Card

@[expose] public section

open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace SineBetaDLR
noncomputable section

/-- Coordinates of the copies of a tuple rooted at `J`. Indices are zero based. -/
def periodicRootCoordinate {n : ℕ} (u : Fin n → ℝ) (J : Fin n)
    (a : ℤ × Fin n) : ℝ := u a.2 - u J + (a.1 : ℝ) * n

/-- The reduced periodic atoms in a closed window, retaining their indices.
When `n > 2R`, the three displayed periods contain every atom in the window. -/
def periodicRootWindowIndices {n : ℕ} (u : Fin n → ℝ) (J : Fin n) (R : ℝ) :
    Finset (ℤ × Fin n) :=
  ((Finset.Icc (-1 : ℤ) 1).product Finset.univ).filter fun a =>
    a ≠ (0, J) ∧ periodicRootCoordinate u J a ∈ Icc (-R) R

theorem mem_periodicRootWindowIndices {n : ℕ} (u : Fin n → ℝ) (J : Fin n)
    (R : ℝ) (a : ℤ × Fin n) :
    a ∈ periodicRootWindowIndices u J R ↔
      (-1 ≤ a.1 ∧ a.1 ≤ 1) ∧ a ≠ (0, J) ∧
        periodicRootCoordinate u J a ∈ Icc (-R) R := by
  simp [periodicRootWindowIndices, and_assoc]

/-- Distinct period/rank indices describe distinct atoms for a sorted tuple in
a half-open period. Thus indexed local counts are particle counts. -/
theorem periodicRootCoordinate_injective {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n) (J : Fin n) :
    Function.Injective (periodicRootCoordinate u J) := by
  have hn : (0 : ℝ) < n := (hbox J).1.trans_lt (hbox J).2
  rintro ⟨q, i⟩ ⟨r, j⟩ he
  have hqr : q = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : q + 1 ≤ r := by omega
      have hiR : (q : ℝ) + 1 ≤ r := by exact_mod_cast hi
      have hm := mul_le_mul_of_nonneg_right hiR hn.le
      dsimp [periodicRootCoordinate] at he
      nlinarith [(hbox i).2, (hbox j).1]
    · have hi : r + 1 ≤ q := by omega
      have hiR : (r : ℝ) + 1 ≤ q := by exact_mod_cast hi
      have hm := mul_le_mul_of_nonneg_right hiR hn.le
      dsimp [periodicRootCoordinate] at he
      nlinarith [(hbox j).2, (hbox i).1]
  subst r
  have hij : i = j := hu.injective (by dsimp [periodicRootCoordinate] at he; linarith)
  subst j
  rfl

/-- The cut-rank event of equation (89), expressed with zero-based ranks. -/
def badCutRootRanks (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun J => J.val ≤ k ∨ n ≤ J.val + k + 1

theorem not_mem_badCutRootRanks_iff {n k : ℕ} (J : Fin n) :
    J ∉ badCutRootRanks n k ↔ k < J.val ∧ J.val + k + 1 < n := by
  simp [badCutRootRanks, not_or]

/-- The counting form of (89); dividing by `n` gives the uniform-root bound. -/
theorem card_badCutRootRanks_le (n k : ℕ) : (badCutRootRanks n k).card ≤ 2 * (k + 1) := by
  let lo : Finset (Fin n) := Finset.univ.filter fun J => J.val ≤ k
  let hi : Finset (Fin n) := Finset.univ.filter fun J => n ≤ J.val + k + 1
  have heq : badCutRootRanks n k = lo ∪ hi := by
    ext J
    simp [badCutRootRanks, lo, hi]
  have hlo : lo.card ≤ k + 1 := by
    have h := Finset.card_le_card_of_injOn (fun J : Fin n => J.val)
      (s := lo) (t := Finset.range (k + 1)) ?_ ?_
    · simpa using h
    · intro J hJ
      have hj : J.val ≤ k := (Finset.mem_filter.mp hJ).2
      simpa only [Finset.mem_coe, Finset.mem_range] using (by omega : J.val < k + 1)
    · intro a _ b _ hab
      exact Fin.ext hab
  have hhi : hi.card ≤ k + 1 := by
    have h := Finset.card_le_card_of_injOn (fun J : Fin n => n - 1 - J.val)
      (s := hi) (t := Finset.range (k + 1)) ?_ ?_
    · simpa using h
    · intro J hJ
      have hj : n ≤ J.val + k + 1 := (Finset.mem_filter.mp hJ).2
      have hjn := J.isLt
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro a _ b _ hab
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      change n - 1 - a.val = n - 1 - b.val at hab
      omega
  rw [heq]
  exact (Finset.card_union_le lo hi).trans (by omega)

/-- Equation (91): only the immediately adjacent periods can wrap into a
window shorter than a half period, with the indicated rank and sign. -/
theorem periodicRootCoordinate_wrapped_cases {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J i : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {q : ℤ} (hq : q ≠ 0)
    (hw : periodicRootCoordinate u J (q, i) ∈ Icc (-R) R) :
    (q = 1 ∧ i < J ∧ periodicRootCoordinate u J (q, i) ∈ Ioc 0 R) ∨
      (q = -1 ∧ J < i ∧ periodicRootCoordinate u J (q, i) ∈ Ico (-R) 0) := by
  have hn : (0 : ℝ) < n := by linarith
  have hdiff : -(n : ℝ) < u i - u J ∧ u i - u J < n := by
    constructor <;> linarith [(hbox i).1, (hbox i).2, (hbox J).1, (hbox J).2]
  have hqlo : -1 ≤ q := by
    by_contra h
    have hq' : q ≤ -2 := by omega
    have hqR : (q : ℝ) ≤ -2 := by exact_mod_cast hq'
    have hm := mul_le_mul_of_nonneg_right hqR hn.le
    dsimp [periodicRootCoordinate] at hw
    linarith [hw.1, hdiff.2]
  have hqhi : q ≤ 1 := by
    by_contra h
    have hq' : 2 ≤ q := by omega
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq'
    have hm := mul_le_mul_of_nonneg_right hqR hn.le
    dsimp [periodicRootCoordinate] at hw
    linarith [hw.2, hdiff.1]
  have hcases : q = 1 ∨ q = -1 := by omega
  rcases hcases with rfl | rfl
  · left
    refine ⟨rfl, ?_, ?_⟩
    · by_contra h
      have hle : u J ≤ u i := hu.monotone (le_of_not_gt h)
      dsimp [periodicRootCoordinate] at hw
      norm_num at hw
      linarith [hw.2]
    · dsimp [periodicRootCoordinate] at hw ⊢
      norm_num at hw ⊢
      exact ⟨by linarith [hdiff.1], hw.2⟩
  · right
    refine ⟨rfl, ?_, ?_⟩
    · by_contra h
      have hle : u i ≤ u J := hu.monotone (le_of_not_gt h)
      dsimp [periodicRootCoordinate] at hw
      norm_num at hw
      linarith [hw.1]
    · dsimp [periodicRootCoordinate] at hw ⊢
      norm_num at hw ⊢
      exact ⟨hw.1, by linarith [hdiff.2]⟩

/-- A positive wrapped atom forces all ordinary successors into the window. -/
theorem ordinary_successor_mem_window_of_wrapped {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J i : Fin n) {R : ℝ} (_hR : 0 ≤ R)
    (hw : periodicRootCoordinate u J (1, i) ≤ R)
    {j : Fin n} (hj : J < j) :
    (0, j) ∈ periodicRootWindowIndices u J R := by
  apply (mem_periodicRootWindowIndices u J R (0, j)).mpr
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have he : j = J := congrArg Prod.snd h
    exact (ne_of_gt hj) he
  · have hlo := hu hj
    have hhi := (hbox j).2
    have hi0 := (hbox i).1
    dsimp [periodicRootCoordinate] at hw ⊢
    norm_num at hw ⊢
    constructor <;> linarith

/-- A negative wrapped atom forces all ordinary predecessors into the window. -/
theorem ordinary_predecessor_mem_window_of_wrapped {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J i : Fin n) {R : ℝ} (_hR : 0 ≤ R)
    (hw : -R ≤ periodicRootCoordinate u J (-1, i))
    {j : Fin n} (hj : j < J) :
    (0, j) ∈ periodicRootWindowIndices u J R := by
  apply (mem_periodicRootWindowIndices u J R (0, j)).mpr
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have he : j = J := congrArg Prod.snd h
    exact (ne_of_lt hj) he
  · have hhi := hu hj
    have hj0 := (hbox j).1
    have hin := (hbox i).2
    dsimp [periodicRootCoordinate] at hw ⊢
    norm_num at hw ⊢
    constructor <;> linarith

/-- The two cut-rank conditions and a local count bound exclude every wrapped
atom. The conditions are `k+1 < J` and `J < n-k` in one-based indexing. -/
theorem periodicRootCoordinate_period_eq_zero {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {k : ℕ} (hleft : k < J.val) (hright : J.val + k + 1 < n)
    (hcount : (periodicRootWindowIndices u J R).card ≤ k)
    {q : ℤ} {i : Fin n}
    (hw : periodicRootCoordinate u J (q, i) ∈ Icc (-R) R) : q = 0 := by
  by_contra hq
  rcases periodicRootCoordinate_wrapped_cases u hu hbox J i hR hnR hq hw with
    ⟨rfl, _, hpos⟩ | ⟨rfl, _, hneg⟩
  · let f : Fin (k + 1) → ℤ × Fin n := fun t =>
      (0, ⟨J.val + 1 + t.val, by have ht := t.isLt; omega⟩)
    have hf : Set.MapsTo f (↑(Finset.univ : Finset (Fin (k + 1))))
        (↑(periodicRootWindowIndices u J R)) := by
      intro t _
      apply ordinary_successor_mem_window_of_wrapped u hu hbox J i hR hpos.2
      change J.val < J.val + 1 + t.val
      omega
    have hinj : Set.InjOn f (↑(Finset.univ : Finset (Fin (k + 1)))) := by
      intro a _ b _ hab
      have he := congrArg (fun z : ℤ × Fin n => z.2.val) hab
      apply Fin.ext
      dsimp [f] at he
      omega
    have hc := Finset.card_le_card_of_injOn f hf hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  · let f : Fin (k + 1) → ℤ × Fin n := fun t =>
      (0, ⟨t.val, by have ht := t.isLt; have hj := J.isLt; omega⟩)
    have hf : Set.MapsTo f (↑(Finset.univ : Finset (Fin (k + 1))))
        (↑(periodicRootWindowIndices u J R)) := by
      intro t _
      apply ordinary_predecessor_mem_window_of_wrapped u hu hbox J i hR hneg.1
      change t.val < J.val
      have ht := t.isLt
      omega
    have hinj : Set.InjOn f (↑(Finset.univ : Finset (Fin (k + 1)))) := by
      intro a _ b _ hab
      exact Fin.ext (congrArg (fun z : ℤ × Fin n => z.2.val) hab)
    have hc := Finset.card_le_card_of_injOn f hf hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega

/-- The full indexed restriction identity behind equation (90). This statement
quantifies over every integer period, rather than only three selected copies. -/
theorem periodicRootWindow_iff_ordinary {n : ℕ} (u : Fin n → ℝ)
    (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {k : ℕ} (hleft : k < J.val) (hright : J.val + k + 1 < n)
    (hcount : (periodicRootWindowIndices u J R).card ≤ k) (a : ℤ × Fin n) :
    (a ≠ (0, J) ∧ periodicRootCoordinate u J a ∈ Icc (-R) R) ↔
      a.1 = 0 ∧ a.2 ≠ J ∧ u a.2 - u J ∈ Icc (-R) R := by
  rcases a with ⟨q, i⟩
  constructor
  · rintro ⟨hne, hw⟩
    have hq := periodicRootCoordinate_period_eq_zero u hu hbox J hR hnR
      hleft hright hcount hw
    subst q
    simpa [periodicRootCoordinate] using And.intro hne hw
  · rintro ⟨rfl, hne, hw⟩
    simpa [periodicRootCoordinate] using And.intro hne hw

private theorem latticeConfiguration_restrict_of_no_wrap (p : ℝ) (hp : 0 < p)
    (x : ℝ) {W : Set ℝ} (hW : MeasurableSet W)
    (hno : ∀ q : ℤ, x + (q : ℝ) * p ∈ W → q = 0) :
    (latticeConfiguration p hp x).measure.restrict W = (Measure.dirac x).restrict W := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  change (Measure.count : Measure ℤ).map (fun q : ℤ => x + (q : ℝ) * p) (s ∩ W) = _
  rw [Measure.map_apply (measurable_of_countable _) (hs.inter hW)]
  by_cases hx : x ∈ s ∩ W
  · have he : (fun q : ℤ => x + (q : ℝ) * p) ⁻¹' (s ∩ W) = {0} := by
      ext q
      constructor
      · intro hq
        exact hno q hq.2
      · intro hq
        have hq0 : q = 0 := hq
        subst q
        simpa using hx
    rw [he]
    simp [Measure.dirac_apply' x (hs.inter hW), hx]
  · have he : (fun q : ℤ => x + (q : ℝ) * p) ⁻¹' (s ∩ W) = ∅ := by
      ext q
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hq
      have hq0 := hno q hq.2
      subst q
      exact hx (by simpa using hq)
    rw [he]
    simp [Measure.dirac_apply' x (hs.inter hW), hx]

/-- Equality of the ordinary and periodic rooted tuple measures in the window,
before removing their common atom at zero. -/
theorem periodicOfTuple_rooted_restrict_eq_of_count {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {k : ℕ} (hleft : k < J.val) (hright : J.val + k + 1 < n)
    (hcount : (periodicRootWindowIndices u J R).card ≤ k) :
    ((periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).translate (u J)).measure.restrict
        (Icc (-R) R) =
      (Configuration.ofTuple (fun i => u i - u J)).measure.restrict (Icc (-R) R) := by
  rw [periodicOfTuple_translate]
  have hi (i : Fin n) :
      (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u i - u J)).measure.restrict
          (Icc (-R) R) = (Measure.dirac (u i - u J)).restrict (Icc (-R) R) := by
    apply latticeConfiguration_restrict_of_no_wrap _ _ _ measurableSet_Icc
    intro q hw
    exact periodicRootCoordinate_period_eq_zero u hu hbox J hR hnR hleft hright hcount hw
  ext s hs
  change (∑ i, (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u i - u J)).measure).restrict
      (Icc (-R) R) s = (∑ i, Measure.dirac (u i - u J)).restrict (Icc (-R) R) s
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Measure.restrict_apply hs] using congrArg (fun μ : Measure ℝ => μ s) (hi i)

private theorem ofTuple_translate {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    (Configuration.ofTuple u).translate t = Configuration.ofTuple (fun i => u i - t) := by
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (u i)).map (fun x : ℝ => x - t) = _
  rw [Measure.map_finset_sum (f := fun x : ℝ => x - t)
    (measurable_id.sub_const t).aemeasurable]
  simp only [Measure.map_dirac' (f := fun x : ℝ => x - t) (measurable_id.sub_const t)]
  rfl

private theorem one_le_ofTuple_singleton {n : ℕ} (u : Fin n → ℝ) (J : Fin n) :
    1 ≤ (Configuration.ofTuple u).measure {u J} := by
  change 1 ≤ (∑ i, Measure.dirac (u i)) {u J}
  rw [Measure.finsetSum_apply]
  have h := Finset.single_le_sum (f := fun i : Fin n => (Measure.dirac (u i)) {u J})
    (fun _ _ => bot_le) (Finset.mem_univ J)
  simpa using h

private theorem one_le_periodicOfTuple_singleton {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (J : Fin n) :
    1 ≤ (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).measure {u J} := by
  have hlat : 1 ≤ (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u J)).measure {u J} := by
    change 1 ≤ (Measure.count : Measure ℤ).map (fun q : ℤ => u J + (q : ℝ) * n) {u J}
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hsub : ({0} : Set ℤ) ⊆ (fun q : ℤ => u J + (q : ℝ) * n) ⁻¹' {u J} := by
      intro q hq
      have hq0 : q = 0 := hq
      subst q
      simp
    simpa using (measure_mono hsub : (Measure.count : Measure ℤ) {0} ≤ _)
  change 1 ≤ (∑ i, (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u i)).measure) {u J}
  rw [Measure.finsetSum_apply]
  exact hlat.trans (Finset.single_le_sum
    (f := fun i : Fin n => (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u i)).measure {u J})
    (fun _ _ => bot_le) (Finset.mem_univ J))

private theorem one_le_periodicOfTuple_shift_singleton {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (i : Fin n) (q : ℤ) :
    1 ≤ (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).measure {u i + (q : ℝ) * n} := by
  have hlat : 1 ≤ (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u i)).measure
      {u i + (q : ℝ) * n} := by
    change 1 ≤ (Measure.count : Measure ℤ).map (fun r : ℤ => u i + (r : ℝ) * n)
      {u i + (q : ℝ) * n}
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hsub : ({q} : Set ℤ) ⊆ (fun r : ℤ => u i + (r : ℝ) * n) ⁻¹'
        {u i + (q : ℝ) * n} := by
      intro r hr
      have hrq : r = q := hr
      subst r
      rfl
    simpa using (measure_mono hsub : (Measure.count : Measure ℤ) {q} ≤ _)
  change 1 ≤ (∑ j, (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u j)).measure)
    {u i + (q : ℝ) * n}
  rw [Measure.finsetSum_apply]
  exact hlat.trans (Finset.single_le_sum
    (f := fun j : Fin n => (latticeConfiguration (n : ℝ) (Nat.cast_pos.mpr hn) (u j)).measure
      {u i + (q : ℝ) * n}) (fun _ _ => bot_le) (Finset.mem_univ i))

private theorem one_le_reducedRoot_periodic_coordinate {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) (a : ℤ × Fin n) (ha : a ≠ (0, J)) :
    1 ≤ (Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)).measure
        {periodicRootCoordinate u J a} := by
  have hp := one_le_periodicOfTuple_singleton hn u J
  have hxne : u a.2 + (a.1 : ℝ) * n ≠ u J := by
    intro he
    apply ha
    apply periodicRootCoordinate_injective u hu hbox J
    dsimp [periodicRootCoordinate]
    norm_num
    linarith
  have ht := Configuration.translate_singleton_mass
    ((periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).eraseAtom (u J))
    (u J) (u a.2 + (a.1 : ℝ) * n)
  rw [show u a.2 + (a.1 : ℝ) * n - u J = periodicRootCoordinate u J a by
    dsimp [periodicRootCoordinate]; ring] at ht
  change 1 ≤ (((periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).eraseAtom (u J)).translate
    (u J)).measure {periodicRootCoordinate u J a}
  rw [ht]
  dsimp only [Configuration.eraseAtom]
  rw [ite_eq_left hp, Measure.sub_apply (measurableSet_singleton _)
    (Configuration.dirac_le_of_one_le_singleton _ hp)]
  have hdirac : (Measure.dirac (u J)) {u a.2 + (a.1 : ℝ) * n} = 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hxne]
  rw [hdirac, tsub_zero]
  exact one_le_periodicOfTuple_shift_singleton hn u a.2 a.1

/-- The indexed local count is bounded by the actual reduced periodic particle
count. This supplies the probabilistic hypothesis used in Lemma 8.5. -/
theorem card_periodicRootWindowIndices_le_count {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) (R : ℝ) :
    (periodicRootWindowIndices u J R).card ≤
      (Configuration.reducedRoot
        (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)).count (Icc (-R) R) := by
  let γ := Configuration.reducedRoot
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)
  let X := (periodicRootWindowIndices u J R).image (periodicRootCoordinate u J)
  have hcard : X.card = (periodicRootWindowIndices u J R).card :=
    Finset.card_image_of_injective _ (periodicRootCoordinate_injective u hu hbox J)
  have hX : (X : Set ℝ) ⊆ Icc (-R) R := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ((mem_periodicRootWindowIndices u J R a).mp ha).2.2
  have hatom : ∀ x ∈ X, 1 ≤ γ.measure {x} := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact one_le_reducedRoot_periodic_coordinate hn u hu hbox J a
      ((mem_periodicRootWindowIndices u J R a).mp ha).2.1
  have hle : (X.card : ℝ≥0∞) ≤ γ.measure (X : Set ℝ) := by
    rw [← sum_measure_singleton]
    simpa using Finset.sum_le_sum (fun x hx => hatom x hx)
  have hbound := hle.trans (measure_mono hX)
  rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hcard] at hbound
  exact_mod_cast hbound

/-- Equation (90) for the actual reduced rooted configurations: the ordinary
finite tuple and its infinite periodic continuation agree on `[-R,R]`. -/
theorem reducedRoot_periodicOfTuple_restrict_eq_of_indexed_count {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {k : ℕ} (hleft : k < J.val) (hright : J.val + k + 1 < n)
    (hcount : (periodicRootWindowIndices u J R).card ≤ k) :
    (Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)).measure.restrict (Icc (-R) R) =
      (Configuration.reducedRoot (Configuration.ofTuple u, u J)).measure.restrict (Icc (-R) R) := by
  have hp := one_le_periodicOfTuple_singleton hn u J
  have ho := one_le_ofTuple_singleton u J
  have hpt := Configuration.translate_singleton_mass
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u) (u J) (u J)
  have hot := Configuration.translate_singleton_mass (Configuration.ofTuple u) (u J) (u J)
  simp only [sub_self] at hpt hot
  have hp0 : 1 ≤ ((periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).translate (u J)).measure {0} := by
    rw [hpt]
    exact hp
  have ho0 : 1 ≤ ((Configuration.ofTuple u).translate (u J)).measure {0} := by
    rw [hot]
    exact ho
  have hep := Configuration.eraseAtom_translate_of_atom
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u) (u J) hp
  have heo := Configuration.eraseAtom_translate_of_atom (Configuration.ofTuple u) (u J) ho
  simp only [sub_self] at hep heo
  change (((periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u).eraseAtom (u J)).translate
    (u J)).measure.restrict _ = (((Configuration.ofTuple u).eraseAtom (u J)).translate
    (u J)).measure.restrict _
  rw [← hep, ← heo]
  dsimp only [Configuration.eraseAtom]
  rw [ite_eq_left hp0, ite_eq_left ho0,
    Measure.restrict_sub_eq_restrict_sub_restrict measurableSet_Icc,
    Measure.restrict_sub_eq_restrict_sub_restrict measurableSet_Icc,
    ofTuple_translate]
  rw [periodicOfTuple_rooted_restrict_eq_of_count hn u hu hbox J hR hnR hleft hright hcount]

/-- The finite wrapping lemma in the paper's particle-count form. No wrapped
periodic atom can enter the window when the root avoids both cut ranks and the
reduced periodic window contains at most `k` particles. -/
theorem reducedRoot_periodicOfTuple_restrict_eq {n : ℕ} (hn : 0 < n)
    (u : Fin n → ℝ) (hu : StrictMono u) (hbox : ∀ i, u i ∈ Ico (0 : ℝ) n)
    (J : Fin n) {R : ℝ} (hR : 0 ≤ R) (hnR : 2 * R < n)
    {k : ℕ} (hleft : k < J.val) (hright : J.val + k + 1 < n)
    (hcount : (Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)).count (Icc (-R) R) ≤ k) :
    (Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn) u, u J)).restrict
        (Icc (-R) R) measurableSet_Icc =
      (Configuration.reducedRoot (Configuration.ofTuple u, u J)).restrict
        (Icc (-R) R) measurableSet_Icc := by
  apply Configuration.ext_measure
  exact reducedRoot_periodicOfTuple_restrict_eq_of_indexed_count hn u hu hbox J hR hnR
    hleft hright ((card_periodicRootWindowIndices_le_count hn u hu hbox J R).trans hcount)

/-- The uniform distribution on the finite set of possible roots. -/
def uniformRootRankMeasure (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformRootRankMeasure_probability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformRootRankMeasure n) := by
  constructor
  rw [uniformRootRankMeasure, Measure.smul_apply, smul_eq_mul]
  have hc : (Measure.count : Measure (Fin n)) univ = n := by
    simp
  rw [hc]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by finiteness)

/-- Equation (89), conditionally on the tuple: the cut event has uniform-root
probability at most `2(k+1)/n`, including overlapping cut neighbourhoods. -/
theorem uniformRootRankMeasure_badCutRootRanks_le (n k : ℕ) :
    uniformRootRankMeasure n (badCutRootRanks n k : Set (Fin n)) ≤
      ((2 * (k + 1) : ℕ) : ℝ≥0∞) / n := by
  rw [uniformRootRankMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset]
  have hc : ((badCutRootRanks n k).card : ℝ≥0∞) ≤ ((2 * (k + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_badCutRootRanks_le n k
  simpa only [div_eq_mul_inv, mul_comm] using ENNReal.div_le_div_right hc (n : ℝ≥0∞)

end
end SineBetaDLR
end
