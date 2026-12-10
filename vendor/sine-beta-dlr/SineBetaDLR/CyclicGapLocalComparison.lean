module

public import SineBetaDLR.RootedCyclicGapLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal

namespace SineBetaDLR
noncomputable section

/-- On one side of a rooted configuration, matching the first `k+1` particle
positions suffices to compare a local test. Monotonicity and the last matched
position exclude every subsequent particle from the support of the test. -/
theorem oneSided_local_sum_comparison (f : ℝ → ℝ) (X Y : ℕ → ℝ)
    (m k : ℕ) {R δ ε : ℝ} (hδ : δ < 1) (hε : 0 ≤ ε)
    (hf : ∀ z, R < z → f z = 0)
    (hX : Monotone X) (hY : Monotone Y)
    (hboundary : k < m → R + 1 < X k)
    (hclose : ∀ j, j < m → j ≤ k → |Y j - X j| ≤ δ)
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |(∑ j ∈ Finset.range m, f (Y j)) - (∑ j ∈ Finset.range m, f (X j))| ≤
      ((k+1 : ℕ) : ℝ) * ε := by
  let A := (Finset.range m).filter (fun j => j ≤ k)
  have hA : A ⊆ Finset.range m := Finset.filter_subset _ _
  have htail (j : ℕ) (hjm : j ∈ Finset.range m) (hjA : j ∉ A) :
      f (Y j) - f (X j) = 0 := by
    have hj : k < j := by
      have hnot : ¬ j ≤ k := by simpa only [A, Finset.mem_filter, hjm, true_and] using hjA
      omega
    have hkm : k < m := lt_trans hj (Finset.mem_range.mp hjm)
    have hnear := hclose k hkm le_rfl
    have hYk : R < Y k := by
      have ha := (abs_le.mp hnear).1
      linarith [hboundary hkm]
    rw [hf (Y j) (hYk.trans_le (hY hj.le)), hf (X j)
      ((by linarith [hboundary hkm] : R < X k).trans_le (hX hj.le)), sub_self]
  have hsum : (∑ j ∈ Finset.range m, (f (Y j) - f (X j))) =
      ∑ j ∈ A, (f (Y j) - f (X j)) := (Finset.sum_subset hA htail).symm
  have hcard : A.card ≤ k+1 := by
    refine (Finset.card_le_card (show A ⊆ Finset.range (k+1) from ?_)).trans_eq
      (Finset.card_range _)
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hj).2)
  rw [← Finset.sum_sub_distrib, hsum]
  calc
    _ ≤ ∑ j ∈ A, |f (Y j) - f (X j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ A, ε := by
      apply Finset.sum_le_sum
      intro j hj
      exact hMod _ _ (hclose j (Finset.mem_range.mp (hA hj)) (Finset.mem_filter.mp hj).2)
    _ = (A.card : ℝ) * ε := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε

/-- Pairing a finite list of left and right particles gives the deterministic
`2*(k+1)` modulus bound used in Proposition 8.4. The position arrays are
nonnegative distances from the root; the left array is evaluated at its negative. -/
theorem twoSided_local_sum_comparison (f : ℝ → ℝ)
    (Xr Yr Xl Yl : ℕ → ℝ) (mr ml k : ℕ) {R δ ε : ℝ}
    (hδ : δ < 1) (hε : 0 ≤ ε)
    (hf : ∀ z, z ∉ Icc (-R) R → f z = 0)
    (hXr : Monotone Xr) (hYr : Monotone Yr)
    (hXl : Monotone Xl) (hYl : Monotone Yl)
    (hbr : k < mr → R + 1 < Xr k) (hbl : k < ml → R + 1 < Xl k)
    (hcr : ∀ j, j < mr → j ≤ k → |Yr j - Xr j| ≤ δ)
    (hcl : ∀ j, j < ml → j ≤ k → |Yl j - Xl j| ≤ δ)
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |((∑ j ∈ Finset.range mr, f (Yr j)) + (∑ j ∈ Finset.range ml, f (-Yl j))) -
      ((∑ j ∈ Finset.range mr, f (Xr j)) + (∑ j ∈ Finset.range ml, f (-Xl j)))| ≤
      (2 * (k+1 : ℕ) : ℕ) * ε := by
  have hr := oneSided_local_sum_comparison f Xr Yr mr k hδ hε
    (fun z hz => hf z (by simp only [mem_Icc, not_and_or, not_le]; exact Or.inr hz))
    hXr hYr hbr hcr hMod
  have hl := oneSided_local_sum_comparison (fun z => f (-z)) Xl Yl ml k hδ hε
    (fun z hz => hf (-z) (by simp only [mem_Icc, not_and_or, not_le]; exact Or.inl (by linarith)))
    hXl hYl hbl hcl (fun u v huv => hMod (-u) (-v) (by simpa only [neg_sub_neg, abs_sub_comm] using huv))
  have habs := abs_add_le
    ((∑ j ∈ Finset.range mr, f (Yr j)) - (∑ j ∈ Finset.range mr, f (Xr j)))
    ((∑ j ∈ Finset.range ml, f (-Yl j)) - (∑ j ∈ Finset.range ml, f (-Xl j)))
  have hid : ((∑ j ∈ Finset.range mr, f (Yr j)) + (∑ j ∈ Finset.range ml, f (-Yl j))) -
      ((∑ j ∈ Finset.range mr, f (Xr j)) + (∑ j ∈ Finset.range ml, f (-Xl j))) =
      ((∑ j ∈ Finset.range mr, f (Yr j)) - (∑ j ∈ Finset.range mr, f (Xr j))) +
      ((∑ j ∈ Finset.range ml, f (-Yl j)) - (∑ j ∈ Finset.range ml, f (-Xl j))) := by ring
  rw [hid]
  have hh := habs.trans (add_le_add hr hl)
  push_cast at hh ⊢
  nlinarith

/-- A one-sided list with at most `k` particles in the enlarged support has
its next particle strictly beyond that support. -/
theorem oneSided_boundary_of_count_le (X : ℕ → ℝ) (m k : ℕ) {R : ℝ}
    (hX : Monotone X)
    (hcount : ((Finset.range m).filter (fun j => X j ≤ R+1)).card ≤ k)
    (hkm : k < m) : R+1 < X k := by
  by_contra hnot
  have hXk : X k ≤ R+1 := le_of_not_gt hnot
  have hsub : Finset.range (k+1) ⊆ (Finset.range m).filter (fun j => X j ≤ R+1) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans_lt hkm),
      (hX hjk).trans hXk⟩
  have he := (Finset.card_le_card hsub).trans hcount
  simp only [Finset.card_range] at he
  omega

/-- Forward particle distances are increasing because every cyclic gap is positive. -/
theorem strictMono_gapPartialSum {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : StrictMono (gapPartialSum x) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [gapPartialSum_succ]
  exact lt_add_of_pos_right _ (hx _)

/-- One full period of partial sums has the prescribed total gap length. -/
theorem gapPartialSum_full {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    gapPartialSum x n = ∑ i, x i := by
  rw [gapPartialSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply Fin.ext
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt]

/-- The tuple of forward partial sums occupies exactly the half-open period. -/
theorem gapPartialSum_mem_Ico {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (htotal : ∑ i, x i = (n : ℝ)) (i : Fin n) :
    gapPartialSum x i.val ∈ Ico 0 (n : ℝ) := by
  have hm := strictMono_gapPartialSum hx
  constructor
  · simpa only [gapPartialSum_zero] using hm.monotone (Nat.zero_le i.val)
  · have he := hm i.isLt
    simpa only [gapPartialSum_full, htotal] using he

/-- Reversing the last `m` gaps gives the distance to the `m`th particle on
the negative side of the root. -/
theorem backwardGapDistance_eq_sum {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (htotal : ∑ i, x i = (n : ℝ)) (j : ℕ) (hj : j+1 ≤ n) :
    (n : ℝ) - gapPartialSum x (n-(j+1)) =
      ∑ a ∈ Finset.range (j+1), x (Fin.ofNat n (n-1-a)) := by
  have hsplit := Finset.sum_range_add (fun a => x (Fin.ofNat n a)) (n-(j+1)) (j+1)
  rw [Nat.sub_add_cancel hj] at hsplit
  change gapPartialSum x n = gapPartialSum x (n-(j+1)) +
    ∑ a ∈ Finset.range (j+1), x (Fin.ofNat n (n-(j+1)+a)) at hsplit
  rw [gapPartialSum_full, htotal] at hsplit
  have hreflect := Finset.sum_range_reflect
    (fun a => x (Fin.ofNat n (n-(j+1)+a))) (j+1)
  have he : (∑ a ∈ Finset.range (j+1), x (Fin.ofNat n (n-1-a))) =
      ∑ a ∈ Finset.range (j+1), x (Fin.ofNat n (n-(j+1)+a)) := by
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro a ha
    congr 2
    have ha' := Finset.mem_range.mp ha
    omega
  rw [he]
  linarith

/-- The error in a partial sum is bounded by the number of gaps times the
common coordinate error. -/
theorem gapPartialSum_difference_le {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (m : ℕ) {η : ℝ} (hxy : ∀ j < m, |y (Fin.ofNat n j)-x (Fin.ofNat n j)| ≤ η) :
    |gapPartialSum y m-gapPartialSum x m| ≤ (m : ℝ) * η := by
  rw [gapPartialSum, gapPartialSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range m, |y (Fin.ofNat n j)-x (Fin.ofNat n j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, η :=
      Finset.sum_le_sum (fun j hj => hxy j (Finset.mem_range.mp hj))
    _ = _ := by simp

/-- The forward and backward distances of the nonroot particles in one
period, indexed from the nearest particle outward. -/
def forwardGapDistance {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  gapPartialSum x (j+1)

def backwardGapDistance {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  (n : ℝ) - gapPartialSum x (n-(j+1))

theorem monotone_forwardGapDistance {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : Monotone (forwardGapDistance x) := by
  intro a b hab
  exact (strictMono_gapPartialSum hx).monotone (Nat.add_le_add_right hab 1)

theorem monotone_backwardGapDistance {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : Monotone (backwardGapDistance x) := by
  intro a b hab
  have he := (strictMono_gapPartialSum hx).monotone
    (Nat.sub_le_sub_left (Nat.add_le_add_right hab 1) n)
  dsimp only [backwardGapDistance]
  linarith

/-- The two finite lists enumerate exactly the particles in the two adjacent
periods, apart from the removed root and its copy at `-n`. -/
theorem cyclicGap_twoPeriod_testSum_eq {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (f : ℝ → ℝ) (hfn : f (-(n : ℝ)) = 0) :
    (∑ i : Fin n, (f (gapPartialSum x i.val) + f (gapPartialSum x i.val-n))) - f 0 =
      (∑ j ∈ Finset.range (n-1), f (forwardGapDistance x j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance x j)) := by
  have hn : n = n-1+1 := by have := NeZero.pos n; omega
  have hr : (∑ i : Fin n, f (gapPartialSum x i.val)) =
      (∑ j ∈ Finset.range (n-1), f (forwardGapDistance x j)) + f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (gapPartialSum x j)) n]
    rw [show Finset.range n = Finset.range (n-1+1) from congrArg Finset.range hn,
      Finset.sum_range_succ']
    simp only [gapPartialSum_zero, forwardGapDistance]
  have hl : (∑ i : Fin n, f (gapPartialSum x i.val-n)) =
      ∑ j ∈ Finset.range (n-1), f (-backwardGapDistance x j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (gapPartialSum x j-n)) n]
    rw [show Finset.range n = Finset.range (n-1+1) from congrArg Finset.range hn,
      Finset.sum_range_succ']
    simp only [gapPartialSum_zero, zero_sub, hfn, add_zero]
    rw [← Finset.sum_range_reflect (fun j => f (gapPartialSum x (j+1)-n)) (n-1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : n-1-1-j+1 = n-(j+1) := by omega
    rw [he]
    congr 1
    dsimp only [backwardGapDistance]
    ring
  rw [Finset.sum_add_distrib, hr, hl]
  ring

/-- Local tests of the actual reduced periodic root are exactly the two
finite lists of forward and backward particle distances. -/
theorem integral_periodicGapRoot_eq_localSum {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ))
    (R : ℝ) (hRn : R < n) (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : Function.support f ⊆ Icc (-R) R) :
    (∫ t, f t ∂(periodicGapRoot n x).measure) =
      (∑ j ∈ Finset.range (n-1), f (forwardGapDistance x j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance x j)) := by
  rw [integral_periodicGapRoot_two_periods n x (gapPartialSum_mem_Ico hx htx) R hRn f hf hsupp]
  apply cyclicGap_twoPeriod_testSum_eq
  apply Function.notMem_support.mp
  intro h
  have he := (hsupp h).1
  linarith

/-- The finite measure carried by the two lists of nonroot particle positions. -/
def finiteGapRootMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Measure ℝ :=
  ∑ j ∈ Finset.range (n-1),
    (Measure.dirac (forwardGapDistance x j) + Measure.dirac (-backwardGapDistance x j))

                                                                         
                                              
theorem cyclicGap_twoPeriodMeasure_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (∑ i : Fin n, (Measure.dirac (gapPartialSum x i.val) +
      Measure.dirac (gapPartialSum x i.val-n))) =
      finiteGapRootMeasure x + Measure.dirac 0 + Measure.dirac (-(n : ℝ)) := by
  have hn : n = n-1+1 := by have := NeZero.pos n; omega
  have hr : (∑ i : Fin n, Measure.dirac (gapPartialSum x i.val)) =
      (∑ j ∈ Finset.range (n-1), Measure.dirac (forwardGapDistance x j)) + Measure.dirac 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (gapPartialSum x j)) n,
      show Finset.range n = Finset.range (n-1+1) from congrArg Finset.range hn,
      Finset.sum_range_succ']
    simp only [gapPartialSum_zero, forwardGapDistance]
  have hl : (∑ i : Fin n, Measure.dirac (gapPartialSum x i.val-n)) =
      (∑ j ∈ Finset.range (n-1), Measure.dirac (-backwardGapDistance x j)) +
        Measure.dirac (-(n : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Measure.dirac (gapPartialSum x j-n)) n,
      show Finset.range n = Finset.range (n-1+1) from congrArg Finset.range hn,
      Finset.sum_range_succ']
    simp only [gapPartialSum_zero, zero_sub]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => Measure.dirac (gapPartialSum x (j+1)-n)) (n-1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : n-1-1-j+1 = n-(j+1) := by omega
    rw [he]
    congr 1
    dsimp only [backwardGapDistance]
    ring
  rw [Finset.sum_add_distrib, hr, hl, finiteGapRootMeasure, Finset.sum_add_distrib]
  ac_rfl

/-- On every window shorter than a period, the actual reduced root agrees
with its finite lists as a measure, so this also applies to particle counts. -/
theorem periodicGapRoot_restrict_eq_finiteGapRootMeasure {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ))
    (R : ℝ) (hRn : R < n) :
    (periodicGapRoot n x).measure.restrict (Icc (-R) R) =
      (finiteGapRootMeasure x).restrict (Icc (-R) R) := by
  have hrestrict := periodicOfTuple_restrict_two_periods (n : ℝ)
    (Nat.cast_pos.mpr (NeZero.pos n)) (fun i : Fin n => gapPartialSum x i.val)
    (gapPartialSum_mem_Ico hx htx) R hRn
  rw [← periodicGapRoot_measure_add_dirac n x, cyclicGap_twoPeriodMeasure_eq] at hrestrict
  ext A hA
  have he := congrArg (fun μ : Measure ℝ => μ A) hrestrict
  simp only [Measure.restrict_apply hA, Measure.add_apply] at he
  have hnmem : -(n : ℝ) ∉ A ∩ Icc (-R) R := by
    intro h
    linarith [h.2.1]
  have hzero : Measure.dirac (-(n : ℝ)) (A ∩ Icc (-R) R) = 0 := by
    simp [Measure.dirac_apply' _ (hA.inter measurableSet_Icc), hnmem]
  rw [hzero, add_zero] at he
  simp only [Measure.restrict_apply hA]
  exact (ENNReal.add_left_inj (a := Measure.dirac (0 : ℝ) (A ∩ Icc (-R) R))
    (by finiteness)).mp he

/-- Forward and backward distances are positive for a positive simplex vector. -/
theorem forwardGapDistance_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (j : ℕ) : 0 < forwardGapDistance x j := by
  have he := strictMono_gapPartialSum hx (Nat.zero_lt_succ j)
  simpa only [gapPartialSum_zero, forwardGapDistance] using he

theorem backwardGapDistance_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ)) (j : ℕ) :
    0 < backwardGapDistance x j := by
  have hn := NeZero.pos n
  have he := strictMono_gapPartialSum hx (show n-(j+1) < n by omega)
  rw [gapPartialSum_full, htx] at he
  exact sub_pos.mpr he

/-- The local particle count of the finite lists is their literal index count;
no distinctness assumption or identification of simple configurations is needed. -/
theorem finiteGapRootMeasure_Icc {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ))
    (A : ℝ) (hA : 0 ≤ A) :
    finiteGapRootMeasure x (Icc (-A) A) =
      (((Finset.range (n-1)).filter (fun j => forwardGapDistance x j ≤ A)).card : ℝ≥0∞) +
      (((Finset.range (n-1)).filter (fun j => backwardGapDistance x j ≤ A)).card : ℝ≥0∞) := by
  have hdirf (j : ℕ) : Measure.dirac (forwardGapDistance x j) (Icc (-A) A) =
      if forwardGapDistance x j ≤ A then 1 else 0 := by
    have hm : forwardGapDistance x j ∈ Icc (-A) A ↔ forwardGapDistance x j ≤ A := by
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith [forwardGapDistance_pos hx j], h⟩
    simp only [Measure.dirac_apply' _ measurableSet_Icc, indicator_apply, Pi.one_apply, hm]
  have hdirb (j : ℕ) : Measure.dirac (-backwardGapDistance x j) (Icc (-A) A) =
      if backwardGapDistance x j ≤ A then 1 else 0 := by
    have hm : -backwardGapDistance x j ∈ Icc (-A) A ↔ backwardGapDistance x j ≤ A := by
      constructor
      · intro h; linarith [h.1]
      · intro h; constructor <;> linarith [backwardGapDistance_pos hx htx j]
    simp only [Measure.dirac_apply' _ measurableSet_Icc, indicator_apply, Pi.one_apply, hm]
  rw [finiteGapRootMeasure, Measure.finsetSum_apply]
  simp_rw [Measure.add_apply, hdirf, hdirb]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]

/-- The enlarged-window count in Proposition 8.4 gives exactly the finite
one-sided count hypothesis used in the matching argument. -/
theorem periodicGapRoot_count_eq_endLists {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ))
    (A : ℝ) (hA : 0 ≤ A) (hAn : A < n) :
    (periodicGapRoot n x).count (Icc (-A) A) =
      ((Finset.range (n-1)).filter (fun j => forwardGapDistance x j ≤ A)).card +
      ((Finset.range (n-1)).filter (fun j => backwardGapDistance x j ≤ A)).card := by
  have he := congrArg (fun μ : Measure ℝ => μ (Icc (-A) A))
    (periodicGapRoot_restrict_eq_finiteGapRootMeasure x hx htx A hAn)
  simp only [Measure.restrict_apply measurableSet_Icc, inter_self] at he
  rw [finiteGapRootMeasure_Icc x hx htx A hA,
    Configuration.measure_eq_count _ measurableSet_Icc (Metric.isBounded_Icc _ _), ← Nat.cast_add] at he
  exact_mod_cast he

/-- Coordinate errors control the backward partial-sum errors with the same
linear coefficient as on the forward side. -/
theorem backwardGapDistance_difference_le {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (htx : ∑ i, x i = (n : ℝ)) (hty : ∑ i, y i = (n : ℝ))
    (j : ℕ) (hj : j+1 ≤ n) {η : ℝ}
    (hxy : ∀ a < j+1,
      |y (Fin.ofNat n (n-1-a))-x (Fin.ofNat n (n-1-a))| ≤ η) :
    |backwardGapDistance y j-backwardGapDistance x j| ≤ ((j+1 : ℕ) : ℝ) * η := by
  dsimp only [backwardGapDistance]
  rw [backwardGapDistance_eq_sum y hty j hj, backwardGapDistance_eq_sum x htx j hj,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ Finset.range (j+1), |y (Fin.ofNat n (n-1-a))-x (Fin.ofNat n (n-1-a))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (j+1), η :=
      Finset.sum_le_sum (fun a ha => hxy a (Finset.mem_range.mp ha))
    _ = _ := by simp

/-- The two end lists of a positive cyclic-gap vector inherit the finite
local comparison. The enlarged-window particle bound is expressed by its
literal count in the two lists, before identifying their measures. -/
theorem cyclicGap_local_sum_comparison {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (f : ℝ → ℝ) (k : ℕ) {R δ ε : ℝ} (hδ : δ < 1) (hε : 0 ≤ ε)
    (hf : ∀ z, z ∉ Icc (-R) R → f z = 0)
    (hcount : ((Finset.range (n-1)).filter
        (fun j => forwardGapDistance x j ≤ R+1)).card +
      ((Finset.range (n-1)).filter
        (fun j => backwardGapDistance x j ≤ R+1)).card ≤ k)
    (hcr : ∀ j < n-1, j ≤ k → |forwardGapDistance y j-forwardGapDistance x j| ≤ δ)
    (hcl : ∀ j < n-1, j ≤ k → |backwardGapDistance y j-backwardGapDistance x j| ≤ δ)
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |((∑ j ∈ Finset.range (n-1), f (forwardGapDistance y j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance y j))) -
      ((∑ j ∈ Finset.range (n-1), f (forwardGapDistance x j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance x j)))| ≤
      (2 * (k+1 : ℕ) : ℕ) * ε := by
  apply twoSided_local_sum_comparison f _ _ _ _ (n-1) (n-1) k hδ hε hf
    (monotone_forwardGapDistance hx) (monotone_forwardGapDistance hy)
    (monotone_backwardGapDistance hx) (monotone_backwardGapDistance hy)
    (fun hkm => oneSided_boundary_of_count_le _ _ _ (monotone_forwardGapDistance hx)
      ((Nat.le_add_right _ _).trans hcount) hkm)
    (fun hkm => oneSided_boundary_of_count_le _ _ _ (monotone_backwardGapDistance hx)
      ((Nat.le_add_left _ _).trans hcount) hkm) hcr hcl hMod

/-- The partial-sum hypothesis in the local comparison follows from coordinate
errors of at most `δ/(k+1)` on the first and last `k+1` cyclic gaps. -/
theorem cyclicGap_local_sum_comparison_of_coordinate_error {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (htx : ∑ i, x i = (n : ℝ)) (hty : ∑ i, y i = (n : ℝ))
    (f : ℝ → ℝ) (k : ℕ) {R δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hε : 0 ≤ ε)
    (hf : ∀ z, z ∉ Icc (-R) R → f z = 0)
    (hcount : ((Finset.range (n-1)).filter
        (fun j => forwardGapDistance x j ≤ R+1)).card +
      ((Finset.range (n-1)).filter
        (fun j => backwardGapDistance x j ≤ R+1)).card ≤ k)
    (hcr : ∀ j ≤ k, |y (Fin.ofNat n j)-x (Fin.ofNat n j)| ≤ δ / ((k+1 : ℕ) : ℝ))
    (hcl : ∀ j ≤ k, |y (Fin.ofNat n (n-1-j))-x (Fin.ofNat n (n-1-j))| ≤
      δ / ((k+1 : ℕ) : ℝ))
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |((∑ j ∈ Finset.range (n-1), f (forwardGapDistance y j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance y j))) -
      ((∑ j ∈ Finset.range (n-1), f (forwardGapDistance x j)) +
        (∑ j ∈ Finset.range (n-1), f (-backwardGapDistance x j)))| ≤
      (2 * (k+1 : ℕ) : ℕ) * ε := by
  have hden : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have hlin (j : ℕ) (hjk : j ≤ k) :
      ((j+1 : ℕ) : ℝ) * (δ / ((k+1 : ℕ) : ℝ)) ≤ δ := by
    calc
      _ ≤ ((k+1 : ℕ) : ℝ) * (δ / ((k+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hjk 1)
          (div_nonneg hδ0 hden.le)
      _ = δ := mul_div_cancel₀ δ hden.ne'
  apply cyclicGap_local_sum_comparison x y hx hy f k hδ hε hf hcount
    (fun j hj hjk => ?_) (fun j hj hjk => ?_) hMod
  · exact (gapPartialSum_difference_le x y (j+1)
      (fun a ha => hcr a (by omega))).trans (hlin j hjk)
  · exact (backwardGapDistance_difference_le x y htx hty j (by omega)
      (fun a ha => hcl a (by omega))).trans (hlin j hjk)

/-- The deterministic local-test step in v1 Proposition 8.4. The reference
root has at most `k` particles in the enlarged support, and the first and last
`k+1` partial sums are `δ`-close. Consequently all unmatched target particles
are outside the support, and the integral error is at most `2*(k+1)*ε`. -/
theorem periodicGapRoot_integral_comparison_of_block_partialSums
    {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : x ∈ positiveGapSimplex n) (hy : y ∈ positiveGapSimplex n)
    (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ)
    {R δ ε : ℝ} (hR : 0 ≤ R) (hn : 2*(R+1) < (n : ℝ))
    (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hsupp : Function.support f ⊆ Icc (-R) R)
    (hcount : (periodicGapRoot n x).count (Icc (-(R+1)) (R+1)) ≤ k)
    (hcr : ∀ j < n-1, j ≤ k → |forwardGapDistance y j-forwardGapDistance x j| ≤ δ)
    (hcl : ∀ j < n-1, j ≤ k → |backwardGapDistance y j-backwardGapDistance x j| ≤ δ)
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |(∫ t, f t ∂(periodicGapRoot n y).measure) -
      (∫ t, f t ∂(periodicGapRoot n x).measure)| ≤
      (2 * (k+1 : ℕ) : ℕ) * ε := by
  have hRn : R < n := by linarith
  have hAn : R+1 < n := by linarith
  have hε : 0 ≤ ε := by simpa using hMod 0 0 (by simpa using hδ0)
  rw [integral_periodicGapRoot_eq_localSum y hy.1 hy.2 R hRn f hf hsupp,
    integral_periodicGapRoot_eq_localSum x hx.1 hx.2 R hRn f hf hsupp]
  apply cyclicGap_local_sum_comparison x y hx.1 hy.1 f k hδ hε
    (fun z hz => Function.notMem_support.mp (fun h => hz (hsupp h)))
    ?_ hcr hcl hMod
  rwa [periodicGapRoot_count_eq_endLists x hx.1 hx.2 (R+1) (by linarith) hAn] at hcount

/-- The same Proposition 8.4 comparison directly in the individual first/last
cyclic gaps. Taking gap errors at most `δ/(k+1)` provides the required
partial-sum accuracy `δ`. -/
theorem periodicGapRoot_integral_comparison_of_block_coordinate_error
    {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : x ∈ positiveGapSimplex n) (hy : y ∈ positiveGapSimplex n)
    (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ)
    {R δ ε : ℝ} (hR : 0 ≤ R) (hn : 2*(R+1) < (n : ℝ))
    (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hsupp : Function.support f ⊆ Icc (-R) R)
    (hcount : (periodicGapRoot n x).count (Icc (-(R+1)) (R+1)) ≤ k)
    (hcr : ∀ j ≤ k, |y (Fin.ofNat n j)-x (Fin.ofNat n j)| ≤ δ / ((k+1 : ℕ) : ℝ))
    (hcl : ∀ j ≤ k, |y (Fin.ofNat n (n-1-j))-x (Fin.ofNat n (n-1-j))| ≤
      δ / ((k+1 : ℕ) : ℝ))
    (hMod : ∀ u v, |u-v| ≤ δ → |f u-f v| ≤ ε) :
    |(∫ t, f t ∂(periodicGapRoot n y).measure) -
      (∫ t, f t ∂(periodicGapRoot n x).measure)| ≤
      (2 * (k+1 : ℕ) : ℕ) * ε := by
  have hRn : R < n := by linarith
  have hAn : R+1 < n := by linarith
  have hε : 0 ≤ ε := by simpa using hMod 0 0 (by simpa using hδ0)
  rw [integral_periodicGapRoot_eq_localSum y hy.1 hy.2 R hRn f hf hsupp,
    integral_periodicGapRoot_eq_localSum x hx.1 hx.2 R hRn f hf hsupp]
  apply cyclicGap_local_sum_comparison_of_coordinate_error x y hx.1 hy.1 hx.2 hy.2 f k
    hδ0 hδ hε (fun z hz => Function.notMem_support.mp (fun h => hz (hsupp h)))
    ?_ hcr hcl hMod
  rwa [periodicGapRoot_count_eq_endLists x hx.1 hx.2 (R+1) (by linarith) hAn] at hcount

end
end SineBetaDLR
end
