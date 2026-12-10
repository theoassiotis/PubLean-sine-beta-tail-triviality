module

public import SineBetaMom.CJGaussianProductVerticalLimit
public import SineBetaMom.CJGaussianHorizontalTrim
public import SineBetaMom.CJGaussianPhysicalMesh
public import SineBetaMom.CJGaussianRow

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- A prefix product is unchanged when evaluated on a shorter initial
subrow that still contains the whole prefix. The coordinate functions
retain the original row's ranks. -/
theorem cjGaussianPairedProduct_compactPrefix {E : Type*} {m n k : ℕ}
    (hmn : m ≤ n) (hkm : k ≤ m) (a : Fin n → E → ℝ) (x : Fin n → E) :
    cjGaussianPairedProduct (fun j => a (cjGaussianHorizontalPrefixEmbedding hmn j)) k
        (fun j => x (cjGaussianHorizontalPrefixEmbedding hmn j)) =
      cjGaussianPairedProduct a k x := by
  let e := cjGaussianHorizontalPrefixEmbedding hmn
  unfold cjGaussianPairedProduct
  apply Finset.prod_bij (fun j _ => e j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro i hi
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val, hi'.trans_le hkm⟩, ?_, Fin.ext rfl⟩
    simp [cjVerticalPrefixIndices, hi']
  · intro j _
    rfl

/-- The total trimmed clock is the clock evaluated at its last point. -/
theorem sum_cjGaussianProductWidth_compactPrefix_eq_clock (β : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ j : Fin m, cjGaussianProductWidth
      (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc)) =
        cjGaussianClock β n m := by
  calc
    _ = ∑ j : Fin m, (cjGaussianClock β n (j.val + 1) - cjGaussianClock β n j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (cjGaussianClock_succ_sub_eq_shape β (cjGaussianHorizontalPrefixEmbedding hmn j)).symm
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => cjGaussianClock β n (j+1) - cjGaussianClock β n j) m,
        Finset.sum_range_sub, cjGaussianClock_zero, sub_zero]

/-- All shapes retained by a compact physical prefix eventually exceed
any fixed cutoff, uniformly in the number of retained steps. -/
theorem eventually_cjGaussian_compactPrefix_shapes {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (hmn : m ≤ n), (m : ℝ) / ((n : ℝ) + 1) ≤ T →
      ∀ j : Fin m, C ≤ finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*C/β)
  have hc : C ≤ β * (L : ℝ) / 2 := by
    have h := (div_lt_iff₀ hβ).mp hL
    linarith
  filter_upwards [eventually_cjGaussianClock_remaining hT L] with n hn m hmn hmT j
  exact hc.trans (cjGaussianHorizontalPrefixEmbedding_shape_ge hβ hmn (hn m hmn hmT) j)

theorem sum_cjGaussianProductWidth_compactPrefix_le {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    {m n : ℕ} (hmn : m ≤ n) (hmT : (m : ℝ) / ((n : ℝ) + 1) ≤ T) :
    (∑ j : Fin m, cjGaussianProductWidth
      (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc)) ≤ (4/β)*(T/(1-T)) := by
  rw [sum_cjGaussianProductWidth_compactPrefix_eq_clock β hmn]
  let k : Fin (n+1) := ⟨m, Nat.lt_succ_of_le hmn⟩
  have h := coe_cjGaussianGrid_le_compact hβ hT (k := k) hmT
  rw [coe_cjGaussianGrid hβ] at h
  exact h

/-- Full-row form of the vertical comparison. Only the steps retained
by the compact physical horizon enter the event, so the shape estimates
need not extend to the low-rank end of the row. -/
theorem tendsto_measure_cjGaussianVerticalPrefixProducts_compact_sub_max
    {β δ T ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1) (hε : 0 < ε) :
    Tendsto (fun n =>
      (Measure.pi (fun j : Fin n => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)))
        {x | ∃ k ≤ finiteJacobiCellIndex (n+1) T, ε ≤
          |cjGaussianPairedProduct (fun j z => 1 + Real.sqrt
              (cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc)) * z.1) k x -
            cjGaussianPairedProduct (fun j z => Real.exp (Real.sqrt
              (cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc)) * z.2 -
                (δ+1/2) * cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc))) k x|})
      atTop (𝓝 0) := by
  let m n := finiteJacobiCellIndex (n+1) T
  have hm n : m n ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  let e n := cjGaussianHorizontalPrefixEmbedding (hm n)
  let s n (j : Fin (m n)) := finiteVerblunskyShape β (e n j).castSucc
  let D := (4/β)*(T/(1-T))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hRank n : ((m n : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ T :=
    (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  have hs n j : 0 < s n j := finiteVerblunskyShape_pos_castSucc hβ (e n j)
  have hMin (C : ℝ) : ∀ᶠ n in atTop, ∀ j : Fin (m n), C ≤ s n j := by
    filter_upwards [eventually_cjGaussian_compactPrefix_shapes hβ hT C] with n hn
    exact hn (m n) (hm n) (hRank n)
  have hClock : ∀ᶠ n in atTop, (∑ j, cjGaussianProductWidth (s n j)) ≤ D := by
    exact Eventually.of_forall fun n => sum_cjGaussianProductWidth_compactPrefix_le hβ hT (hm n) (hRank n)
  apply (tendsto_measure_cjGaussianVerticalPrefixProducts_sub_max hδ hD hε s hs hMin hClock).congr
  intro n
  let κ (j : Fin n) := cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)
  let (j : Fin n) : IsProbabilityMeasure (κ j) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let x (j : Fin n) (z : ℝ × ℝ) :=
    1 + Real.sqrt (cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc)) * z.1
  let y (j : Fin n) (z : ℝ × ℝ) :=
    Real.exp (Real.sqrt (cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc)) * z.2 -
      (δ+1/2) * cjGaussianProductWidth (finiteVerblunskyShape β j.castSucc))
  let A : Set (Fin (m n) → ℝ × ℝ) :=
    {r | ∃ k ≤ m n, ε ≤ |cjGaussianPairedProduct (fun j => x (e n j)) k r -
      cjGaussianPairedProduct (fun j => y (e n j)) k r|}
  have hA : MeasurableSet A :=
    measurableSet_cjGaussianPairedProduct_sub_max (fun j => by dsimp [x]; fun_prop)
      (fun j => by dsimp [y]; fun_prop) ε
  have hLaw := measurePreserving_cjGaussianHorizontal_select κ (e n)
  change (Measure.pi fun j => κ (e n j)) A =
    (Measure.pi κ) {r | ∃ k ≤ m n, ε ≤ |cjGaussianPairedProduct x k r - cjGaussianPairedProduct y k r|}
  rw [← hLaw.measure_preimage hA.nullMeasurableSet]
  congr 1
  ext r
  change (∃ k ≤ m n, ε ≤
    |cjGaussianPairedProduct (fun j => x (e n j)) k (fun j => r (e n j)) -
      cjGaussianPairedProduct (fun j => y (e n j)) k (fun j => r (e n j))|) ↔
    (∃ k ≤ m n, ε ≤ |cjGaussianPairedProduct x k r - cjGaussianPairedProduct y k r|)
  exact ⟨fun ⟨k,hk,h⟩ => ⟨k,hk,by
    rwa [cjGaussianPairedProduct_compactPrefix (hm n) hk,
      cjGaussianPairedProduct_compactPrefix (hm n) hk] at h⟩,
    fun ⟨k,hk,h⟩ => ⟨k,hk,by
      rwa [cjGaussianPairedProduct_compactPrefix (hm n) hk,
        cjGaussianPairedProduct_compactPrefix (hm n) hk]⟩⟩

end SineBetaMom

end
