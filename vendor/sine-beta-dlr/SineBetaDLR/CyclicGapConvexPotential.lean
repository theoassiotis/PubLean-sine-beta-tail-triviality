module

public import SineBetaDLR.RootedCyclicGapLaw
public import SineBetaDLR.CompactDomainMoreau
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Set Filter
open scoped Classical BigOperators ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The positive gap simplex is convex in the ambient coordinate space. -/
theorem convex_positiveGapSimplex (n : ℕ) : Convex ℝ (positiveGapSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact (convex_Ioi (0 : ℝ)) (hx.1 i) (hy.1 i) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    nlinarith

/-- Every clockwise partial sum is a continuous linear expression in the gaps. -/
theorem continuous_cyclicGapSum {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) :
    Continuous (fun x : Fin n → ℝ => cyclicGapSum x i k) := by
  unfold cyclicGapSum
  exact continuous_finsetSum _ (fun j hj => continuous_apply (i+j))

theorem cyclicGapSum_convex_combination {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (i : Fin n) (k : ℕ) (a b : ℝ) :
    cyclicGapSum (a • x+b • y) i k = a * cyclicGapSum x i k + b * cyclicGapSum y i k := by
  simp only [cyclicGapSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The periodic pair potential is convex on its open cell, by the checked
second derivative from (71). -/
theorem convexOn_cyclicGapPotential {n : ℝ} (hn : 0 < n) :
    ConvexOn ℝ (Ioo 0 n) (cyclicGapPotential n) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 n)
    (f' := cyclicGapPotentialDeriv n) (f'' := cyclicGapCurvature n)
  · intro r hr
    exact (hasDerivAt_cyclicGapPotential hn hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hasDerivAt_cyclicGapPotential hn hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hasDerivAt_cyclicGapPotentialDeriv hn hr).hasDerivWithinAt
  · intro r hr
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The actual cyclic energy (69) is convex on the positive simplex. -/
theorem convexOn_cyclicGapEnergy {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (positiveGapSimplex n) (cyclicGapEnergy β) := by
  refine ⟨convex_positiveGapSimplex n, ?_⟩
  intro x hx y hy a b ha hb hab
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hterm (i : Fin n) (k : ℕ) (hk : k ∈ Finset.Icc 1 (n-1)) :
      cyclicGapPotential n (cyclicGapSum (a • x+b • y) i k) ≤
        a * cyclicGapPotential n (cyclicGapSum x i k) +
          b * cyclicGapPotential n (cyclicGapSum y i k) := by
    have hkk := Finset.mem_Icc.mp hk
    rw [cyclicGapSum_convex_combination]
    exact (convexOn_cyclicGapPotential hn).2
      (cyclicGapSum_mem_Ioo hx.1 hx.2 i (by omega) (by omega))
      (cyclicGapSum_mem_Ioo hy.1 hy.2 i (by omega) (by omega)) ha hb hab
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun k hk => hterm i k hk))
  have he := mul_le_mul_of_nonneg_left hsum (show 0 ≤ β/2 by positivity)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  simp only [cyclicGapEnergy, smul_eq_mul]
  nlinarith

/-- The actual energy is continuous at every positive simplex point. -/
theorem continuousAt_cyclicGapEnergy {n : ℕ} [NeZero n] (β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ positiveGapSimplex n) :
    ContinuousAt (cyclicGapEnergy β) x := by
  apply ContinuousAt.const_mul
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  have hkk := Finset.mem_Icc.mp hk
  exact ContinuousAt.comp (f := fun z : Fin n → ℝ => cyclicGapSum z i k)
    (hasDerivAt_cyclicGapPotential (Nat.cast_pos.mpr (NeZero.pos n))
      (cyclicGapSum_mem_Ioo hx.1 hx.2 i (k := k) (by omega) (by omega))).continuousAt
    (continuous_cyclicGapSum i k).continuousAt

theorem continuousOn_cyclicGapEnergy {n : ℕ} [NeZero n] (β : ℝ) :
    ContinuousOn (cyclicGapEnergy β) (positiveGapSimplex n) :=
  fun _ hx => (continuousAt_cyclicGapEnergy β hx).continuousWithinAt

/-- Each logarithmic term is bounded below by `-log 2`, even at its total
real-valued convention at a sine zero. -/
theorem cyclicGapPotential_ge_neg_log_two (n r : ℝ) :
    -Real.log 2 ≤ cyclicGapPotential n r := by
  have hbound : |2 * Real.sin ((Real.pi/n)*r)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (Real.sin ((Real.pi/n)*r)), Real.abs_sin_le_one ((Real.pi/n)*r)]
  have hlog : Real.log |2 * Real.sin ((Real.pi/n)*r)| ≤ Real.log 2 := by
    by_cases hz : |2 * Real.sin ((Real.pi/n)*r)| = 0
    · rw [hz, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) hbound
  exact neg_le_neg hlog

/-- A finite explicit global lower bound for (69). -/
theorem cyclicGapEnergy_global_lowerBound {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (x : Fin n → ℝ) :
    (β/2) * (n : ℝ) * ((n-1 : ℕ) : ℝ) * (-Real.log 2) ≤ cyclicGapEnergy β x := by
  have he := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun k (_ : k ∈ Finset.Icc 1 (n-1)) =>
      cyclicGapPotential_ge_neg_log_two (n : ℝ) (cyclicGapSum x i k)))
  have hc : (Finset.Icc 1 (n-1)).card = n-1 := by simp
  simp only [Finset.sum_const, hc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ β/2 by positivity)
  dsimp only [cyclicGapEnergy]
  nlinarith

/-- The energy extended by `+∞` outside the open simplex, in the full ambient
finite-dimensional space. -/
def cyclicGapEnergyExtended {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ) : EReal :=
  if x ∈ positiveGapSimplex n then (cyclicGapEnergy β x : EReal) else ⊤

@[simp] theorem cyclicGapEnergyExtended_of_mem {n : ℕ} [NeZero n] (β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ positiveGapSimplex n) :
    cyclicGapEnergyExtended β x = (cyclicGapEnergy β x : EReal) := ite_eq_left hx

@[simp] theorem cyclicGapEnergyExtended_of_not_mem {n : ℕ} [NeZero n] (β : ℝ)
    {x : Fin n → ℝ} (hx : x ∉ positiveGapSimplex n) :
    cyclicGapEnergyExtended β x = ⊤ := ite_eq_right hx

/-- Properness: the extension is never `-∞` and is finite at the all-one vector. -/
theorem cyclicGapEnergyExtended_proper {n : ℕ} [NeZero n] (β : ℝ) :
    (∀ x : Fin n → ℝ, cyclicGapEnergyExtended β x ≠ ⊥) ∧
      ∃ x : Fin n → ℝ, cyclicGapEnergyExtended β x ≠ ⊤ := by
  constructor
  · intro x
    by_cases hx : x ∈ positiveGapSimplex n <;> simp [cyclicGapEnergyExtended, hx]
  · refine ⟨fun _ => 1, ?_⟩
    have hx : (fun _ : Fin n => (1 : ℝ)) ∈ positiveGapSimplex n := by simp [positiveGapSimplex]
    simp [cyclicGapEnergyExtended, hx]

/-- The pair potential with the logarithmic singularity retained as `+∞`.
It is defined globally and will be restricted to the closed gap simplex. -/
def cyclicGapPotentialExtended (n r : ℝ) : EReal :=
  -ENNReal.log (ENNReal.ofReal |2 * Real.sin ((Real.pi/n)*r)|)

theorem continuous_cyclicGapPotentialExtended (n : ℝ) :
    Continuous (cyclicGapPotentialExtended n) := by
  apply Continuous.neg
  apply ENNReal.continuous_log.comp
  apply ENNReal.continuous_ofReal.comp
  exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).abs

theorem cyclicGapPotentialExtended_ne_bot (n r : ℝ) :
    cyclicGapPotentialExtended n r ≠ ⊥ := by
  rw [cyclicGapPotentialExtended, ne_eq, EReal.neg_eq_bot_iff, ENNReal.log_eq_top_iff]
  exact ENNReal.ofReal_ne_top

@[simp] theorem cyclicGapPotentialExtended_zero (n : ℝ) :
    cyclicGapPotentialExtended n 0 = ⊤ := by simp [cyclicGapPotentialExtended]

theorem cyclicGapPotentialExtended_eq_coe {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    cyclicGapPotentialExtended n r = (cyclicGapPotential n r : EReal) := by
  have hp : 0 < |2 * Real.sin ((Real.pi/n)*r)| := by
    exact abs_pos.mpr (mul_ne_zero (by norm_num) (cyclicGap_sin_pos hn hr).ne')
  rw [cyclicGapPotentialExtended, ENNReal.log_ofReal_of_pos hp, ← EReal.coe_neg]
  rfl

private theorem ereal_finsetSum_ne_bot {ι : Type*} (I : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ I, f i ≠ ⊥) : (∑ i ∈ I, f i) ≠ ⊥ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, ne_eq, EReal.add_eq_bot_iff]
    exact not_or.mpr ⟨hf i (Finset.mem_insert_self _ _),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))⟩

private theorem continuous_ereal_finsetSum {ι X : Type*} [TopologicalSpace X]
    (I : Finset ι) (f : ι → X → EReal) (hf : ∀ i ∈ I, Continuous (f i))
    (hbot : ∀ i ∈ I, ∀ x, f i x ≠ ⊥) : Continuous (fun x => ∑ i ∈ I, f i x) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : X => (0 : EReal)))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have hrest := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hbot j (Finset.mem_insert_of_mem hj))
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (EReal.continuousAt_add
      (Or.inr (ereal_finsetSum_ne_bot I (fun j => f j x)
        (fun j hj => hbot j (Finset.mem_insert_of_mem hj) x)))
      (Or.inl (hbot i (Finset.mem_insert_self _ _) x))).comp
        ((hf i (Finset.mem_insert_self _ _)).continuousAt.prodMk hrest.continuousAt)

private theorem ereal_finsetSum_eq_top_of_mem {ι : Type*} (I : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ I, f i ≠ ⊥) (i : ι) (hi : i ∈ I) (htop : f i = ⊤) :
    (∑ j ∈ I, f j) = ⊤ := by
  rw [← Finset.sum_erase_add I f hi, htop]
  exact EReal.add_top_of_ne_bot (ereal_finsetSum_ne_bot _ _
    (fun j hj => hf j (Finset.mem_of_mem_erase hj)))

/-- The continuous extended-log expression before imposing the affine simplex. -/
def cyclicGapLogEnergy {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ) : EReal :=
  ((β/2 : ℝ) : EReal) * ∑ i, ∑ k ∈ Finset.Icc 1 (n-1),
    cyclicGapPotentialExtended n (cyclicGapSum x i k)

theorem continuous_cyclicGapLogEnergy {n : ℕ} [NeZero n] (β : ℝ) :
    Continuous (@cyclicGapLogEnergy n _ β) := by
  have hf : Continuous (fun x : Fin n → ℝ => ∑ i, ∑ k ∈ Finset.Icc 1 (n-1),
      cyclicGapPotentialExtended n (cyclicGapSum x i k)) := by
    apply continuous_ereal_finsetSum
    · intro i hi
      apply continuous_ereal_finsetSum
      · intro k hk
        exact (continuous_cyclicGapPotentialExtended n).comp (continuous_cyclicGapSum i k)
      · intro k hk x
        exact cyclicGapPotentialExtended_ne_bot _ _
    · intro i hi x
      exact ereal_finsetSum_ne_bot _ _ (fun k hk => cyclicGapPotentialExtended_ne_bot _ _)
  apply continuous_iff_continuousAt.mpr
  intro x
  exact EReal.Tendsto.const_mul hf.continuousAt
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

theorem cyclicGapLogEnergy_eq_coe {n : ℕ} [NeZero n] (β : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ positiveGapSimplex n) :
    cyclicGapLogEnergy β x = (cyclicGapEnergy β x : EReal) := by
  rw [cyclicGapLogEnergy, cyclicGapEnergy, EReal.coe_mul]
  congr 1
  simp only [EReal.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  have hkk := Finset.mem_Icc.mp hk
  exact cyclicGapPotentialExtended_eq_coe (Nat.cast_pos.mpr (NeZero.pos n))
    (cyclicGapSum_mem_Ioo hx.1 hx.2 i (by omega) (by omega))


/-- The closed nonnegative gap simplex in ambient gap coordinates. -/
def closedGapSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (n : ℝ)}

theorem positiveGapSimplex_subset_closed (n : ℕ) :
    positiveGapSimplex n ⊆ closedGapSimplex n :=
  fun _ hx => ⟨fun i => (hx.1 i).le, hx.2⟩

theorem isClosed_closedGapSimplex (n : ℕ) : IsClosed (closedGapSimplex n) := by
  change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = (n : ℝ)})
  refine IsClosed.inter ?_ (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const)
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

theorem isCompact_closedGapSimplex (n : ℕ) : IsCompact (closedGapSimplex n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => (n : ℝ))).of_isClosed_subset
    (isClosed_closedGapSimplex n) ?_
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

theorem cyclicGapLogEnergy_eq_top_of_mem_closed_not_mem_positive
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : x ∈ closedGapSimplex n) (hxp : x ∉ positiveGapSimplex n) :
    cyclicGapLogEnergy β x = ⊤ := by
  have hzero : ∃ i : Fin n, x i = 0 := by
    by_contra! h
    exact hxp ⟨fun i => lt_of_le_of_ne (hx.1 i) (h i).symm, hx.2⟩
  obtain ⟨i, hi⟩ := hzero
  have hAt : cyclicGapPotentialExtended n (cyclicGapSum x i 1) = ⊤ := by
    rw [cyclicGapSum_one, hi, cyclicGapPotentialExtended_zero]
  have hterm j : (∑ k ∈ Finset.Icc 1 (n-1),
      cyclicGapPotentialExtended n (cyclicGapSum x j k)) ≠ ⊥ :=
    ereal_finsetSum_ne_bot _ _ (fun _ _ => cyclicGapPotentialExtended_ne_bot _ _)
  have hInner : (∑ k ∈ Finset.Icc 1 (n-1),
      cyclicGapPotentialExtended n (cyclicGapSum x i k)) = ⊤ :=
    ereal_finsetSum_eq_top_of_mem _ _ (fun _ _ => cyclicGapPotentialExtended_ne_bot _ _)
      1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hAt
  rw [cyclicGapLogEnergy, ereal_finsetSum_eq_top_of_mem _ _ (fun j _ => hterm j)
    i (Finset.mem_univ i) hInner, EReal.coe_mul_top_of_pos (by positivity)]

/-- The ambient logarithmic expression is continuous on the closed simplex,
with the same values as the source extension at each boundary point. -/
theorem cyclicGapEnergyExtended_eq_logEnergy_on_closed {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) {x : Fin n → ℝ} (hx : x ∈ closedGapSimplex n) :
    cyclicGapEnergyExtended β x = cyclicGapLogEnergy β x := by
  by_cases hx' : x ∈ positiveGapSimplex n
  · rw [cyclicGapEnergyExtended_of_mem β hx', cyclicGapLogEnergy_eq_coe β hx']
  · rw [cyclicGapEnergyExtended_of_not_mem β hx',
      cyclicGapLogEnergy_eq_top_of_mem_closed_not_mem_positive hn hβ hx hx']

/-- The source extension by infinity has closed real sublevels. -/
theorem lowerSemicontinuous_cyclicGapEnergyExtended {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    LowerSemicontinuous (@cyclicGapEnergyExtended n _ β) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ⊤
  · simp [hc]
  have hSet : (cyclicGapEnergyExtended β) ⁻¹' Iic c =
      closedGapSimplex n ∩ (cyclicGapLogEnergy β) ⁻¹' Iic c := by
    ext x
    change cyclicGapEnergyExtended β x ≤ c ↔
      x ∈ closedGapSimplex n ∧ cyclicGapLogEnergy β x ≤ c
    by_cases hx : x ∈ closedGapSimplex n
    · rw [cyclicGapEnergyExtended_eq_logEnergy_on_closed hn hβ hx, and_iff_right hx]
    · rw [cyclicGapEnergyExtended_of_not_mem β (mt (fun h => positiveGapSimplex_subset_closed n h) hx)]
      simp [hc, hx]
  rw [hSet]
  exact (isClosed_closedGapSimplex n).inter
    (isClosed_Iic.preimage (continuous_cyclicGapLogEnergy β))

/-- The cyclic potential satisfies the compact-domain Moreau hypotheses. -/
theorem compactDomainPotential_cyclicGapEnergyExtended {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    CompactDomainPotential (@cyclicGapEnergyExtended n _ β) (closedGapSimplex n)
      ((β/2) * (n : ℝ) * ((n-1 : ℕ) : ℝ) * (-Real.log 2)) := by
  refine ⟨isCompact_closedGapSimplex n, lowerSemicontinuous_cyclicGapEnergyExtended hn hβ,
    ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ positiveGapSimplex n
    · rw [cyclicGapEnergyExtended_of_mem β hx, EReal.coe_le_coe_iff]
      exact cyclicGapEnergy_global_lowerBound hβ.le x
    · rw [cyclicGapEnergyExtended_of_not_mem β hx]
      exact le_top
  · intro x hx
    exact cyclicGapEnergyExtended_of_not_mem β (mt (fun h => positiveGapSimplex_subset_closed n h) hx)
  · refine ⟨fun _ => 1, cyclicGapEnergy (n := n) β (fun _ => 1), ?_⟩
    exact cyclicGapEnergyExtended_of_mem β (by simp [positiveGapSimplex])

end
end SineBetaDLR
end
