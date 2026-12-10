module

public import SineBetaTailTriviality.Mixing
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import SineBetaDLR.DLRCircularLimit
public import SineBetaDLR.DLRSimplicity
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

def voidProduct {p : ℕ} (I : Fin p → RationalInterval) : Configuration → ℝ :=
  fun γ => ∏ i, (1 - (γ.count (I i).carrier : ℝ))

def voidIndicator (W : BoundedRegion) : Configuration → ℝ :=
  {γ : Configuration | γ.count W.carrier = 0}.indicator (fun _ => (1 : ℝ))

theorem measurable_voidProduct {p : ℕ} (I : Fin p → RationalInterval) :
    Measurable (voidProduct I) := by
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.sub ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count measurableSet_Ico))

theorem measurable_voidIndicator (W : BoundedRegion) : Measurable (voidIndicator W) :=
  measurable_const.indicator ((Configuration.measurable_count W.measurable)
    (measurableSet_singleton 0))

theorem voidIndicator_memLp (P : PointProcess) (W : BoundedRegion) :
    MemLp (voidIndicator W) 2 (P : Measure Configuration) := by
  apply memLp_of_bounded (a := (0 : ℝ)) (b := 1) ?_ (measurable_voidIndicator W).aestronglyMeasurable
  apply ae_of_all
  intro γ
  by_cases hγ : γ.count W.carrier = 0 <;> simp [voidIndicator, hγ]

def subCountProduct {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (s : Finset (Fin p)) : DisjointCountProduct where
  arity := Fintype.card s
  intervals i := I ((Fintype.equivFin s).symm i).val
  disjoint := by
    intro i j hij
    apply hI
    intro heq
    exact hij ((Fintype.equivFin s).symm.injective (Subtype.ext heq))

theorem subCountProduct_eval {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (s : Finset (Fin p)) (γ : Configuration) :
    (subCountProduct I hI s).eval γ = ∏ i ∈ s, (γ.count (I i).carrier : ℝ) := by
  change (∏ i : Fin (Fintype.card s),
    (γ.count (I ((Fintype.equivFin s).symm i).val).carrier : ℝ)) = _
  exact ((Fintype.equivFin s).symm.prod_comp
    (fun i : s => (γ.count (I i.val).carrier : ℝ))).trans
      (Finset.prod_coe_sort s (fun i : Fin p => (γ.count (I i).carrier : ℝ)))

/-- The finite powerset expansion is literally a count polynomial. -/
def voidPolynomial {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) : CountPolynomialData :=
  let S := (Finset.univ : Finset (Fin p)).powerset
  let e := (Fintype.equivFin S).symm
  { size := Fintype.card S
    coeff := fun i => (-1 : ℝ) ^ (e i).val.card
    terms := fun i => subCountProduct I hI (e i).val }

theorem voidPolynomial_eval {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) :
    (voidPolynomial I hI).eval = voidProduct I := by
  funext γ
  let S := (Finset.univ : Finset (Fin p)).powerset
  let e := (Fintype.equivFin S).symm
  change (∑ i : Fin (Fintype.card S), (-1 : ℝ) ^ (e i).val.card *
    (subCountProduct I hI (e i).val).eval γ) = voidProduct I γ
  simp_rw [subCountProduct_eval]
  rw [e.sum_comp (fun s : S => (-1 : ℝ) ^ s.val.card *
    ∏ i ∈ s.val, (γ.count (I i).carrier : ℝ)),
    Finset.sum_coe_sort S (fun s : Finset (Fin p) => (-1 : ℝ) ^ s.card *
      ∏ i ∈ s, (γ.count (I i).carrier : ℝ))]
  symm
  simpa only [voidProduct, Finset.prod_const_one, mul_one] using
    Finset.prod_sub (fun _ : Fin p => (1 : ℝ))
      (fun i => (γ.count (I i).carrier : ℝ)) Finset.univ

theorem abs_one_sub_natCast_le_two_pow (n : ℕ) : |1 - (n : ℝ)| ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast (Nat.le_succ n).trans (n + 1).lt_two_pow_self.le
    rw [Nat.cast_add, Nat.cast_one, show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    exact h

/-- The paper's exponential dominating function, with its exact base `4`. -/
theorem voidProduct_sq_le_four_pow_count {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) (γ : Configuration) :
    (voidProduct I γ) ^ 2 ≤ (4 : ℝ) ^ γ.count (rationalIntervalUnionRegion I).carrier := by
  have hb : |voidProduct I γ| ≤ (2 : ℝ) ^ γ.count (rationalIntervalUnionRegion I).carrier := by
    rw [voidProduct, Finset.abs_prod]
    calc
      _ ≤ ∏ i, (2 : ℝ) ^ γ.count (I i).carrier :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_one_sub_natCast_le_two_pow _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_interval_counts I hI γ]
  calc
    _ = |voidProduct I γ| ^ 2 := (sq_abs _).symm
    _ ≤ ((2 : ℝ) ^ γ.count (rationalIntervalUnionRegion I).carrier) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb _
    _ = _ := by rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num

theorem voidProduct_eq_one_of_count_zero {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (γ : Configuration) (hZero : γ.count (rationalIntervalUnionRegion I).carrier = 0) :
    voidProduct I γ = 1 := by
  have hz : ∑ i, γ.count (I i).carrier = 0 := (sum_interval_counts I hI γ).trans hZero
  have hall : ∀ i, γ.count (I i).carrier = 0 := by
    intro i
    exact Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
  simp [voidProduct, hall]

theorem voidProduct_eq_voidIndicator_of_single_occupancy {p : ℕ}
    (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (γ : Configuration) (hSingle : ∀ i, γ.count (I i).carrier ≤ 1) :
    voidProduct I γ = voidIndicator (rationalIntervalUnionRegion I) γ := by
  by_cases hz : γ.count (rationalIntervalUnionRegion I).carrier = 0
  · rw [voidProduct_eq_one_of_count_zero I hI γ hz]
    simp [voidIndicator, hz]
  · have hex : ∃ i, γ.count (I i).carrier ≠ 0 := by
      by_contra! h
      apply hz
      rw [← sum_interval_counts I hI γ]
      simp [h]
    obtain ⟨i, hi⟩ := hex
    have hi1 : γ.count (I i).carrier = 1 := by have := hSingle i; omega
    have hprod : voidProduct I γ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi1])
    simp [hprod, voidIndicator, hz]

theorem voidProduct_memLp_two {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) :
    MemLp (voidProduct I) 2 (P : Measure Configuration) := by
  rw [← voidPolynomial_eval I hI]
  exact (voidPolynomial I hI).memLp_two hMoment

theorem four_pow_count_integrable {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    (W : BoundedRegion) : Integrable (fun γ => (4 : ℝ) ^ γ.count W.carrier)
      (P : Measure Configuration) := by
  have hm : Measurable (fun γ : Configuration => (4 : ℝ) ^ γ.count W.carrier) :=
    (measurable_of_countable (fun n : ℕ => (4 : ℝ) ^ n)).comp
      (Configuration.measurable_count W.measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => by positivity))).mpr
  simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    using hMoment W

/-- The dominated-convergence part of the fine-cell argument. Its geometric
premise says that each simple configuration eventually has at most one particle
in each cell; no additional analytic assumption is hidden in the conclusion. -/
theorem voidProducts_tendsto_L2 {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    (W : BoundedRegion) (p : ℕ → ℕ) (I : ∀ n, Fin (p n) → RationalInterval)
    (hI : ∀ n, Pairwise (fun i j => Disjoint (I n i).carrier (I n j).carrier))
    (hCover : ∀ n, (rationalIntervalUnionRegion (I n)).carrier = W.carrier)
    (hSingle : ∀ᵐ γ ∂(P : Measure Configuration), ∀ᶠ n in atTop,
      ∀ i, γ.count (I n i).carrier ≤ 1) :
    Tendsto (fun n => (voidProduct_memLp_two hMoment (I n) (hI n)).toLp (voidProduct (I n)))
      atTop (𝓝 ((voidIndicator_memLp P W).toLp (voidIndicator W))) := by
  let V := voidIndicator W
  have hCount (n : ℕ) (γ : Configuration) :
      γ.count (rationalIntervalUnionRegion (I n)).carrier = γ.count W.carrier := by rw [hCover]
  have hVoid (n : ℕ) : voidIndicator (rationalIntervalUnionRegion (I n)) = V := by
    funext γ
    simp only [voidIndicator, V, hCount]
  have hBound (n : ℕ) (γ : Configuration) :
      (voidProduct (I n) γ - V γ) ^ 2 ≤ (4 : ℝ) ^ γ.count W.carrier := by
    by_cases hz : γ.count W.carrier = 0
    · have hv : voidProduct (I n) γ = 1 :=
        voidProduct_eq_one_of_count_zero (I n) (hI n) γ ((hCount n γ).trans hz)
      simp [hv, V, voidIndicator, hz]
    · simpa only [V, voidIndicator, Set.mem_ofPred_eq, hz, not_false_eq_true,
        indicator_of_notMem, sub_zero, hCount] using
        voidProduct_sq_le_four_pow_count (I n) (hI n) γ
  have hSq : Tendsto (fun n => ∫ γ, (voidProduct (I n) γ - V γ) ^ 2
      ∂(P : Measure Configuration)) atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence
      (μ := (P : Measure Configuration)) (bound := fun γ => (4 : ℝ) ^ γ.count W.carrier)
      (f := fun _ => (0 : ℝ))
      (fun n => (((measurable_voidProduct (I n)).sub (measurable_voidIndicator W)).pow_const 2).aestronglyMeasurable)
      (four_pow_count_integrable hMoment W)
      (fun n => ae_of_all _ (fun γ => by
        change |(voidProduct (I n) γ - V γ) ^ 2| ≤ _
        rw [abs_of_nonneg (sq_nonneg _)]
        exact hBound n γ)) ?_
    · simpa using hd
    · filter_upwards [hSingle] with γ hγ
      apply tendsto_const_nhds.congr'
      filter_upwards [hγ] with n hn
      change 0 = (voidProduct (I n) γ - V γ) ^ 2
      rw [voidProduct_eq_voidIndicator_of_single_occupancy (I n) (hI n) γ hn, hVoid]
      simp
  have hNormSq (n : ℕ) :
      ‖(voidProduct_memLp_two hMoment (I n) (hI n)).toLp (voidProduct (I n)) -
        (voidIndicator_memLp P W).toLp V‖ ^ 2 =
        ∫ γ, (voidProduct (I n) γ - V γ) ^ 2 ∂(P : Measure Configuration) := by
    rw [← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub,
      inner_toLp_eq_integral_mul]
    congr 1
    funext γ
    simp only [Pi.sub_apply, pow_two]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simp_rw [← hNormSq] at hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero,
    dist_eq_norm, V] using hs

def countPolynomialL2Set (P : PointProcess) (hMoment : LocalCountExponentialMoment P) :
    Set (L2 P) :=
  range (fun Q : CountPolynomialData => (Q.memLp_two hMoment).toLp Q.eval)

/-- Every fine-partition void approximation therefore puts its limiting void
indicator in the closure of the count-polynomial span. -/
theorem voidIndicator_mem_countPolynomial_closure {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P) (W : BoundedRegion)
    (p : ℕ → ℕ) (I : ∀ n, Fin (p n) → RationalInterval)
    (hI : ∀ n, Pairwise (fun i j => Disjoint (I n i).carrier (I n j).carrier))
    (hCover : ∀ n, (rationalIntervalUnionRegion (I n)).carrier = W.carrier)
    (hSingle : ∀ᵐ γ ∂(P : Measure Configuration), ∀ᶠ n in atTop,
      ∀ i, γ.count (I n i).carrier ≤ 1) :
    (voidIndicator_memLp P W).toLp (voidIndicator W) ∈ closure (countPolynomialL2Set P hMoment) := by
  have ht := voidProducts_tendsto_L2 hMoment W p I hI hCover hSingle
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro n
  refine ⟨voidPolynomial (I n) (hI n), ?_⟩
  apply MemLp.toLp_congr
  exact ae_of_all _ (fun γ => congrFun (voidPolynomial_eval (I n) (hI n)) γ)

private theorem finite_atoms_separated (X : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε ≤ |x - y| := by
  let pairs := (X.product X).filter fun z => z.1 ≠ z.2
  let distances := insert 1 (pairs.image fun z => |z.1 - z.2|)
  have hne : distances.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨distances.min' hne, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (distances.min'_mem hne) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp h
      rw [← hEq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
  · intro x hx y hy hxy
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)

/-- Simplicity and local finiteness give one common positive separation scale
for all rational cells inside a fixed bounded region. -/
theorem simple_exists_cell_width (γ : Configuration) (hγ : γ.Simple) (W : BoundedRegion) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ I : RationalInterval, I.carrier ⊆ W.carrier →
      (I.upper : ℝ) - I.lower < ε → γ.count I.carrier ≤ 1 := by
  classical
  let ξ := γ.restrict W.carrier W.measurable
  obtain ⟨X, _, _, hX⟩ := ξ.exists_finset_sum_dirac_of_inside W.measurable
    (γ.restrict_inside W.measurable)
    (γ.restrict_fibre W.measurable W.bounded).2
    (Configuration.restrict_simple hγ W.measurable)
  obtain ⟨ε, hε, hsep⟩ := finite_atoms_separated X
  refine ⟨ε, hε, ?_⟩
  intro I hSub hWidth
  let J := I.carrier
  have hCard : (X.filter fun x => x ∈ J).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxX, hxa, hxb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyX, hya, hyb⟩ := Finset.mem_filter.mp hy
    by_contra hne
    have hd : |x - y| ≤ (I.upper : ℝ) - I.lower := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hsep x hxX y hyX hne)) (hd.trans_lt hWidth)
  have hMass : γ.measure J ≤ 1 := by
    rw [← Measure.restrict_eq_self γ.measure hSub]
    change ξ.measure J ≤ 1
    rw [hX, Measure.finsetSum_apply]
    calc
      _ = ∑ x ∈ X.filter (fun y => y ∈ J), (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ J <;> simp [Measure.dirac_apply, hx]
      _ = ((X.filter fun y => y ∈ J).card : ℝ≥0∞) := by simp
      _ ≤ 1 := by exact_mod_cast hCard
  change γ.measure I.carrier ≤ 1 at hMass
  rw [γ.measure_eq_count (s := I.carrier) measurableSet_Ico (Metric.isBounded_Ico _ _)] at hMass
  exact_mod_cast hMass

theorem eventually_single_occupancy_of_simple {P : PointProcess}
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (W : BoundedRegion) (p : ℕ → ℕ) (I : ∀ n, Fin (p n) → RationalInterval)
    (hSub : ∀ n i, (I n i).carrier ⊆ W.carrier)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hMesh : ∀ n i, ((I n i).upper : ℝ) - (I n i).lower ≤ δ n) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ᶠ n in atTop,
      ∀ i, γ.count (I n i).carrier ≤ 1 := by
  filter_upwards [hSimple] with γ hγ
  obtain ⟨ε, hε, hWidth⟩ := simple_exists_cell_width γ hγ W
  filter_upwards [(tendsto_order.mp hδ).2 ε hε] with n hn
  intro i
  exact hWidth (I n i) (hSub n i) ((hMesh n i).trans_lt hn)

                                                                          
                                                                        
                                                                   
theorem voidIndicator_mem_closure_of_simple_shrinking_partitions {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (W : BoundedRegion) (p : ℕ → ℕ) (I : ∀ n, Fin (p n) → RationalInterval)
    (hI : ∀ n, Pairwise (fun i j => Disjoint (I n i).carrier (I n j).carrier))
    (hCover : ∀ n, (rationalIntervalUnionRegion (I n)).carrier = W.carrier)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hMesh : ∀ n i, ((I n i).upper : ℝ) - (I n i).lower ≤ δ n) :
    (voidIndicator_memLp P W).toLp (voidIndicator W) ∈ closure (countPolynomialL2Set P hMoment) := by
  apply voidIndicator_mem_countPolynomial_closure hMoment W p I hI hCover
  apply eventually_single_occupancy_of_simple hSimple W p I ?_ δ hδ hMesh
  intro n i x hx
  rw [← hCover n]
  exact mem_iUnion.mpr ⟨i, hx⟩

def RationalInterval.toBoundedRegion (I : RationalInterval) : BoundedRegion where
  carrier := I.carrier
  measurable := measurableSet_Ico
  bounded := Metric.isBounded_Ico _ _

def rationalGridPoint (I : RationalInterval) (N k : ℕ) : ℚ :=
  I.lower + (I.upper - I.lower) * k / N

theorem rationalGridPoint_zero (I : RationalInterval) (N : ℕ) :
    rationalGridPoint I N 0 = I.lower := by simp [rationalGridPoint]

theorem rationalGridPoint_end (I : RationalInterval) {N : ℕ} (hN : N ≠ 0) :
    rationalGridPoint I N N = I.upper := by
  unfold rationalGridPoint
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hN)]
  ring

theorem rationalGridPoint_mono (I : RationalInterval) (N : ℕ) :
    Monotone (rationalGridPoint I N) := by
  intro a b hab
  unfold rationalGridPoint
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (sub_nonneg.mpr I.ordered.le)

def rationalGridCell (I : RationalInterval) (n : ℕ) (i : Fin (n + 1)) : RationalInterval where
  lower := rationalGridPoint I (n + 1) i.val
  upper := rationalGridPoint I (n + 1) (i.val + 1)
  ordered := by
    apply sub_pos.mp
    have hEq : rationalGridPoint I (n + 1) (i.val + 1) -
        rationalGridPoint I (n + 1) i.val = (I.upper - I.lower) / (n + 1 : ℕ) := by
      unfold rationalGridPoint
      push_cast
      ring
    rw [hEq]
    exact div_pos (sub_pos.mpr I.ordered) (by positivity)

theorem rationalGridCell_width (I : RationalInterval) (n : ℕ) (i : Fin (n + 1)) :
    ((rationalGridCell I n i).upper : ℝ) - (rationalGridCell I n i).lower =
      ((I.upper : ℝ) - I.lower) / (n + 1 : ℕ) := by
  simp only [rationalGridCell, rationalGridPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_mul, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  ring

theorem rationalGridCell_disjoint (I : RationalInterval) (n : ℕ) :
    Pairwise (fun i j => Disjoint (rationalGridCell I n i).carrier
      (rationalGridCell I n j).carrier) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have hle := rationalGridPoint_mono I (n + 1) (Nat.succ_le_of_lt (show i.val < j.val from h))
    have hr : (rationalGridPoint I (n + 1) (i.val + 1) : ℝ) ≤
        rationalGridPoint I (n + 1) j.val := by exact_mod_cast hle
    exact (not_lt_of_ge (hr.trans hxj.1)) hxi.2
  · have hle := rationalGridPoint_mono I (n + 1) (Nat.succ_le_of_lt (show j.val < i.val from h))
    have hr : (rationalGridPoint I (n + 1) (j.val + 1) : ℝ) ≤
        rationalGridPoint I (n + 1) i.val := by exact_mod_cast hle
    exact (not_lt_of_ge (hr.trans hxi.1)) hxj.2

theorem rationalGridCell_union (I : RationalInterval) (n : ℕ) :
    (rationalIntervalUnionRegion (rationalGridCell I n)).carrier = I.carrier := by
  let a : ℕ → ℝ := fun k => rationalGridPoint I (n + 1) k
  have ha0 : a 0 = I.lower := by simp [a, rationalGridPoint_zero]
  have haN : a (n + 1) = I.upper := by simp [a, rationalGridPoint_end I (Nat.succ_ne_zero n)]
  have haMono : Monotone a := by
    intro i j hij
    change (rationalGridPoint I (n + 1) i : ℝ) ≤ rationalGridPoint I (n + 1) j
    exact_mod_cast rationalGridPoint_mono I (n + 1) hij
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    change a i.val ≤ x ∧ x < a (i.val + 1) at hxi
    change (I.lower : ℝ) ≤ x ∧ x < I.upper
    constructor
    · rw [← ha0]
      exact (haMono (Nat.zero_le _)).trans hxi.1
    · rw [← haN]
      exact hxi.2.trans_le (haMono (Nat.succ_le_of_lt i.isLt))
  · intro x hx
    change (I.lower : ℝ) ≤ x ∧ x < I.upper at hx
    have hIn : x ∈ Ico (a 0) (a (n + 1)) := by
      change a 0 ≤ x ∧ x < a (n + 1)
      rw [ha0, haN]
      exact hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico (n + 1) a hIn)
    apply mem_iUnion.mpr
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, hxi⟩

theorem rationalGridCell_mesh_tendsto (I : RationalInterval) :
    Tendsto (fun n : ℕ => ((I.upper : ℝ) - I.lower) / (n + 1 : ℕ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((I.upper : ℝ) - I.lower))
  exact (tendsto_add_atTop_iff_nat 1).mpr h

/-- In particular, every rational half-open interval's void indicator is in
the count-polynomial closure, using an explicit rational grid. -/
theorem rationalInterval_voidIndicator_mem_closure {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (I : RationalInterval) :
    (voidIndicator_memLp P I.toBoundedRegion).toLp (voidIndicator I.toBoundedRegion) ∈
      closure (countPolynomialL2Set P hMoment) := by
  apply voidIndicator_mem_closure_of_simple_shrinking_partitions hMoment hSimple
    I.toBoundedRegion (fun n => n + 1) (rationalGridCell I)
    (rationalGridCell_disjoint I) (rationalGridCell_union I)
    (fun n => ((I.upper : ℝ) - I.lower) / (n + 1 : ℕ))
    (rationalGridCell_mesh_tendsto I)
  intro n i
  exact (rationalGridCell_width I n i).le

theorem rationalGridCell_subset (I : RationalInterval) (n : ℕ) (i : Fin (n + 1)) :
    (rationalGridCell I n i).carrier ⊆ I.carrier := by
  rw [← rationalGridCell_union I n]
  exact subset_iUnion (fun j => (rationalGridCell I n j).carrier) i

def refinedGridArity (p n : ℕ) : ℕ := Fintype.card (Fin p × Fin (n + 1))

def refinedGrid {p : ℕ} (I : Fin p → RationalInterval) (n : ℕ) :
    Fin (refinedGridArity p n) → RationalInterval := fun i =>
  let z := (Fintype.equivFin (Fin p × Fin (n + 1))).symm i
  rationalGridCell (I z.1) n z.2

theorem refinedGrid_union {p : ℕ} (I : Fin p → RationalInterval) (n : ℕ) :
    (rationalIntervalUnionRegion (refinedGrid I n)).carrier =
      (rationalIntervalUnionRegion I).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    let z := (Fintype.equivFin (Fin p × Fin (n + 1))).symm i
    exact mem_iUnion.mpr ⟨z.1, rationalGridCell_subset (I z.1) n z.2 hi⟩
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [← rationalGridCell_union (I j) n] at hj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hj
    apply mem_iUnion.mpr
    refine ⟨(Fintype.equivFin (Fin p × Fin (n + 1))) (j, k), ?_⟩
    simpa only [refinedGrid, Equiv.symm_apply_apply] using hk

theorem refinedGrid_disjoint {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) (n : ℕ) :
    Pairwise (fun i j => Disjoint (refinedGrid I n i).carrier (refinedGrid I n j).carrier) := by
  intro i j hij
  let e := (Fintype.equivFin (Fin p × Fin (n + 1))).symm
  change Disjoint (rationalGridCell (I (e i).1) n (e i).2).carrier
    (rationalGridCell (I (e j).1) n (e j).2).carrier
  by_cases hFirst : (e i).1 = (e j).1
  · have hSecond : (e i).2 ≠ (e j).2 := by
      intro hSecond
      exact hij (e.injective (Prod.ext hFirst hSecond))
    rw [hFirst]
    exact rationalGridCell_disjoint (I (e j).1) n hSecond
  · exact (hI hFirst).mono (rationalGridCell_subset _ _ _) (rationalGridCell_subset _ _ _)

theorem refinedGrid_mesh {p : ℕ} (I : Fin p → RationalInterval)
    (n : ℕ) (i : Fin (refinedGridArity p n)) :
    ((refinedGrid I n i).upper : ℝ) - (refinedGrid I n i).lower ≤
      ∑ j, (((I j).upper : ℝ) - (I j).lower) / (n + 1 : ℕ) := by
  let z := (Fintype.equivFin (Fin p × Fin (n + 1))).symm i
  change ((rationalGridCell (I z.1) n z.2).upper : ℝ) -
    (rationalGridCell (I z.1) n z.2).lower ≤ _
  rw [rationalGridCell_width]
  apply Finset.single_le_sum (f := fun j => (((I j).upper : ℝ) - (I j).lower) / (n + 1 : ℕ))
    (fun j _ =>
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (I j).ordered.le)) (by positivity))
      (Finset.mem_univ z.1)

                                                                          
                                                                               
theorem rationalUnion_voidIndicator_mem_closure {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) :
    (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
      (voidIndicator (rationalIntervalUnionRegion I)) ∈ closure (countPolynomialL2Set P hMoment) := by
  let δ : ℕ → ℝ := fun n => ∑ j, (((I j).upper : ℝ) - (I j).lower) / (n + 1 : ℕ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => rationalGridCell_mesh_tendsto (I j))
    simpa only [δ, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Finset.sum_const_zero] using h
  exact voidIndicator_mem_closure_of_simple_shrinking_partitions hMoment hSimple
    (rationalIntervalUnionRegion I) (refinedGridArity p) (refinedGrid I)
    (refinedGrid_disjoint I hI) (refinedGrid_union I) δ hδ (refinedGrid_mesh I)

/-- Raw sigma-field generated by rational-interval void events. -/
@[instance_reducible]
def rationalVoidSigma : MeasurableSpace Configuration :=
  MeasurableSpace.generateFrom {A | ∃ I : RationalInterval,
    A = {γ : Configuration | γ.count I.carrier = 0}}

theorem measurableSet_rationalVoid (I : RationalInterval) :
    @MeasurableSet Configuration rationalVoidSigma {γ : Configuration | γ.count I.carrier = 0} :=
  MeasurableSpace.measurableSet_generateFrom ⟨I, rfl⟩

theorem rationalVoidSigma_le : rationalVoidSigma ≤ Configuration.instMeasurableSpace := by
  apply MeasurableSpace.generateFrom_le
  rintro A ⟨I, rfl⟩
  exact (Configuration.measurable_count measurableSet_Ico) (measurableSet_singleton 0)

def occupiedGridCells (I : RationalInterval) (n : ℕ) : Configuration → ℝ :=
  fun γ => ∑ i : Fin (n + 1), (1 - voidIndicator (rationalGridCell I n i).toBoundedRegion γ)

theorem measurable_occupiedGridCells (I : RationalInterval) (n : ℕ) :
    @Measurable Configuration ℝ rationalVoidSigma _ (occupiedGridCells I n) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.sub (measurable_const.indicator (measurableSet_rationalVoid _))

theorem occupiedGridCells_eq_count_of_single_occupancy (I : RationalInterval) (n : ℕ)
    (γ : Configuration) (hSingle : ∀ i, γ.count (rationalGridCell I n i).carrier ≤ 1) :
    occupiedGridCells I n γ = (γ.count I.carrier : ℝ) := by
  have hCell (i : Fin (n + 1)) :
      1 - voidIndicator (rationalGridCell I n i).toBoundedRegion γ =
        (γ.count (rationalGridCell I n i).carrier : ℝ) := by
    by_cases hz : γ.count (rationalGridCell I n i).carrier = 0
    · simp [voidIndicator, RationalInterval.toBoundedRegion, hz]
    · have ho : γ.count (rationalGridCell I n i).carrier = 1 := by have := hSingle i; omega
      simp [voidIndicator, RationalInterval.toBoundedRegion, ho]
  unfold occupiedGridCells
  simp_rw [hCell]
  have hSum := sum_interval_counts (rationalGridCell I n) (rationalGridCell_disjoint I n) γ
  rw [rationalGridCell_union] at hSum
  exact_mod_cast hSum

/-- The occupied-cell limit recovers every rational half-open count exactly
on the simple carrier. Outside that carrier the limsup is merely a total version. -/
def countFromVoids (I : RationalInterval) : Configuration → ℝ :=
  fun γ => limsup (fun n => occupiedGridCells I n γ) atTop

theorem measurable_countFromVoids (I : RationalInterval) :
    @Measurable Configuration ℝ rationalVoidSigma _ (countFromVoids I) :=
  Measurable.limsup (measurable_occupiedGridCells I)

theorem countFromVoids_eq_count_on_simple (I : RationalInterval) (γ : Configuration)
    (hγ : γ.Simple) : countFromVoids I γ = (γ.count I.carrier : ℝ) := by
  obtain ⟨ε, hε, hWidth⟩ := simple_exists_cell_width γ hγ I.toBoundedRegion
  have hMesh := rationalGridCell_mesh_tendsto I
  have hEvent : (fun n => occupiedGridCells I n γ) =ᶠ[atTop]
      fun _ => (γ.count I.carrier : ℝ) := by
    filter_upwards [(tendsto_order.mp hMesh).2 ε hε] with n hn
    apply occupiedGridCells_eq_count_of_single_occupancy
    intro i
    apply hWidth (rationalGridCell I n i) (rationalGridCell_subset I n i)
    rwa [rationalGridCell_width]
  exact (limsup_congr hEvent).trans (by simp)

theorem countFromVoids_ae_eq_count {P : PointProcess}
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (I : RationalInterval) :
    countFromVoids I =ᵐ[(P : Measure Configuration)] fun γ => (γ.count I.carrier : ℝ) := by
  filter_upwards [hSimple] with γ hγ
  exact countFromVoids_eq_count_on_simple I γ hγ

/-- On the simple carrier, rational void events generate the full evaluation
sigma-field. The proof recovers rational half-open counts by occupied grids,
then uses the finite-measure pi-system extension on bounded regions. -/
theorem simple_trace_eq_rationalVoid_trace :
    Configuration.instMeasurableSpace.comap (Subtype.val : {γ : Configuration // γ.Simple} → Configuration) =
      rationalVoidSigma.comap (Subtype.val : {γ : Configuration // γ.Simple} → Configuration) := by
  let m := rationalVoidSigma.comap (Subtype.val : {γ : Configuration // γ.Simple} → Configuration)
  let : MeasurableSpace {γ : Configuration // γ.Simple} := m
  have hEval (a b : ℚ) : Measurable (fun γ : {γ : Configuration // γ.Simple} =>
      γ.val.measure (Ico (a : ℝ) b)) := by
    by_cases hab : a < b
    · let I : RationalInterval := ⟨a, b, hab⟩
      have hm := (measurable_countFromVoids I).comp
        (comap_measurable (Subtype.val : {γ : Configuration // γ.Simple} → Configuration))
      have hEq : (fun γ : {γ : Configuration // γ.Simple} =>
          ENNReal.ofReal (countFromVoids I γ.val)) =
          fun γ : {γ : Configuration // γ.Simple} => γ.val.measure (Ico (a : ℝ) b) := by
        funext γ
        rw [countFromVoids_eq_count_on_simple I γ.val γ.property]
        rw [γ.val.measure_eq_count measurableSet_Ico (Metric.isBounded_Ico _ _)]
        simp only [I, RationalInterval.carrier, ENNReal.ofReal_natCast]
      exact hEq ▸ hm.ennreal_ofReal
    · have hba : (b : ℝ) ≤ a := by exact_mod_cast le_of_not_gt hab
      simpa only [Ico_eq_empty_of_le hba, measure_empty] using
        (measurable_const : Measurable (fun _ : {γ : Configuration // γ.Simple} => (0 : ℝ≥0∞)))
  have hVal : Measurable (Subtype.val : {γ : Configuration // γ.Simple} → Configuration) := by
    apply Configuration.measurable_of_bounded_evaluations
    intro B hB hBb
    let S : Set (Set ℝ) := {U | ∃ a b : ℚ, a < b ∧ Ico (a : ℝ) (b : ℝ) = U}
    have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom S := by
      have hd : Dense (range (fun a : ℚ => (a : ℝ))) := Rat.denseRange_cast
      rw [(BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ),
        hd.borel_eq_generateFrom_Ico_mem]
      congr 1
      ext U
      simp only [S, mem_ofPred_eq, mem_range, exists_exists_eq_and, Rat.cast_lt]
    have hpi : IsPiSystem S := by
      convert isPiSystem_Ico (fun a : ℚ => (a : ℝ)) (fun b : ℚ => (b : ℝ)) using 1
      ext U
      simp only [S, mem_ofPred_eq, Rat.cast_lt]
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hBb
    obtain ⟨j, hj⟩ := exists_nat_gt R
    let D : Set ℝ := Ico (-(j : ℝ)) j
    have hD : MeasurableSet D := measurableSet_Ico
    have hDb : Bornology.IsBounded D := Metric.isBounded_Ico _ _
    have hSub : B ⊆ D := by
      intro x hx
      have hxR : |x| < (j : ℝ) := by simpa only [Real.norm_eq_abs] using (hR x hx).trans_lt hj
      exact ⟨(abs_lt.mp hxR).1.le, (abs_lt.mp hxR).2⟩
    let μ := fun γ : {γ : Configuration // γ.Simple} => γ.val.measure.restrict D
    have (γ : {γ : Configuration // γ.Simple}) : IsFiniteMeasure (μ γ) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (γ.val.measure_ne_top_of_bounded hD hDb).lt_top⟩
    have hMass : Measurable (fun γ => μ γ univ) := by
      simpa only [μ, D, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Rat.cast_neg, Rat.cast_natCast] using hEval (-(j : ℚ)) (j : ℚ)
    have hInt : ∀ T ∈ S, Measurable (fun γ => μ γ T) := by
      rintro _ ⟨a, b, _, rfl⟩
      simp only [μ, Measure.restrict_apply measurableSet_Ico, D, Ico_inter_Ico]
      simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_natCast] using
        hEval (max a (-(j : ℚ))) (min b (j : ℚ))
    have hμ : Measurable μ := Measurable.measure_of_isPiSystem hgen hpi hInt hMass
    have hEvalB := (Measure.measurable_coe hB).comp hμ
    exact (show (fun γ : {γ : Configuration // γ.Simple} => γ.val.measure B) =
      (fun γ => μ γ B) from funext fun γ => (Measure.restrict_eq_self γ.val.measure hSub).symm) ▸ hEvalB
  exact le_antisymm hVal.comap_le (MeasurableSpace.comap_mono rationalVoidSigma_le)

/-- The trace identity yields the needed modulo-null sigma-field generation
without identifying an intersection of completed sigma-fields. -/
theorem exists_rationalVoid_version {P : PointProcess}
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {A : Set Configuration} (hA : MeasurableSet A) :
    ∃ B : Set Configuration, @MeasurableSet Configuration rationalVoidSigma B ∧
      A =ᵐ[(P : Measure Configuration)] B := by
  have hTrace : @MeasurableSet {γ : Configuration // γ.Simple}
      (rationalVoidSigma.comap Subtype.val) (Subtype.val ⁻¹' A) := by
    rw [← simple_trace_eq_rationalVoid_trace]
    exact ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hEq⟩ := hTrace
  refine ⟨B, hB, ?_⟩
  filter_upwards [hSimple] with γ hγ
  apply propext
  have hmem := congrArg (fun T => (⟨γ, hγ⟩ : {γ : Configuration // γ.Simple}) ∈ T) hEq
  exact Iff.of_eq hmem.symm

def intervalEndpoints {p : ℕ} (I : Fin p → RationalInterval) : Finset ℚ :=
  Finset.univ.biUnion (fun i => {(I i).lower, (I i).upper})

theorem lower_mem_intervalEndpoints {p : ℕ} (I : Fin p → RationalInterval) (i : Fin p) :
    (I i).lower ∈ intervalEndpoints I := by
  simp only [intervalEndpoints, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨i, Or.inl rfl⟩

theorem upper_mem_intervalEndpoints {p : ℕ} (I : Fin p → RationalInterval) (i : Fin p) :
    (I i).upper ∈ intervalEndpoints I := by
  simp only [intervalEndpoints, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨i, Or.inr rfl⟩

/-- Adjacent endpoint cells whose left endpoint belongs to the original union. -/
def atomicIntervalCells {p : ℕ} (I : Fin p → RationalInterval) : Finset (ℚ × ℚ) :=
  ((intervalEndpoints I).product (intervalEndpoints I)).filter fun z =>
    z.1 < z.2 ∧ (∀ c ∈ intervalEndpoints I, ¬ (z.1 < c ∧ c < z.2)) ∧
      ∃ i, (I i).lower ≤ z.1 ∧ z.1 < (I i).upper

theorem atomicIntervalCell_subset {p : ℕ} (I : Fin p → RationalInterval)
    {z : ℚ × ℚ} (hz : z ∈ atomicIntervalCells I) :
    Ico (z.1 : ℝ) (z.2 : ℝ) ⊆ (rationalIntervalUnionRegion I).carrier := by
  obtain ⟨⟨ha, hb⟩, hab, hNext, i, hai, hbi⟩ :=
    (Finset.mem_filter.mp hz).imp_left Finset.mem_product.mp
  have hbLe : z.2 ≤ (I i).upper := by
    by_contra h
    exact hNext (I i).upper (upper_mem_intervalEndpoints I i) ⟨hbi, lt_of_not_ge h⟩
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change ((I i).lower : ℝ) ≤ x ∧ x < (I i).upper
  exact ⟨(show ((I i).lower : ℝ) ≤ z.1 by exact_mod_cast hai).trans hx.1,
    hx.2.trans_le (by exact_mod_cast hbLe)⟩

theorem atomicIntervalCells_disjoint {p : ℕ} (I : Fin p → RationalInterval) :
    (atomicIntervalCells I : Set (ℚ × ℚ)).PairwiseDisjoint
      (fun z => Ico (z.1 : ℝ) (z.2 : ℝ)) := by
  intro z hz w hw hzw
  obtain ⟨⟨ha, hb⟩, hab, hNext, hi⟩ :=
    (Finset.mem_filter.mp hz).imp_left Finset.mem_product.mp
  obtain ⟨⟨hc, hd⟩, hcd, hNext', hj⟩ :=
    (Finset.mem_filter.mp hw).imp_left Finset.mem_product.mp
  by_cases hac : z.1 = w.1
  · have hbd : z.2 = w.2 := by
      by_contra hbd
      rcases lt_or_gt_of_ne hbd with h | h
      · exact hNext' z.2 hb ⟨hac ▸ hab, h⟩
      · exact hNext w.2 hd ⟨hac.symm ▸ hcd, h⟩
    exact (hzw (Prod.ext hac hbd)).elim
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hac with h | h
    · have hbc : z.2 ≤ w.1 := by
        by_contra hbc
        exact hNext w.1 hc ⟨h, lt_of_not_ge hbc⟩
      have hr : (z.2 : ℝ) ≤ w.1 := by exact_mod_cast hbc
      exact (not_lt_of_ge (hr.trans hy.1)) hx.2
    · have hda : w.2 ≤ z.1 := by
        by_contra hda
        exact hNext' z.1 ha ⟨h, lt_of_not_ge hda⟩
      have hr : (w.2 : ℝ) ≤ z.1 := by exact_mod_cast hda
      exact (not_lt_of_ge (hr.trans hx.1)) hy.2

theorem exists_atomicIntervalCell_cover {p : ℕ} (I : Fin p → RationalInterval)
    {x : ℝ} (hx : x ∈ (rationalIntervalUnionRegion I).carrier) :
    ∃ z ∈ atomicIntervalCells I, x ∈ Ico (z.1 : ℝ) (z.2 : ℝ) := by
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  change ((I i).lower : ℝ) ≤ x ∧ x < (I i).upper at hxi
  let L := (intervalEndpoints I).filter (fun a : ℚ => (a : ℝ) ≤ x)
  let U := (intervalEndpoints I).filter (fun b : ℚ => x < (b : ℝ))
  have hL : L.Nonempty := ⟨(I i).lower,
    Finset.mem_filter.mpr ⟨lower_mem_intervalEndpoints I i, hxi.1⟩⟩
  have hU : U.Nonempty := ⟨(I i).upper,
    Finset.mem_filter.mpr ⟨upper_mem_intervalEndpoints I i, hxi.2⟩⟩
  let a := L.max' hL
  let b := U.min' hU
  have ha := Finset.mem_filter.mp (L.max'_mem hL)
  have hb := Finset.mem_filter.mp (U.min'_mem hU)
  have hab : a < b := by exact_mod_cast ha.2.trans_lt hb.2
  have hNext : ∀ c ∈ intervalEndpoints I, ¬ (a < c ∧ c < b) := by
    intro c hc ⟨hac, hcb⟩
    by_cases hcx : (c : ℝ) ≤ x
    · have hca : c ≤ a := Finset.le_max' L c (Finset.mem_filter.mpr ⟨hc, hcx⟩)
      exact (not_lt_of_ge hca) hac
    · have hbc : b ≤ c := Finset.min'_le U c (Finset.mem_filter.mpr ⟨hc, lt_of_not_ge hcx⟩)
      exact (not_lt_of_ge hbc) hcb
  have hai : (I i).lower ≤ a := Finset.le_max' L _
    (Finset.mem_filter.mpr ⟨lower_mem_intervalEndpoints I i, hxi.1⟩)
  have hbi : a < (I i).upper := by exact_mod_cast ha.2.trans_lt hxi.2
  refine ⟨(a, b), ?_, ha.2, hb.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩,
    hab, hNext, i, hai, hbi⟩

def disjointRationalRefinement {p : ℕ} (I : Fin p → RationalInterval) :
    Fin (Fintype.card (atomicIntervalCells I)) → RationalInterval := fun i =>
  let z := (Fintype.equivFin (atomicIntervalCells I)).symm i
  { lower := z.val.1
    upper := z.val.2
    ordered := (Finset.mem_filter.mp z.property).2.1 }

theorem disjointRationalRefinement_disjoint {p : ℕ} (I : Fin p → RationalInterval) :
    Pairwise (fun i j => Disjoint (disjointRationalRefinement I i).carrier
      (disjointRationalRefinement I j).carrier) := by
  intro i j hij
  let e := (Fintype.equivFin (atomicIntervalCells I)).symm
  apply atomicIntervalCells_disjoint I (e i).property (e j).property
  intro h
  exact hij (e.injective (Subtype.ext h))

theorem disjointRationalRefinement_union {p : ℕ} (I : Fin p → RationalInterval) :
    (rationalIntervalUnionRegion (disjointRationalRefinement I)).carrier =
      (rationalIntervalUnionRegion I).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact atomicIntervalCell_subset I ((Fintype.equivFin (atomicIntervalCells I)).symm i).property hi
  · intro hx
    obtain ⟨z, hz, hxz⟩ := exists_atomicIntervalCell_cover I hx
    apply mem_iUnion.mpr
    refine ⟨Fintype.equivFin (atomicIntervalCells I) ⟨z, hz⟩, ?_⟩
    simpa only [disjointRationalRefinement, Equiv.symm_apply_apply, RationalInterval.carrier] using hxz

/-- Overlapping rational windows require no new assumption: endpoint refinement
reduces every finite union to the already checked disjoint-union approximation. -/
theorem finiteRationalUnion_voidIndicator_mem_closure {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    {p : ℕ} (I : Fin p → RationalInterval) :
    (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
      (voidIndicator (rationalIntervalUnionRegion I)) ∈ closure (countPolynomialL2Set P hMoment) := by
  have h := rationalUnion_voidIndicator_mem_closure hMoment hSimple
    (disjointRationalRefinement I) (disjointRationalRefinement_disjoint I)
  have hEq : (voidIndicator_memLp P (rationalIntervalUnionRegion (disjointRationalRefinement I))).toLp
      (voidIndicator (rationalIntervalUnionRegion (disjointRationalRefinement I))) =
      (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
        (voidIndicator (rationalIntervalUnionRegion I)) := by
    apply MemLp.toLp_congr
    apply ae_of_all
    intro γ
    simp only [voidIndicator, disjointRationalRefinement_union]
  rwa [hEq] at h

theorem count_rationalUnion_eq_zero_iff {p : ℕ} (I : Fin p → RationalInterval)
    (γ : Configuration) :
    γ.count (rationalIntervalUnionRegion I).carrier = 0 ↔ ∀ i, γ.count (I i).carrier = 0 := by
  have h : γ.measure (⋃ i, (I i).carrier) = 0 ↔ ∀ i, γ.measure (I i).carrier = 0 :=
    measure_iUnion_null_iff
  change γ.measure (rationalIntervalUnionRegion I).carrier = 0 ↔
    ∀ i, γ.measure (I i).carrier = 0 at h
  simpa only [γ.measure_eq_count
    (rationalIntervalUnionRegion I).measurable (rationalIntervalUnionRegion I).bounded,
    γ.measure_eq_count (s := (I _).carrier) measurableSet_Ico (Metric.isBounded_Ico _ _),
    Nat.cast_eq_zero] using h

def finiteRationalVoidEvents : Set (Set Configuration) :=
  {A | ∃ (p : ℕ) (I : Fin p → RationalInterval),
    A = {γ : Configuration | γ.count (rationalIntervalUnionRegion I).carrier = 0}}

theorem finiteRationalVoidEvents_isPiSystem : IsPiSystem finiteRationalVoidEvents := by
  rintro A ⟨p, I, rfl⟩ B ⟨q, J, rfl⟩ _
  refine ⟨p + q, Fin.addCases I J, ?_⟩
  ext γ
  simp only [mem_inter_iff, mem_ofPred_eq, count_rationalUnion_eq_zero_iff,
    Fin.forall_fin_add, Fin.addCases_left, Fin.addCases_right]

theorem rationalVoidSigma_eq_generate_finiteRationalVoids :
    rationalVoidSigma = MeasurableSpace.generateFrom finiteRationalVoidEvents := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨I, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨1, fun _ => I, ?_⟩
    ext γ
    simp only [mem_ofPred_eq, count_rationalUnion_eq_zero_iff]
    simp
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨p, I, rfl⟩
    have heq : {γ : Configuration | γ.count (rationalIntervalUnionRegion I).carrier = 0} =
        ⋂ i, {γ : Configuration | γ.count (I i).carrier = 0} := by
      ext γ
      simp only [mem_ofPred_eq, mem_iInter, count_rationalUnion_eq_zero_iff]
    rw [heq]
    exact MeasurableSet.iInter (fun i => measurableSet_rationalVoid (I i))

/-- The monotone-class conclusion of the void argument, expressed as density
of the linear span in the actual L² space. -/
theorem countPolynomial_span_dense {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    Dense (Submodule.span ℝ (countPolynomialL2Set P hMoment) : Set (L2 P)) := by
  let R := Submodule.span ℝ (countPolynomialL2Set P hMoment)
  let C := R.topologicalClosure
  have hClosed : IsClosed (C : Set (L2 P)) := R.isClosed_topologicalClosure
  have : CompleteSpace C := hClosed.completeSpace_coe
  have hOrth : Cᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hfInt : Integrable f (P : Measure Configuration) := (Lp.memLp f).integrable (by norm_num)
    have hBasic : ∀ A ∈ finiteRationalVoidEvents,
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      rintro _ ⟨p, I, rfl⟩
      have hVoid := finiteRationalUnion_voidIndicator_mem_closure hMoment hSimple I
      have hMem : (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
          (voidIndicator (rationalIntervalUnionRegion I)) ∈ C :=
        closure_mono Submodule.subset_span hVoid
      have hInner := (C.mem_orthogonal f).mp hf _ hMem
      have hA : MeasurableSet {γ : Configuration | γ.count (rationalIntervalUnionRegion I).carrier = 0} :=
        (Configuration.measurable_count (rationalIntervalUnionRegion I).measurable) (measurableSet_singleton 0)
      change inner ℝ (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℝ)) f = 0 at hInner
      rwa [L2.inner_indicatorConstLp_one] at hInner
    have hUniv : ∫ γ, f γ ∂(P : Measure Configuration) = 0 := by
      have h := hBasic univ ⟨0, Fin.elim0, by
        ext γ
        simp [rationalIntervalUnionRegion, Configuration.count]⟩
      simpa using h
    have hAllRaw : ∀ A, @MeasurableSet Configuration rationalVoidSigma A →
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      refine MeasurableSpace.induction_on_inter
        (m := rationalVoidSigma) (C := fun A _ => ∫ γ in A, f γ ∂(P : Measure Configuration) = 0)
        rationalVoidSigma_eq_generate_finiteRationalVoids finiteRationalVoidEvents_isPiSystem
        ?_ ?_ ?_ ?_
      · simp
      · exact hBasic
      · intro A hA hZero
        have h := integral_add_compl (rationalVoidSigma_le _ hA) hfInt
        rw [hZero, zero_add, hUniv] at h
        exact h
      · intro A hDisjoint hA hZero
        rw [integral_iUnion (fun i => rationalVoidSigma_le _ (hA i)) hDisjoint hfInt.integrableOn]
        simp only [hZero, tsum_zero]
    have hAll : ∀ A, MeasurableSet A → (P : Measure Configuration) A < ∞ →
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      intro A hA _
      obtain ⟨B, hB, hAB⟩ := exists_rationalVoid_version hSimple hA
      rw [setIntegral_congr_set hAB, hAllRaw B hB]
    have hZero := hfInt.ae_eq_zero_of_forall_setIntegral_eq_zero hAll
    apply Lp.ext
    exact hZero.trans (Lp.coeFn_zero _ _ _).symm
  have hTop : C = ⊤ := (C.orthogonal_eq_bot_iff).mp hOrth
  apply dense_iff_closure_eq.mpr
  simpa only [C, R, Submodule.topologicalClosure_coe, Submodule.top_coe] using congrArg
    (fun K : Submodule ℝ (L2 P) => (K : Set (L2 P))) hTop

def CountPolynomialData.zero : CountPolynomialData where
  size := 0
  coeff := Fin.elim0
  terms := Fin.elim0

def CountPolynomialData.add (Q R : CountPolynomialData) : CountPolynomialData where
  size := Q.size + R.size
  coeff := Fin.addCases Q.coeff R.coeff
  terms := Fin.addCases Q.terms R.terms

def CountPolynomialData.smul (a : ℝ) (Q : CountPolynomialData) : CountPolynomialData where
  size := Q.size
  coeff := fun i => a * Q.coeff i
  terms := Q.terms

theorem CountPolynomialData.zero_eval : CountPolynomialData.zero.eval = 0 := by
  funext γ
  change (∑ i : Fin 0, (Fin.elim0 i : ℝ) * (Fin.elim0 i : DisjointCountProduct).eval γ) = 0
  simp

theorem CountPolynomialData.add_eval (Q R : CountPolynomialData) :
    (Q.add R).eval = Q.eval + R.eval := by
  funext γ
  change (∑ i : Fin (Q.size + R.size),
    (Fin.addCases Q.coeff R.coeff i : ℝ) *
      (Fin.addCases Q.terms R.terms i : DisjointCountProduct).eval γ) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, CountPolynomialData.eval, countPolynomial, Pi.add_apply]

theorem CountPolynomialData.smul_eval (a : ℝ) (Q : CountPolynomialData) :
    (Q.smul a).eval = a • Q.eval := by
  funext γ
  simp only [CountPolynomialData.smul, CountPolynomialData.eval, countPolynomial,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

theorem countPolynomial_span_eq_set (P : PointProcess) (hMoment : LocalCountExponentialMoment P) :
    (Submodule.span ℝ (countPolynomialL2Set P hMoment) : Set (L2 P)) =
      countPolynomialL2Set P hMoment := by
  apply Subset.antisymm
  · intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero =>
      refine ⟨CountPolynomialData.zero, ?_⟩
      have h := MemLp.toLp_congr (CountPolynomialData.zero.memLp_two hMoment)
        (memLp_const (0 : ℝ) : MemLp (0 : Configuration → ℝ) 2 (P : Measure Configuration))
        (Filter.EventuallyEq.of_eq CountPolynomialData.zero_eval)
      exact h.trans (MemLp.toLp_zero _)
    | add f g _ _ hf hg =>
      obtain ⟨Q, rfl⟩ := hf
      obtain ⟨R, rfl⟩ := hg
      refine ⟨Q.add R, ?_⟩
      exact (MemLp.toLp_congr ((Q.add R).memLp_two hMoment)
        ((Q.memLp_two hMoment).add (R.memLp_two hMoment))
        (Filter.EventuallyEq.of_eq (Q.add_eval R))).trans (MemLp.toLp_add _ _)
    | smul a f _ hf =>
      obtain ⟨Q, rfl⟩ := hf
      refine ⟨Q.smul a, ?_⟩
      exact (MemLp.toLp_congr ((Q.smul a).memLp_two hMoment)
        ((Q.memLp_two hMoment).const_smul a)
        (Filter.EventuallyEq.of_eq (Q.smul_eval a))).trans (MemLp.toLp_const_smul _ _)
  · exact Submodule.subset_span

/-- The complete density result used by the correlation-decay proof. -/
theorem countPolynomialL2Dense_of_simple {P : PointProcess}
    (hMoment : LocalCountExponentialMoment P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    CountPolynomialL2Dense P hMoment := by
  have hd := countPolynomial_span_dense hMoment hSimple
  rw [countPolynomial_span_eq_set] at hd
  intro f
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose Q hQ using hu
  refine ⟨Q, ?_⟩
  convert ht using 1
  funext n
  exact hQ n

                                                                         
                                                                              
theorem theorem_1_1_correlation (hInvariant : proposition_3_2)
    (hMoment : ∀ (β : ℝ) (hβ : 0 < β), LocalCountExponentialMoment (sineBetaLaw β hβ))
    (hCluster : ∀ (β : ℝ) (hβ : 0 < β), CountClusterDecay (sineBetaLaw β hβ)) : theorem_1_1 := by
  apply theorem_1_1_correlation_of_inputs hInvariant hMoment hCluster
  intro β hβ
  apply countPolynomialL2Dense_of_simple (hMoment β hβ)
  exact (canonicalDLR_nativeHuaPickrell β hβ).ae_simple

end

end SineBetaTailTriviality

end
