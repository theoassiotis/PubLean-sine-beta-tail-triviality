module

public import SineBetaMom.BrownianWeightedIntegralConditional
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem measure_pair_close_of_sectionLimits {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {η : Measure D} {μ : Measure Ω}
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (S : ℕ → D × Ω → ℝ) (hS : ∀ n, Measurable (S n))
    (hFiber : ∀ᵐ d ∂η, ∃ I : Ω → ℝ,
      TendstoInMeasure μ (fun n ω => S n (d,ω)) atTop I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun nm : ℕ × ℕ => (η.prod μ) {p | ε ≤ dist (S nm.1 p) (S nm.2 p)}) atTop (𝓝 0) := by
  let E (nm : ℕ × ℕ) : Set (D × Ω) := {p | ε ≤ dist (S nm.1 p) (S nm.2 p)}
  have hE (nm : ℕ × ℕ) : MeasurableSet (E nm) :=
    measurableSet_le measurable_const ((hS nm.1).dist (hS nm.2))
  have hEq (nm : ℕ × ℕ) : (η.prod μ) (E nm) = ∫⁻ d, μ (Prod.mk d ⁻¹' E nm) ∂η :=
    Measure.prod_apply (hE nm)
  simp_rw [show {p | ε ≤ dist (S _ p) (S _ p)} = E _ from rfl, hEq]
  have hL := tendsto_lintegral_filter_of_dominated_convergence (μ := η) (l := atTop)
    (F := fun nm d => μ (Prod.mk d ⁻¹' E nm)) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun nm => measurable_measure_prodMk_left (hE nm))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => prob_le_one)
    (by simp) ?_
  · simpa only [lintegral_zero] using hL
  · filter_upwards [hFiber] with d hd
    obtain ⟨I,hI⟩ := hd
    let F (n : ℕ) := {ω | ε/2 ≤ dist (S n (d,ω)) (I ω)}
    have hT : Tendsto (fun n => μ (F n)) atTop (𝓝 0) :=
      tendstoInMeasure_iff_dist.mp hI (ε/2) (by positivity)
    have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      exact (eventually_ge_atTop (n, 0)).mono fun p hp => hp.1
    have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      exact (eventually_ge_atTop (0, n)).mono fun p hp => hp.2
    have hSum : Tendsto (fun nm : ℕ × ℕ => μ (F nm.1) + μ (F nm.2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_add] using (hT.comp h₁).add (hT.comp h₂)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun nm => ?_)
    have hSub : (Prod.mk d ⁻¹' E nm) ⊆ F nm.1 ∪ F nm.2 := by
      intro ω hω
      by_contra hm
      have h := dist_triangle_right (S nm.1 (d,ω)) (S nm.2 (d,ω)) (I ω)
      have h₁' : dist (S nm.1 (d,ω)) (I ω) < ε/2 := lt_of_not_ge fun h =>
        hm (Or.inl h)
      have h₂' : dist (S nm.2 (d,ω)) (I ω) < ε/2 := lt_of_not_ge fun h =>
        hm (Or.inr h)
      have hω' : ε ≤ dist (S nm.1 (d,ω)) (S nm.2 (d,ω)) := hω
      linarith
    exact (measure_mono hSub).trans (measure_union_le _ _)

/-- Sectionwise probability limits of a jointly measurable sequence admit
a jointly measurable version. The same version gives the probability limit
in almost every section. -/
theorem exists_measurable_of_section_tendstoInMeasure {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {η : Measure D} {μ : Measure Ω}
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (S : ℕ → D × Ω → ℝ) (hS : ∀ n, Measurable (S n))
    (hFiber : ∀ᵐ d ∂η, ∃ I : Ω → ℝ,
      TendstoInMeasure μ (fun n ω => S n (d,ω)) atTop I) :
    ∃ I : D × Ω → ℝ, Measurable I ∧
      ∀ᵐ d ∂η, TendstoInMeasure μ (fun n ω => S n (d,ω)) atTop (fun ω => I (d,ω)) := by
  let ε (k : ℕ) := (1/2 : ℝ)^k
  let c (k : ℕ) := ((2 : ℝ≥0∞)⁻¹)^k
  have hCpos (k : ℕ) : 0 < c k := by
    have hEq : ENNReal.ofReal (1/2 : ℝ) = ((2 : ℝ≥0∞)⁻¹) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    unfold c
    rw [← hEq, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2:ℝ))]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (η.prod μ) {p | ε k ≤ dist (S n p) (S m p)} < c k := by
    have h := measure_pair_close_of_sectionLimits S hS hFiber
      (show 0 < ε k by positivity)
    obtain ⟨q, hq⟩ := eventually_atTop.mp (h (Iio_mem_nhds (hCpos k)))
    refine ⟨max q.1 q.2, fun n hn m hm => ?_⟩
    exact hq (n,m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
  choose N hN using hN
  let n : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev+1) (N (k+1)))
  have hNn (k : ℕ) : N k ≤ n k := by
    cases k
    · exact le_rfl
    · exact le_max_right _ _
  have hnMono : StrictMono n := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  let E (k : ℕ) := {p : D × Ω | ε k ≤ dist (S (n k) p) (S (n (k+1)) p)}
  have hSum : (∑' k, (η.prod μ) (E k)) ≠ ∞ := by
    have hBound (k : ℕ) : (η.prod μ) (E k) ≤ c k :=
      (hN k _ (hNn k) _ ((hNn k).trans ((hnMono (Nat.lt_succ_self k)).le))).le
    have hFinite : (∑' k, c k) ≠ ∞ := by
      simpa only [c, ENNReal.tsum_geometric_two] using (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    exact ne_top_of_le_ne_top hFinite (ENNReal.tsum_le_tsum hBound)
  let I (p : D × Ω) := limUnder atTop (fun k => S (n k) p)
  have hI : Measurable I :=
    (StronglyMeasurable.limUnder (l := atTop) fun k => (hS (n k)).stronglyMeasurable).measurable
  have hJoint : ∀ᵐ p ∂η.prod μ, Tendsto (fun k => S (n k) p) atTop (𝓝 (I p)) := by
    filter_upwards [ae_eventually_notMem hSum] with p hp
    obtain ⟨K, hK⟩ := eventually_atTop.mp hp
    have hGeom (k : ℕ) : dist (S (n (k+K)) p) (S (n (k+1+K)) p) ≤ ε K * (1/2:ℝ)^k := by
      have hK' : ¬ ε (k+K) ≤ dist (S (n (k+K)) p) (S (n (k+K+1)) p) :=
        hK (k+K) (Nat.le_add_left K k)
      have h := le_of_not_ge hK'
      simpa only [ε, pow_add, Nat.add_assoc, Nat.add_comm 1 K, mul_comm ((1/2:ℝ)^k)] using h
    have hCs := cauchySeq_of_le_geometric (1/2 : ℝ) (ε K) (by norm_num) hGeom
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCs
    have hCon := (tendsto_add_atTop_iff_nat (f := fun k => S (n k) p) K).mp hx
    change Tendsto (fun k => S (n k) p) atTop (𝓝 (limUnder atTop (fun k => S (n k) p)))
    rw [hCon.limUnder_eq]
    exact hCon
  refine ⟨I, hI, ?_⟩
  filter_upwards [hFiber, Measure.ae_ae_of_ae_prod hJoint] with d hCur hPoint
  obtain ⟨J,hJ⟩ := hCur
  have hMeas (k : ℕ) : AEStronglyMeasurable (fun ω => S (n k) (d,ω)) μ :=
    ((hS (n k)).comp measurable_prodMk_left).aestronglyMeasurable
  have hLeft := tendstoInMeasure_of_tendsto_ae hMeas hPoint
  have hRight := hJ.comp hnMono.tendsto_atTop
  have hEq := tendstoInMeasure_ae_unique hRight hLeft
  exact TendstoInMeasure.congr_right hEq hJ


/-- Jointly measurable random variables that converge in probability in
almost every section also converge in probability on the product space. -/
theorem tendstoInMeasure_prod_of_section_tendstoInMeasure {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {η : Measure D} {μ : Measure Ω}
    [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    {S : ℕ → D × Ω → ℝ} (hS : ∀ n, Measurable (S n))
    {I : D × Ω → ℝ} (hI : Measurable I)
    (h : ∀ᵐ d ∂η, TendstoInMeasure μ (fun n ω => S n (d,ω)) atTop (fun ω => I (d,ω))) :
    TendstoInMeasure (η.prod μ) S atTop I := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let E (n : ℕ) : Set (D × Ω) := {p | ε ≤ dist (S n p) (I p)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le measurable_const ((hS n).dist hI)
  have hEq (n : ℕ) : (η.prod μ) (E n) = ∫⁻ d, μ (Prod.mk d ⁻¹' E n) ∂η :=
    Measure.prod_apply (hE n)
  simp_rw [show {p | ε ≤ dist (S _ p) (I p)} = E _ from rfl, hEq]
  have hL := tendsto_lintegral_filter_of_dominated_convergence (μ := η) (l := atTop)
    (F := fun n d => μ (Prod.mk d ⁻¹' E n)) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun n => measurable_measure_prodMk_left (hE n))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => prob_le_one)
    (by simp) (h.mono fun _ hd => tendstoInMeasure_iff_dist.mp hd ε hε)
  simpa only [lintegral_zero] using hL

end SineBetaMom

end
