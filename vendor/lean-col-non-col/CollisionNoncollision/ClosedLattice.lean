module

public import CollisionNoncollision.ClosedEnergyAlgebra
public import CollisionNoncollision.CapacityBasics
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Strong graph closure and positive core series for the 1-capacity argument.
The closed-domain and energy definitions are exactly those of `Form`. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology

noncomputable section

private theorem core_energy_young_real {μ : Law} {f g : Configuration → ℝ}
    (hf : IsCore μ f) (hg : IsCore μ g) {t : ℝ} (ht : 0 < t) :
    (preEnergy μ (f + g)).toReal ≤
      (1 + t) * (preEnergy μ f).toReal + (1 + 1 / t) * (preEnergy μ g).toReal := by
  have hb := preEnergy_add_young μ hf.1 hg.1 ht
  have hfin : ENNReal.ofReal (1 + t) * preEnergy μ f +
      ENNReal.ofReal (1 + 1 / t) * preEnergy μ g ≠ ⊤ := by
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2.2⟩).ne
  have hh := ENNReal.toReal_mono hfin hb
  simpa only [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.2.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.2.ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + t),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + 1 / t)] using hh

private theorem core_energy_difference_real {μ : Law} {f g : Configuration → ℝ}
    (hf : IsCore μ f) (hg : IsCore μ g) {t : ℝ} (ht : 0 < t) :
    |(preEnergy μ f).toReal - (preEnergy μ g).toReal| ≤
      t * ((preEnergy μ f).toReal + (preEnergy μ g).toReal) +
        (1 + 1 / t) * (preEnergy μ (f - g)).toReal := by
  have hfg := core_energy_young_real hg (hf.sub hg) ht
  have hgf := core_energy_young_real hf (hg.sub hf) ht
  have heq : g + (f - g) = f := by funext θ; simp
  have heq' : f + (g - f) = g := by funext θ; simp
  have hneg : g - f = -(f - g) := by funext θ; simp
  rw [heq] at hfg
  rw [heq', hneg, preEnergy_neg] at hgf
  have hfn := ENNReal.toReal_nonneg (a := preEnergy μ f)
  have hgn := ENNReal.toReal_nonneg (a := preEnergy μ g)
  apply abs_le.mpr
  constructor <;> nlinarith

                                                                            
                                                                         
theorem EnergyCauchy.exists_finite_energy_limit {μ : Law} {u : ℕ → Core μ}
    (hu : EnergyCauchy μ u) :
    ∃ e : ℝ≥0∞, e < ⊤ ∧ Tendsto (fun j => preEnergy μ (u j).val) atTop (𝓝 e) := by
  let a := fun j => (preEnergy μ (u j).val).toReal
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  let M := 2 * a N₀ + 2
  have hM : 0 < M := by dsimp [M, a]; positivity
  have hbound (j : ℕ) (hj : N₀ ≤ j) : a j ≤ M := by
    have hb := core_energy_young_real (u N₀).property ((u j).property.sub (u N₀).property)
      (t := 1) zero_lt_one
    have heq : (u N₀).val + ((u j).val - (u N₀).val) = (u j).val := by funext θ; simp
    rw [heq] at hb
    have hd : (preEnergy μ ((u j).val - (u N₀).val)).toReal < 1 := by
      have hh := (ENNReal.toReal_lt_toReal ((u j).property.sub (u N₀).property).2.2.ne
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mpr (hN₀ j N₀ hj le_rfl)
      simpa using hh
    dsimp [M, a]
    norm_num at hb
    linarith
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let t := ε / (8 * M)
    let δ := ε / (4 * (1 + 1 / t))
    have ht : 0 < t := by dsimp [t]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N, hN⟩ := hu (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    refine ⟨max N₀ N, fun j hj k hk => ?_⟩
    have hj₀ := (le_max_left N₀ N).trans hj
    have hk₀ := (le_max_left N₀ N).trans hk
    have hjN := (le_max_right N₀ N).trans hj
    have hkN := (le_max_right N₀ N).trans hk
    have hd : (preEnergy μ ((u j).val - (u k).val)).toReal < δ := by
      have hh := (ENNReal.toReal_lt_toReal ((u j).property.sub (u k).property).2.2.ne
        ENNReal.ofReal_ne_top).mpr (hN j k hjN hkN)
      simpa only [ENNReal.toReal_ofReal hδ.le] using hh
    have hb := core_energy_difference_real (u j).property (u k).property ht
    have hcoeff : (1 + 1 / t) * δ = ε / 4 := by dsimp [δ]; field_simp
    have htM : t * (2 * M) = ε / 4 := by dsimp [t]; field_simp; ring
    have hsum : a j + a k ≤ 2 * M := by linarith [hbound j hj₀, hbound k hk₀]
    have hmul := mul_le_mul_of_nonneg_left hsum ht.le
    have hsmall := mul_lt_mul_of_pos_left hd (show 0 < 1 + 1 / t by positivity)
    change |a j - a k| < ε
    dsimp [a] at hsum hmul
    rw [hcoeff] at hsmall
    rw [htM] at hmul
    dsimp [a]
    nlinarith
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ENNReal.ofReal e, ENNReal.ofReal_lt_top, ?_⟩
  have hh := ENNReal.tendsto_ofReal he
  apply hh.congr'
  exact Eventually.of_forall fun j => ENNReal.ofReal_toReal (u j).property.2.2.ne

                                                                           
                                                               
theorem closedDomain_of_core_approximation {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) (u : ℕ → Core μ)
    (hu : EnergyCauchy μ u) (huf : ApproximatesL2 μ u f) : ClosedDomain μ f := by
  obtain ⟨e, he, hlim⟩ := hu.exists_finite_energy_limit
  exact ⟨e, hf, he, u, huf, hu, hlim⟩

/-- Finite sums remain in the actual core. -/
theorem isCore_finset_sum {μ : Law} {ι : Type*} (s : Finset ι)
    (f : ι → Configuration → ℝ) (hf : ∀ i ∈ s, IsCore μ (f i)) : IsCore μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCore_zero μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

def corePartialSum (μ : Law) (u : ℕ → Core μ) (N : ℕ) : Core μ :=
  ⟨∑ i ∈ range N, (u i).val, isCore_finset_sum _ _ (fun i _ => (u i).property)⟩

private theorem l2DistanceSq_neg_zero (μ : Law) (f : Configuration → ℝ) :
    l2DistanceSq μ (-f) 0 = l2DistanceSq μ f 0 := by
  have hh := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℕ))
    (eLpNorm_neg (f := f) (p := 2) (μ := (μ : Measure Configuration)))
  simp only [l2DistanceSq, Pi.neg_apply, Pi.zero_apply, sub_zero]
  have hn : (fun θ => -f θ) = -f := rfl
  have hp : (fun θ => f θ) = f := rfl
  rw [hn, hp]
  exact hh

private theorem l2DistanceSq_add_zero_le (μ : Law) {f g : Configuration → ℝ}
    (hf : IsCore μ f) (hg : IsCore μ g) :
    l2DistanceSq μ (f + g) 0 ≤ 2 * l2DistanceSq μ f 0 + 2 * l2DistanceSq μ g 0 := by
  have h := l2DistanceSq_sub_zero_le μ hf.2.1.aestronglyMeasurable
    hg.2.1.neg.aestronglyMeasurable (aestronglyMeasurable_const (b := (0 : ℝ)))
  change l2DistanceSq μ (f - -g) 0 ≤ 2 * l2DistanceSq μ f 0 + 2 * l2DistanceSq μ (-g) 0 at h
  rw [sub_neg_eq_add, l2DistanceSq_neg_zero] at h
  exact h

private theorem quasi_sum_bound (μ : Law) (Q : (Configuration → ℝ) → ℝ≥0∞)
    (hzero : Q 0 = 0)
    (hadd : ∀ f g, IsCore μ f → IsCore μ g → Q (f + g) ≤ 2 * Q f + 2 * Q g)
    (u : ℕ → Core μ) (N : ℕ) :
    Q (corePartialSum μ u N).val ≤ ∑ i ∈ range N, (2 : ℝ≥0∞) ^ (i + 1) * Q (u i).val := by
  induction N generalizing u with
  | zero => simpa [corePartialSum] using hzero.le
  | succ N ih =>
    let v := fun j => u (j + 1)
    have heq : (corePartialSum μ u (N + 1)).val = (u 0).val + (corePartialSum μ v N).val := by
      simp only [corePartialSum]
      rw [Finset.sum_range_succ']
      exact add_comm _ _
    rw [heq]
    calc
      _ ≤ 2 * Q (u 0).val + 2 * Q (corePartialSum μ v N).val :=
        hadd _ _ (u 0).property (corePartialSum μ v N).property
      _ ≤ 2 * Q (u 0).val + 2 * ∑ i ∈ range N, (2 : ℝ≥0∞) ^ (i + 1) * Q (v i).val :=
        add_le_add_right (mul_le_mul' le_rfl (ih v)) _
      _ = _ := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        rw [add_comm]
        norm_num only [Nat.zero_add, pow_one]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        dsimp [v]
        ring

/-- A weighted finite-sum estimate avoids any implicit square-root norm
construction. The weights are sufficient for summable positive core series. -/
theorem preEnergy_corePartialSum_le (μ : Law) (u : ℕ → Core μ) (N : ℕ) :
    preEnergy μ (corePartialSum μ u N).val ≤
      ∑ i ∈ range N, (2 : ℝ≥0∞) ^ (i + 1) * preEnergy μ (u i).val :=
  quasi_sum_bound μ (preEnergy μ) (preEnergy_zero μ)
    (fun _ _ hf hg => preEnergy_add_le μ hf.1 hg.1) u N

theorem l2DistanceSq_corePartialSum_le (μ : Law) (u : ℕ → Core μ) (N : ℕ) :
    l2DistanceSq μ (corePartialSum μ u N).val 0 ≤
      ∑ i ∈ range N, (2 : ℝ≥0∞) ^ (i + 1) * l2DistanceSq μ (u i).val 0 :=
  quasi_sum_bound μ (fun f => l2DistanceSq μ f 0) (by simp [l2DistanceSq])
    (fun _ _ hf hg => l2DistanceSq_add_zero_le μ hf hg) u N

private theorem corePartialSum_sub {μ : Law} (u : ℕ → Core μ) {m n : ℕ} (hnm : n ≤ m) :
    (corePartialSum μ u m).val - (corePartialSum μ u n).val =
      (corePartialSum μ (fun j => u (n + j)) (m - n)).val := by
  have h := Finset.sum_range_add (fun i => (u i).val) n (m - n)
  rw [Nat.add_sub_of_le hnm] at h
  change (∑ i ∈ range m, (u i).val) - (∑ i ∈ range n, (u i).val) = _
  rw [h]
  simp only [corePartialSum, add_sub_cancel_left]

private theorem quasi_tail_bound (μ : Law) (Q : (Configuration → ℝ) → ℝ≥0∞)
    (hzero : Q 0 = 0)
    (hadd : ∀ f g, IsCore μ f → IsCore μ g → Q (f + g) ≤ 2 * Q f + 2 * Q g)
    (u : ℕ → Core μ) {m n : ℕ} (hnm : n ≤ m) :
    Q ((corePartialSum μ u m).val - (corePartialSum μ u n).val) ≤
      ∑' j : ℕ, (2 : ℝ≥0∞) ^ (j + n + 1) * Q (u (j + n)).val := by
  rw [corePartialSum_sub u hnm]
  refine (quasi_sum_bound μ Q hzero hadd _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (m - n), (2 : ℝ≥0∞) ^ (j + n + 1) * Q (u (j + n)).val := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Nat.add_comm n j] using mul_le_mul'
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by omega : j + 1 ≤ j + n + 1))
        (le_rfl : Q (u (n + j)).val ≤ Q (u (n + j)).val)
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- The single weighted cost used for both components of the graph norm. -/
def weightedCoreCost (μ : Law) (u : ℕ → Core μ) (i : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (i + 1) * (preEnergy μ (u i).val + l2DistanceSq μ (u i).val 0)

private theorem tailEnergy_bound (μ : Law) (u : ℕ → Core μ) {m n : ℕ} (hnm : n ≤ m) :
    preEnergy μ ((corePartialSum μ u m).val - (corePartialSum μ u n).val) ≤
      ∑' j : ℕ, weightedCoreCost μ u (j + n) := by
  refine (quasi_tail_bound μ (preEnergy μ) (preEnergy_zero μ)
    (fun _ _ hf hg => preEnergy_add_le μ hf.1 hg.1) u hnm).trans ?_
  apply ENNReal.tsum_le_tsum
  intro j
  exact mul_le_mul' le_rfl le_self_add

private theorem tailL2_bound (μ : Law) (u : ℕ → Core μ) {m n : ℕ} (hnm : n ≤ m) :
    l2DistanceSq μ ((corePartialSum μ u m).val - (corePartialSum μ u n).val) 0 ≤
      ∑' j : ℕ, weightedCoreCost μ u (j + n) := by
  refine (quasi_tail_bound μ (fun f => l2DistanceSq μ f 0) (by simp [l2DistanceSq])
    (fun _ _ hf hg => l2DistanceSq_add_zero_le μ hf hg) u hnm).trans ?_
  apply ENNReal.tsum_le_tsum
  intro j
  exact mul_le_mul' le_rfl le_add_self

/-- Summable weighted costs give an energy-Cauchy sequence of actual finite
core sums. -/
theorem energyCauchy_corePartialSum {μ : Law} {u : ℕ → Core μ}
    (hu : ∑' j, weightedCoreCost μ u j ≠ ⊤) : EnergyCauchy μ (corePartialSum μ u) := by
  have ht := ENNReal.tendsto_sum_nat_add (weightedCoreCost μ u) hu
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Iio_mem_nhds hε))
  refine ⟨N, fun m n hm hn => ?_⟩
  change preEnergy μ ((corePartialSum μ u m).val - (corePartialSum μ u n).val) < ε
  rcases le_total n m with hnm | hmn
  · exact (tailEnergy_bound μ u hnm).trans_lt (hN n hn)
  · have heq : (corePartialSum μ u m).val - (corePartialSum μ u n).val =
        -((corePartialSum μ u n).val - (corePartialSum μ u m).val) := by funext θ; simp
    rw [heq, preEnergy_neg]
    exact (tailEnergy_bound μ u hmn).trans_lt (hN m hm)

private theorem l2DistanceSq_zero_norm (μ : Law) (f : Configuration → ℝ) :
    l2DistanceSq μ f 0 = (eLpNorm f 2 (μ : Measure Configuration)) ^ (2 : ℕ) := by
  simp only [l2DistanceSq, Pi.zero_apply, sub_zero]

private theorem edist_core_toLp_sq (μ : Law) (f g : Core μ) :
    (edist (f.property.2.1.toLp f.val) (g.property.2.1.toLp g.val)) ^ (2 : ℕ) =
      l2DistanceSq μ f.val g.val := by
  rw [Lp.edist_toLp_toLp, l2DistanceSq]
  rw [show (fun θ => f.val θ - g.val θ) = f.val - g.val from rfl]

/-- The value components of summable weighted core series are Cauchy in the
actual `L²` quotient. -/
theorem cauchySeq_corePartialSum_toLp {μ : Law} {u : ℕ → Core μ}
    (hu : ∑' j, weightedCoreCost μ u j ≠ ⊤) :
    CauchySeq (fun N => (corePartialSum μ u N).property.2.1.toLp (corePartialSum μ u N).val) := by
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  have hpow : 0 < ε ^ (2 : ℕ) := pos_iff_ne_zero.mpr (ENNReal.pow_ne_zero hε.ne' 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_sum_nat_add (weightedCoreCost μ u) hu) (Iio_mem_nhds hpow))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hb : l2DistanceSq μ ((corePartialSum μ u m).val - (corePartialSum μ u n).val) 0 < ε ^ (2 : ℕ) := by
    rcases le_total n m with hnm | hmn
    · exact (tailL2_bound μ u hnm).trans_lt (hN n hn)
    · have heq : (corePartialSum μ u m).val - (corePartialSum μ u n).val =
          -((corePartialSum μ u n).val - (corePartialSum μ u m).val) := by funext θ; simp
      rw [heq, l2DistanceSq_neg_zero]
      exact (tailL2_bound μ u hmn).trans_lt (hN m hm)
  rw [l2DistanceSq_zero_norm] at hb
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, Lp.edist_toLp_toLp]
  exact hb

private theorem approximatesL2_of_toLp_tendsto {μ : Law} {u : ℕ → Core μ}
    {d : Lp ℝ 2 (μ : Measure Configuration)}
    (hd : Tendsto (fun n => (u n).property.2.1.toLp (u n).val) atTop (𝓝 d)) :
    ApproximatesL2 μ u (d : Configuration → ℝ) := by
  have ht := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
    (tendsto_iff_edist_tendsto_0.mp hd)
  have hp : Tendsto (fun n => (edist ((u n).property.2.1.toLp (u n).val) d) ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht
  apply hp.congr'
  apply Eventually.of_forall
  intro n
  change (edist ((u n).property.2.1.toLp (u n).val) d) ^ (2 : ℕ) = l2DistanceSq μ (u n).val (d : Configuration → ℝ)
  rw [l2DistanceSq]
  have heq : (fun θ => (u n).val θ - (d : Configuration → ℝ) θ) = (u n).val - d := rfl
  rw [heq, Lp.edist_def]
  congr 1
  exact eLpNorm_congr_ae ((u n).property.2.1.coeFn_toLp.sub EventuallyEq.rfl)

private theorem l2DistanceSq_toLp_tendsto_zero (μ : Law) {u : ℕ → Core μ}
    {d : Lp ℝ 2 (μ : Measure Configuration)}
    (hd : Tendsto (fun n => (u n).property.2.1.toLp (u n).val) atTop (𝓝 d)) :
    Tendsto (fun n => l2DistanceSq μ (u n).val 0) atTop
      (𝓝 (l2DistanceSq μ (d : Configuration → ℝ) 0)) := by
  have ht := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
    (hd.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (μ : Measure Configuration))) atTop (𝓝 0)))
  have heq : (edist d 0) ^ (2 : ℕ) = l2DistanceSq μ (d : Configuration → ℝ) 0 := by
    rw [Lp.edist_def, l2DistanceSq_zero_norm]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ : Measure Configuration)] with θ hθ
    simp only [Pi.sub_apply, hθ, Pi.zero_apply, sub_zero]
  simpa only [Function.comp_def, ENNReal.rpow_two, Lp.edist_toLp_zero,
    ← l2DistanceSq_zero_norm, heq] using ht

private theorem ae_le_corePartialSum_limit {μ : Law} {u : ℕ → Core μ}
    (hu0 : ∀ j θ, 0 ≤ (u j).val θ) {d : Lp ℝ 2 (μ : Measure Configuration)}
    (hd : Tendsto (fun N => (corePartialSum μ u N).property.2.1.toLp (corePartialSum μ u N).val)
      atTop (𝓝 d)) : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ j, (u j).val θ ≤ (d : Configuration → ℝ) θ := by
  obtain ⟨ns, hns, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hd).exists_seq_tendsto_ae
  have hae : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ N,
      ((corePartialSum μ u N).property.2.1.toLp (corePartialSum μ u N).val : Configuration → ℝ) θ =
        (corePartialSum μ u N).val θ :=
    ae_all_iff.mpr (fun N => (corePartialSum μ u N).property.2.1.coeFn_toLp)
  filter_upwards [hpoint, hae] with θ hθ hθeq j
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hθ
  have hlarge : ∀ᶠ n : ℕ in atTop, j < ns n := hns.tendsto_atTop (eventually_gt_atTop j)
  filter_upwards [hlarge] with n hn
  rw [hθeq (ns n)]
  dsimp only [corePartialSum]
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (fun i _ => hu0 i θ) (mem_range.mpr hn)

                                                                            
                                                                     
                                                                        
theorem exists_nonnegative_core_series {μ : Law} (hclos : Closable μ) (u : ℕ → Core μ)
    (hu : ∑' j, weightedCoreCost μ u j ≠ ⊤) (hu0 : ∀ j θ, 0 ≤ (u j).val θ) :
    ∃ f : Configuration → ℝ, Measurable f ∧ ClosedDomain μ f ∧
      formNormSq μ f ≤ ∑' j, weightedCoreCost μ u j ∧
      (∀ᵐ θ ∂(μ : Measure Configuration), ∀ j, (u j).val θ ≤ f θ) := by
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_corePartialSum_toLp hu)
  have hap := approximatesL2_of_toLp_tendsto hd
  have hEC := energyCauchy_corePartialSum hu
  obtain ⟨e, hefin, he⟩ := hEC.exists_finite_energy_limit
  have hclosed : HasClosedEnergy μ (d : Configuration → ℝ) e :=
    ⟨Lp.memLp d, hefin, corePartialSum μ u, hap, hEC, he⟩
  have hE : e ≤ ∑' j, (2 : ℝ≥0∞) ^ (j + 1) * preEnergy μ (u j).val := by
    apply le_of_tendsto he
    exact Eventually.of_forall fun N => (preEnergy_corePartialSum_le μ u N).trans (ENNReal.sum_le_tsum _)
  have hL : l2DistanceSq μ (d : Configuration → ℝ) 0 ≤
      ∑' j, (2 : ℝ≥0∞) ^ (j + 1) * l2DistanceSq μ (u j).val 0 := by
    apply le_of_tendsto (l2DistanceSq_toLp_tendsto_zero μ hd)
    exact Eventually.of_forall fun N => (l2DistanceSq_corePartialSum_le μ u N).trans (ENNReal.sum_le_tsum _)
  refine ⟨d, (Lp.stronglyMeasurable d).measurable, ⟨e, hclosed⟩, ?_, ae_le_corePartialSum_limit hu0 hd⟩
  rw [formNormSq, closedEnergy_eq_of_hasClosedEnergy hclos hclosed]
  refine (add_le_add hE hL).trans_eq ?_
  rw [← ENNReal.tsum_add]
  congr 1
  funext j
  exact (mul_add _ _ _).symm


private theorem geometric_quarter_weight (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (ε * (1 / 4 : ℝ) ^ (n + 1)) =
      ENNReal.ofReal ε * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_pow (by norm_num)]
  norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [mul_left_comm, ← mul_pow]
  congr 2
  have hh : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
    norm_num
  simpa only [one_div] using hh

private theorem geometric_half_sum : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  norm_num
  exact ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

theorem weightedCoreCost_tsum_le_of_geometric {μ : Law} (u : ℕ → Core μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcost : ∀ n, preEnergy μ (u n).val + l2DistanceSq μ (u n).val 0 ≤
      ENNReal.ofReal (ε * (1 / 4 : ℝ) ^ (n + 1))) :
    (∑' j, weightedCoreCost μ u j) ≤ ENNReal.ofReal ε := by
  calc
    _ ≤ ∑' j, ENNReal.ofReal ε * (1 / 2 : ℝ≥0∞) ^ (j + 1) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact (mul_le_mul_right (hcost j) ((2 : ℝ≥0∞) ^ (j + 1))).trans_eq
        (geometric_quarter_weight ε hε j)
    _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_left, geometric_half_sum, mul_one]

/-- A direct countable-union capacity estimate for nonnegative smooth core tests.
This applies to the source collision cutoffs without assuming a general lattice
property or countable subadditivity of the outer capacity. The open neighborhoods
and their admissibility are retained in the construction of the closed-domain test. -/
theorem capacity_iUnion_eq_zero_of_nonnegative_core_tests {μ : Law}
    (hclos : Closable μ) (A : ℕ → Set Configuration)
    (htest : ∀ n (δ : ℝ), 0 < δ →
      ∃ (O : Set Configuration) (u : Core μ),
        IsOpen O ∧ A n ⊆ O ∧ (∀ θ, 0 ≤ u.val θ) ∧
        (∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ u.val θ) ∧
        preEnergy μ u.val + l2DistanceSq μ u.val 0 ≤ ENNReal.ofReal δ) :
    capacity μ (⋃ n, A n) = 0 := by
  have hsmall : ∀ ε : ℝ, 0 < ε → capacity μ (⋃ n, A n) ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hδ : ∀ n : ℕ, 0 < ε * (1 / 4 : ℝ) ^ (n + 1) :=
      fun n => mul_pos hε (pow_pos (by norm_num) _)
    choose O u hO hA hu0 hu1 hcost using fun n => htest n _ (hδ n)
    have hbudget := weightedCoreCost_tsum_le_of_geometric u hε.le hcost
    have hfinite : (∑' j, weightedCoreCost μ u j) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget
    obtain ⟨f, _, hf, hfnorm, hfdom⟩ := exists_nonnegative_core_series hclos u hfinite hu0
    have hOpen : IsOpen (⋃ n, O n) := isOpen_iUnion hO
    have hadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (⋃ n, O n), 1 ≤ f θ := by
      apply (ae_restrict_iff' hOpen.measurableSet).mpr
      have hu1' : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ n, θ ∈ O n → 1 ≤ (u n).val θ :=
        ae_all_iff.mpr fun n => (ae_restrict_iff' (hO n).measurableSet).mp (hu1 n)
      filter_upwards [hfdom, hu1'] with θ hθ hθ1 hθO
      obtain ⟨n, hn⟩ := mem_iUnion.mp hθO
      exact (hθ1 n hn).trans (hθ n)
    have hsub : (⋃ n, A n) ⊆ ⋃ n, O n := iUnion_mono hA
    calc
      capacity μ (⋃ n, A n) ≤ openCapacity μ (⋃ n, O n) :=
        iInf_le_of_le _ (iInf_le_of_le ⟨hOpen, hsub⟩ le_rfl)
      _ ≤ formNormSq μ f := iInf_le_of_le f (iInf_le_of_le ⟨hf, hadm⟩ le_rfl)
      _ ≤ ENNReal.ofReal ε := hfnorm.trans hbudget
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  simpa only [zero_add, ENNReal.coe_nnreal_eq] using hsmall (ε : ℝ) (by exact_mod_cast hε)

end
end CollisionNoncollision
