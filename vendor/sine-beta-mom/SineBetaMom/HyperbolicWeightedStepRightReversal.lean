module

public import SineBetaMom.HyperbolicWeightedStepRight
public import SineBetaMom.ReversedCanonicalRawPastSignedSwap
import SineBetaMom.CJGaussianPrefixProbability
import SineBetaMom.BrownianUniformMeshConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

private theorem neg_phaseEulerUniformGrid_complement (a b : ℝ) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    -phaseEulerUniformGrid a b n (n-k) = phaseEulerUniformGrid (-b) (-a) n k := by
  have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold phaseEulerUniformGrid
  rw [Nat.cast_sub hk]
  field_simp
  ring

/-- Reversal of the positive-time weighted left grid gives exactly the
chronological negative-time right grid, with a minus sign in the horizontal
increment and normalization by the earlier logarithmic height. -/
theorem hyperbolicNormalizedRightSum_eq_reversedPositive
    {P : PhaseModel} (c : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (n : ℕ) (ω : P.Sample) (p : OneSidedRealPath × OneSidedRealPath)
    (hD : ∀ t ≤ 0, P.noise t ω = reversedCanonicalSignedSwap (negativeBrownianDriver p t)) :
    hyperbolicNormalizedRightSum P c a b n ω =
      -(brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (hyperbolicHeight (-c) (extendOneSidedPath p.1)) (-b) (-a) n p.2) /
          hyperbolicHeight (-c) (extendOneSidedPath p.1) (-a) := by
  rw [brownianUniformWeightedSum_eq_sum_range,← Finset.sum_neg_distrib,Finset.sum_div]
  by_cases hn : n = 0
  · simp [hyperbolicNormalizedRightSum,hn]
  let τ := phaseEulerUniformGrid a b n
  let σ := phaseEulerUniformGrid (-b) (-a) n
  let Y := hyperbolicHeight (-c) (extendOneSidedPath p.1)
  have hτ₀ (k : ℕ) (hk : k ≤ n) : τ k ≤ 0 :=
    (phaseEulerUniformGrid_mem_Icc hab (Nat.pos_of_ne_zero hn) hk).2.trans hb
  have ha : a ≤ 0 := hab.trans hb
  have hRel (u : ℝ) (hu : u ≤ 0) :
      hyperbolicRelativeWeight P c a u ω = Y (-u)/Y (-a) := by
    unfold hyperbolicRelativeWeight Y hyperbolicHeight extendOneSidedPath
    change Real.exp ((P.noise u ω).2-(P.noise a ω).2-c*(u-a)) = _
    rw [hD u hu,hD a ha,← Real.exp_sub]
    simp only [reversedCanonicalSignedSwap_apply,negativeBrownianDriver]
    congr 1
    ring
  have hHoriz (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
      (noiseIncrement P u v ω).1 = p.2 (-v).toNNReal-p.2 (-u).toNNReal := by
    change (P.noise v ω).1-(P.noise u ω).1 = _
    rw [hD u hu,hD v hv]
    simp only [reversedCanonicalSignedSwap_apply,negativeBrownianDriver]
    ring
  change (∑ j ∈ Finset.range n, hyperbolicRelativeWeight P c a (τ (j+1)) ω *
    (noiseIncrement P (τ j) (τ (j+1)) ω).1) = _
  conv_lhs =>
    rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  let k := n-1-j
  have hK : k = n-(j+1) := by dsimp [k]; omega
  have hK' : k+1 = n-j := by dsimp [k]; omega
  have hKle : k ≤ n := by dsimp [k]; omega
  have hKsle : k+1 ≤ n := by dsimp [k]; omega
  have hL : -τ k = σ (j+1) := by
    rw [hK]
    exact neg_phaseEulerUniformGrid_complement a b (Nat.pos_of_ne_zero hn) (Nat.succ_le_of_lt hjn)
  have hR : -τ (k+1) = σ j := by
    rw [hK']
    exact neg_phaseEulerUniformGrid_complement a b (Nat.pos_of_ne_zero hn) hjn.le
  change hyperbolicRelativeWeight P c a (τ (k+1)) ω *
    (noiseIncrement P (τ k) (τ (k+1)) ω).1 =
      -(Y (σ j) * (p.2 (σ (j+1)).toNNReal-p.2 (σ j).toNNReal))/Y (-a)
  rw [hRel _ (hτ₀ _ hKsle),hHoriz _ _ (hτ₀ _ hKle) (hτ₀ _ hKsle),hR,hL]
  ring

/-- The right-sum limit is the normalized reversed increment of the
same positive-time weighted horizontal path. -/
theorem tendstoInMeasure_hyperbolicNormalizedRightSum_of_reversedPositive
    {P : PhaseModel} (c : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    {μB μW : Measure OneSidedRealPath} [IsProbabilityMeasure μB] [IsProbabilityMeasure μW]
    {p : P.Sample → OneSidedRealPath × OneSidedRealPath}
    (hp : MeasurePreserving p P.law (μB.prod μW))
    (hD : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω = reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t))
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (hLeft : ∀ u v : ℝ≥0, u ≤ v → TendstoInMeasure (μB.prod μW)
      (fun n (z : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun t (w : OneSidedRealPath) => w t)
          (hyperbolicHeight (-c) (extendOneSidedPath z.1)) (u:ℝ) (v:ℝ) n z.2)
      atTop (fun z => X z v-X z u)) :
    TendstoInMeasure P.law (hyperbolicNormalizedRightSum P c a b) atTop
      (fun ω => (X (p ω) (-b).toNNReal-X (p ω) (-a).toNNReal) /
        hyperbolicHeight (-c) (extendOneSidedPath (p ω).1) (-a)) := by
  let u := (-b).toNNReal
  let v := (-a).toNNReal
  have hu : (u:ℝ) = -b := Real.coe_toNNReal _ (neg_nonneg.mpr hb)
  have hv : (v:ℝ) = -a := Real.coe_toNNReal _ (neg_nonneg.mpr (hab.trans hb))
  have huv : u ≤ v := Real.toNNReal_mono (neg_le_neg hab)
  let Y (t : ℝ) (z : OneSidedRealPath × OneSidedRealPath) :=
    hyperbolicHeight (-c) (extendOneSidedPath z.1) t
  let S (n : ℕ) (z : OneSidedRealPath × OneSidedRealPath) :=
    brownianUniformWeightedSum (fun t (w : OneSidedRealPath) => w t)
      (fun t => Y t z) (-b) (-a) n z.2
  let R (z : OneSidedRealPath × OneSidedRealPath) := X z u-X z v
  have hYm (t : ℝ) : Measurable (Y t) :=
    Real.continuous_exp.measurable.comp
      (((ContinuousMap.measurable_eval t.toNNReal).comp measurable_fst).sub_const _)
  have hSm (n : ℕ) : Measurable (S n) := by
    simp only [S,brownianUniformWeightedSum_eq_sum_range]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    let t := phaseEulerUniformGrid (-b) (-a) n
    have hWm (s : ℝ) : Measurable (fun z : OneSidedRealPath × OneSidedRealPath => z.2 s.toNNReal) :=
      (ContinuousMap.measurable_eval s.toNNReal).comp measurable_snd
    exact (hYm (t j)).mul ((hWm (t (j+1))).sub (hWm (t j)))
  have hRm : Measurable R :=
    ((ContinuousMap.measurable_eval u).comp hX).sub ((ContinuousMap.measurable_eval v).comp hX)
  have hL : TendstoInMeasure (μB.prod μW) S atTop (fun z => X z v-X z u) := by
    simpa only [hu,hv,Y,S] using hLeft u v huv
  have hRL : TendstoInMeasure (μB.prod μW) (fun n z => -S n z) atTop R := by
    simpa only [neg_sub,R] using
      tendstoInMeasure_map_continuous_real (fun n => (hSm n).aemeasurable) hL
        (g := Neg.neg) continuous_neg
  have hDiv := tendstoInMeasure_divide_measurable_rv (fun n => (hSm n).neg) (hYm (-a)) hRL
  have hPull := tendstoInMeasure_measurePreserving_comp hp
    (Eventually.of_forall fun n => ((hSm n).neg).div (hYm (-a))) (hRm.div (hYm (-a))) hDiv
  refine hPull.congr_left fun n => ?_
  filter_upwards [hD] with ω hω
  exact (hyperbolicNormalizedRightSum_eq_reversedPositive c hab hb n ω (p ω) hω).symm

/-- The log-time geometry determines the normalized chronological horizontal
Itô limit before time zero and shares the global left-sum error controls. -/
theorem exists_hyperbolicNormalizedLeftLimit_agree_reversedPositive
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (c : ℝ)
    {μB μW : Measure OneSidedRealPath} [IsProbabilityMeasure μB] [IsProbabilityMeasure μW]
    {p : P.Sample → OneSidedRealPath × OneSidedRealPath}
    (hp : MeasurePreserving p P.law (μB.prod μW))
    (hD : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω = reversedCanonicalSignedSwap (negativeBrownianDriver (p ω) t))
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (hLeft : ∀ u v : ℝ≥0, u ≤ v → TendstoInMeasure (μB.prod μW)
      (fun n (z : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun t (w : OneSidedRealPath) => w t)
          (hyperbolicHeight (-c) (extendOneSidedPath z.1)) (u:ℝ) (v:ℝ) n z.2)
      atTop (fun z => X z v-X z u)) :
    ∃ J : ℝ → ℝ → P.Sample → ℝ, HyperbolicNormalizedLeftLimit P c J ∧
      ∀ a b, b ≤ 0 → J a b = fun ω => (X (p ω) (-b).toNNReal-X (p ω) (-a).toNNReal) /
        hyperbolicHeight (-c) (extendOneSidedPath (p ω).1) (-a) :=
  exists_hyperbolicNormalizedLeftLimit_agree_right_before hNoise fun _ _ hab hb =>
    tendstoInMeasure_hyperbolicNormalizedRightSum_of_reversedPositive c hab hb hp hD hX hLeft

end SineBetaMom

end
