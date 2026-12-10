module

public import SineBetaMom.ReversedHyperbolicPastBoundary
public import SineBetaMom.BrownianGrowth
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- The endpoint observable for a continuous horizontal path, read at ages
tending to infinity. -/
noncomputable def hyperbolicPhysicalHorizontalEndpoint (p : OneSidedRealPath) : ℝ :=
  limUnder atTop fun n : ℕ => p n

theorem measurable_hyperbolicPhysicalHorizontalEndpoint :
    Measurable hyperbolicPhysicalHorizontalEndpoint :=
  (StronglyMeasurable.limUnder (l := atTop) fun n : ℕ =>
    (ContinuousMap.measurable_eval (n : ℝ≥0)).stronglyMeasurable).measurable

theorem hyperbolicPhysicalHorizontalEndpoint_eq_of_tendsto {p : OneSidedRealPath} {L : ℝ}
    (h : Tendsto (fun u : ℝ≥0 => p u) atTop (𝓝 L)) :
    hyperbolicPhysicalHorizontalEndpoint p = L :=
  (h.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).limUnder_eq

private theorem oneSidedPath_tendsto_atTop_iff_rat (p : OneSidedRealPath) (L : ℝ) :
    Tendsto (fun t : ℝ≥0 => p t) atTop (𝓝 L) ↔
      Tendsto (fun q : ℚ => p (q : ℝ).toNNReal) atTop (𝓝 L) := by
  constructor
  · intro h
    exact h.comp (tendsto_real_toNNReal_atTop.comp ((tendsto_ratCast_atTop_iff (R := ℝ)).2 tendsto_id))
  · intro h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp (h (ε/2) (half_pos hε))
    refine eventually_atTop.mpr ⟨(q₀ : ℝ).toNNReal,fun t ht => ?_⟩
    obtain ⟨seq,_,hseq₁,hseq₂⟩ := Real.exists_seq_rat_strictMono_tendsto (-(t : ℝ))
    let q (n : ℕ) : ℚ := -(seq n)
    have hq (n : ℕ) : (t : ℝ) < (q n : ℝ) := by
      simpa [q] using neg_lt_neg (hseq₁ n)
    have h₀ : (q₀ : ℝ) ≤ (t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ht)
    have hlim : Tendsto (fun n => dist (p (q n : ℝ).toNNReal) L) atTop (𝓝 (dist (p t) L)) := by
      have hqT : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
        simpa [q] using hseq₂.neg
      have hqTN : Tendsto (fun n => (q n : ℝ).toNNReal) atTop (𝓝 t) := by
        simpa using tendsto_real_toNNReal hqT
      exact ((p.continuous.tendsto t).comp hqTN).dist tendsto_const_nhds
    have hle : dist (p t) L ≤ ε/2 := le_of_tendsto hlim (Eventually.of_forall fun n =>
      (hq₀ _ (Rat.cast_le.mp (h₀.trans (hq n).le))).le)
    exact hle.trans_lt (half_lt_self hε)

private theorem measurableSet_hyperbolicPhysicalHorizontalEndpoint_limit :
    MeasurableSet {p : OneSidedRealPath | Tendsto (fun t : ℝ≥0 => p t) atTop
      (𝓝 (hyperbolicPhysicalHorizontalEndpoint p))} := by
  simpa only [oneSidedPath_tendsto_atTop_iff_rat] using
    (measurableSet_tendsto_fun (l := (atTop : Filter ℚ))
      (fun q => ContinuousMap.measurable_eval (q : ℝ).toNNReal)
      measurable_hyperbolicPhysicalHorizontalEndpoint)

/-- The clock representation converges along the entire positive physical
time axis to the Brownian evaluation at its total clock. -/
theorem ae_tendsto_hyperbolicHorizontalClockPath_atTop {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    [IsProbabilityMeasure μW] {δ : ℝ} (hδ : -1/2 < δ) :
    ∀ᵐ p ∂μB.prod μW, Tendsto (fun t : ℝ≥0 => hyperbolicHorizontalClockPath δ p.1 p.2 t) atTop
      (𝓝 (p.2 (hyperbolicTotalClock (δ+1/2) (extendOneSidedPath p.1)).toNNReal)) := by
  let c := δ+1/2
  have hc : 0 < c := by unfold c; linarith
  have hFirst : MeasurePreserving (Prod.fst : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)
      (μB.prod μW) μB := measurePreserving_fst
  have hGood := hFirst.quasiMeasurePreserving.ae (ae_oneSidedBrownian_sublinear hB)
  filter_upwards [hGood] with p hp
  obtain ⟨M,hM⟩ := exists_oneSidedPath_abs_le_add_mul hp (half_pos hc)
  have hExt (u : ℝ) (hu : 0 ≤ u) :
      |extendOneSidedPath p.1 u| ≤ (M : ℝ) + c/2*u := by
    simpa only [extendOneSidedPath, Real.coe_toNNReal _ hu] using hM u.toNNReal
  have hTail (t : ℝ≥0) := hyperbolicTotalClock_sub_clock_le (continuous_extendOneSidedPath p.1)
    (show c/2 < c by linarith) hExt (u := (t : ℝ)) t.coe_nonneg
  have hCoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hErr : Tendsto (fun t : ℝ≥0 => (Real.exp (2*(M : ℝ))/(2*(c-c/2))) *
      Real.exp (-(2*(c-c/2))*(t : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hCoe.const_mul_atTop_of_neg (show -(2*(c-c/2)) < 0 by linarith))).const_mul
        (Real.exp (2*(M : ℝ))/(2*(c-c/2)))
    simpa using h
  have hDiff : Tendsto (fun t : ℝ≥0 => hyperbolicTotalClock c (extendOneSidedPath p.1) -
      hyperbolicClock c (extendOneSidedPath p.1) (t : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hTail t).1) (fun t => (hTail t).2) hErr
  have hC : Tendsto (fun t : ℝ≥0 => hyperbolicClock c (extendOneSidedPath p.1) (t : ℝ)) atTop
      (𝓝 (hyperbolicTotalClock c (extendOneSidedPath p.1))) := by
    have hConst : Tendsto (fun _ : ℝ≥0 => hyperbolicTotalClock c (extendOneSidedPath p.1)) atTop
        (𝓝 (hyperbolicTotalClock c (extendOneSidedPath p.1))) := tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using hConst.sub hDiff
  exact (p.2.continuous.tendsto _).comp (tendsto_real_toNNReal hC)

/-- The checked joint clock law puts the physical horizontal endpoint on the
original weighted-sum space and preserves its joint law with the whole path. -/
theorem hyperbolicWeightedProcess_endpoint_of_joint_clockLaw {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    [IsProbabilityMeasure μW] {δ : ℝ} (hδ : -1/2 < δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (hLaw : (μB.prod μW).map (fun p => (p.1,X p)) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) :
    (∀ᵐ p ∂μB.prod μW, Tendsto (fun t : ℝ≥0 => X p t) atTop
      (𝓝 (hyperbolicPhysicalHorizontalEndpoint (X p)))) ∧
    (μB.prod μW).map (fun p => (p.1,X p,hyperbolicPhysicalHorizontalEndpoint (X p))) =
      (μB.prod μW).map (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2,
        p.2 (hyperbolicTotalClock (δ+1/2) (extendOneSidedPath p.1)).toNNReal)) := by
  let G (p : OneSidedRealPath × OneSidedRealPath) := hyperbolicHorizontalClockPath δ p.1 p.2
  let Z (p : OneSidedRealPath × OneSidedRealPath) :=
    p.2 (hyperbolicTotalClock (δ+1/2) (extendOneSidedPath p.1)).toNNReal
  let g (w : OneSidedRealPath × ℝ) := hyperbolicHeight (δ+1/2) (extendOneSidedPath w.1) w.2
  have hg : Measurable g := by
    have he : Continuous (fun w : OneSidedRealPath × ℝ => w.1 w.2.toNNReal) :=
      continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
    exact (Real.continuous_exp.comp (he.sub (continuous_snd.const_mul (δ+1/2)))).measurable
  have hc (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _
  have hG : Measurable G := measurable_brownianWeightedClockPath hg hc
  have hLim := ae_tendsto_hyperbolicHorizontalClockPath_atTop hB (μW := μW) hδ
  have hZ : (fun p => hyperbolicPhysicalHorizontalEndpoint (G p)) =ᵐ[μB.prod μW] Z :=
    hLim.mono fun _ h => hyperbolicPhysicalHorizontalEndpoint_eq_of_tendsto h
  let S := {p : OneSidedRealPath | Tendsto (fun t : ℝ≥0 => p t) atTop
    (𝓝 (hyperbolicPhysicalHorizontalEndpoint p))}
  have hS : MeasurableSet S := measurableSet_hyperbolicPhysicalHorizontalEndpoint_limit
  have hGS : ∀ᵐ p ∂μB.prod μW, G p ∈ S := by
    filter_upwards [hLim,hZ] with p hp he
    change Tendsto (fun t : ℝ≥0 => G p t) atTop (𝓝 (hyperbolicPhysicalHorizontalEndpoint (G p)))
    rwa [he]
  have hMarg := congrArg (Measure.map (Prod.snd : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)) hLaw
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hX),
    Measure.map_map measurable_snd (measurable_fst.prodMk hG)] at hMarg
  constructor
  · have h : ∀ᵐ p ∂(μB.prod μW).map G, p ∈ S := (ae_map_iff hG.aemeasurable hS).2 hGS
    change (μB.prod μW).map X = (μB.prod μW).map G at hMarg
    rw [← hMarg] at h
    exact (ae_map_iff hX.aemeasurable hS).1 h
  · let A (p : OneSidedRealPath × OneSidedRealPath) :=
      (p.1,p.2,hyperbolicPhysicalHorizontalEndpoint p.2)
    have hA : Measurable A := measurable_fst.prodMk
      (measurable_snd.prodMk (measurable_hyperbolicPhysicalHorizontalEndpoint.comp measurable_snd))
    have hJ := congrArg (Measure.map A) hLaw
    rw [Measure.map_map hA (measurable_fst.prodMk hX), Measure.map_map hA (measurable_fst.prodMk hG)] at hJ
    refine hJ.trans (Measure.map_congr ?_)
    exact hZ.mono fun _ h => by simp only [A, Function.comp_def, G, Z, h]

end SineBetaMom

end
