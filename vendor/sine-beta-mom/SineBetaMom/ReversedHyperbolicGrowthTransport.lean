module

public import SineBetaMom.ReversedHyperbolicGrowthHorizontal
public import SineBetaMom.BrownianWeightedIntegralPathLaw
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The common-envelope event as a predicate on the vertical Brownian path
and the continuous horizontal path in physical time. -/
def reversedHyperbolicUpwardGrowthEvent (β δ η : ℝ) : Set (OneSidedRealPath × OneSidedRealPath) :=
  {p | ∃ C ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1,
    C⁻¹*t^(-hyperbolicDecayRate β δ+η) ≤ reversedHyperbolicUpwardY β δ p.1 t ∧
    reversedHyperbolicUpwardY β δ p.1 t ≤ C*t^(-hyperbolicDecayRate β δ-η) ∧
    |p.2 (reversedHyperbolicPhysicalTime β t).toNNReal| ≤ C*t^(-hyperbolicDecayRate β δ-η)}

private def reversedHyperbolicUpwardGrowthAt (β δ η C t : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : Prop :=
  C⁻¹*t^(-hyperbolicDecayRate β δ+η) ≤ reversedHyperbolicUpwardY β δ p.1 t ∧
    reversedHyperbolicUpwardY β δ p.1 t ≤ C*t^(-hyperbolicDecayRate β δ-η) ∧
    |p.2 (reversedHyperbolicPhysicalTime β t).toNNReal| ≤ C*t^(-hyperbolicDecayRate β δ-η)

private theorem reversedHyperbolicUpwardGrowthAt_mono
    (β δ η : ℝ) {t C D : ℝ} (ht : 0 < t) (hC : 0 < C) (hCD : C ≤ D)
    {p : OneSidedRealPath × OneSidedRealPath} (hp : reversedHyperbolicUpwardGrowthAt β δ η C t p) :
    reversedHyperbolicUpwardGrowthAt β δ η D t p := by
  have hP (s : ℝ) : 0 ≤ t^s := Real.rpow_nonneg ht.le _
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC hCD) (hP _)).trans hp.1,
    hp.2.1.trans (mul_le_mul_of_nonneg_right hCD (hP _)),
    hp.2.2.trans (mul_le_mul_of_nonneg_right hCD (hP _))⟩

private theorem measurableSet_reversedHyperbolicUpwardGrowthAt (β δ η C t : ℝ) :
    MeasurableSet {p | reversedHyperbolicUpwardGrowthAt β δ η C t p} := by
  let v := reversedHyperbolicPhysicalTime β t
  have h1 : Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      reversedHyperbolicUpwardY β δ p.1 t) :=
    Real.continuous_exp.measurable.comp
      (((ContinuousMap.measurable_eval v.toNNReal).comp measurable_fst).sub measurable_const)
  have h2 : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => |p.2 v.toNNReal|) :=
    continuous_abs.measurable.comp ((ContinuousMap.measurable_eval v.toNNReal).comp measurable_snd)
  exact (measurableSet_le measurable_const h1).inter
    ((measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const))

private theorem reversedHyperbolicUpwardGrowthAt_of_rational (β δ η C : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath)
    (h : ∀ q : ℚ, (q:ℝ) ∈ Ioc (0:ℝ) 1 → reversedHyperbolicUpwardGrowthAt β δ η C q p)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : reversedHyperbolicUpwardGrowthAt β δ η C t p := by
  obtain ⟨q,_,hq₁,hq₂⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hq : ∀ᶠ n in atTop, (q n : ℝ) ∈ Ioc (0:ℝ) 1 := by
    have hpos : ∀ᶠ n in atTop, (0 : ℝ) < (q n : ℝ) := hq₂ (Ioi_mem_nhds ht.1)
    filter_upwards [hpos] with n hn
    exact ⟨hn,(hq₁ n).le.trans ht.2⟩
  have hPop := hq.mono fun n hn => h (q n) hn
  have hT : ContinuousAt (reversedHyperbolicPhysicalTime β) t :=
    (Real.continuousAt_log ht.1.ne').const_mul _
  have hT' : ContinuousAt (fun u => (reversedHyperbolicPhysicalTime β u).toNNReal) t :=
    continuous_real_toNNReal.continuousAt.comp hT
  have hY : ContinuousAt (reversedHyperbolicUpwardY β δ p.1) t :=
    (continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) _).continuousAt.comp hT
  have hX : ContinuousAt (fun u => |p.2 (reversedHyperbolicPhysicalTime β u).toNNReal|) t :=
    (p.2.continuous.continuousAt.comp hT').abs
  have hPower (s : ℝ) : ContinuousAt (fun u : ℝ => u^s) t :=
    Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne')
  refine ⟨?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto
      (((hPower _).const_mul C⁻¹).tendsto.comp hq₂) (hY.tendsto.comp hq₂) (hPop.mono fun _ h' => h'.1)
  · exact le_of_tendsto_of_tendsto
      (hY.tendsto.comp hq₂) (((hPower _).const_mul C).tendsto.comp hq₂) (hPop.mono fun _ h' => h'.2.1)
  · exact le_of_tendsto_of_tendsto
      (hX.tendsto.comp hq₂) (((hPower _).const_mul C).tendsto.comp hq₂) (hPop.mono fun _ h' => h'.2.2)

theorem measurableSet_reversedHyperbolicUpwardGrowthEvent (β δ η : ℝ) :
    MeasurableSet (reversedHyperbolicUpwardGrowthEvent β δ η) := by
  classical
  let E (n : ℕ) (q : ℚ) :=
    {p | (q:ℝ) ∈ Ioc (0:ℝ) 1 → reversedHyperbolicUpwardGrowthAt β δ η (n+1) q p}
  have hE (n : ℕ) (q : ℚ) : MeasurableSet (E n q) := by
    by_cases hq : (q:ℝ) ∈ Ioc (0:ℝ) 1
    · simpa only [E,hq,true_implies] using measurableSet_reversedHyperbolicUpwardGrowthAt β δ η (n+1) q
    · have hAll : E n q = univ := by
        ext p
        exact ⟨fun _ => mem_univ _,fun _ h => (hq h).elim⟩
      rw [hAll]
      exact MeasurableSet.univ
  have hEq : reversedHyperbolicUpwardGrowthEvent β δ η = ⋃ n : ℕ, ⋂ q : ℚ, E n q := by
    ext p
    simp only [mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨C,hC,h⟩
      obtain ⟨n,hn⟩ := exists_nat_ge C
      have hn' : C ≤ (n:ℝ)+1 := hn.trans (le_add_of_nonneg_right zero_le_one)
      exact ⟨n,fun q hq => reversedHyperbolicUpwardGrowthAt_mono β δ η hq.1
        (zero_lt_one.trans_le hC) hn' (h q hq)⟩
    · rintro ⟨n,hn⟩
      exact ⟨(n:ℝ)+1,le_add_of_nonneg_left (Nat.cast_nonneg _),
        reversedHyperbolicUpwardGrowthAt_of_rational β δ η _ p hn⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter (hE n)

/-- The checked joint clock law transfers the upward bounds to the actual
continuous horizontal weighted-sum process. -/
theorem ae_reversedHyperbolicUpward_growth_of_weightedLeftSums {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ η : ℝ} (hβ : 0 < β) (hδ : -1/2 < δ) (hη : 0 < η)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    ∀ᵐ p ∂μB.prod μW, (p.1,X p) ∈ reversedHyperbolicUpwardGrowthEvent β δ η := by
  let d := -δ-1
  let G (p : OneSidedRealPath × OneSidedRealPath) := hyperbolicHorizontalClockPath d p.1 p.2
  have hd : d+1/2 = -(δ+1/2) := by unfold d; ring
  have hLaw := map_hyperbolicHorizontalPath_eq_clock hB hW d hX h0 (by simpa only [hd] using hLeft)
  let g (p : OneSidedRealPath × ℝ) :=
    hyperbolicHeight (d+1/2) (extendOneSidedPath p.1) p.2
  have hg : Measurable g := by
    have hE : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
      continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
    exact (Real.continuous_exp.comp (hE.sub (continuous_snd.const_mul (d+1/2)))).measurable
  have hc (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _
  have hG : Measurable G := measurable_brownianWeightedClockPath hg hc
  let E := reversedHyperbolicUpwardGrowthEvent β δ η
  have hE : MeasurableSet E := measurableSet_reversedHyperbolicUpwardGrowthEvent β δ η
  have hp : ∀ᵐ p ∂μB.prod μW, (p.1,G p) ∈ E := by
    filter_upwards [ae_reversedHyperbolicUpward_bounds hB hW hβ hδ hη] with p hp
    obtain ⟨C,hC,hPoint⟩ := hp
    refine ⟨C,hC,fun t ht => ?_⟩
    have hv := hPoint t ht
    exact ⟨hv.1,hv.2.1,by
      simpa only [G,hyperbolicHorizontalClockPath_apply,hd,reversedHyperbolicUpwardX,
        Real.coe_toNNReal _ (reversedHyperbolicPhysicalTime_nonneg hβ ht)] using hv.2.2⟩
  have hObs : ∀ᵐ p ∂(μB.prod μW).map (fun p => (p.1,G p)), p ∈ E :=
    (ae_map_iff (measurable_fst.prodMk hG).aemeasurable hE).2 hp
  rw [← hLaw] at hObs
  exact (ae_map_iff (measurable_fst.prodMk hX).aemeasurable hE).1 hObs

end SineBetaMom

end
