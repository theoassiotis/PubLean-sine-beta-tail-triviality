module

public import CollisionNoncollision.TransitionTimeContinuity
public import CollisionNoncollision.DeterministicMarkov
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

                                                                               

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal Topology

noncomputable section

theorem measurable_uncurry_of_rightContinuous {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → Ω → E} (hm : ∀ t, Measurable (F t))
    (hc : ∀ ω t, ContinuousWithinAt (fun s => F s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => F p.1 p.2) := by
  let q (n : ℕ) (t : ℝ) : ℝ := (⌈((n : ℝ) + 1) * t⌉ : ℤ) / ((n : ℝ) + 1)
  have hmeas (n : ℕ) : Measurable (fun p : ℝ × Ω => F (q n p.1) p.2) := by
    have hk : Measurable (fun p : ℤ × Ω => F ((p.1 : ℝ) / ((n : ℝ) + 1)) p.2) :=
      measurable_from_prod_countable_right fun k => by
        simpa only using hm ((k : ℝ) / ((n : ℝ) + 1))
    exact hk.comp (((Int.measurable_ceil.comp (measurable_const.mul measurable_fst))).prodMk
      measurable_snd)
  have hlo (n : ℕ) (t : ℝ) : t ≤ q n t := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    simpa only [mul_comm] using Int.le_ceil (((n : ℝ) + 1) * t)
  have hhi (n : ℕ) (t : ℝ) : q n t ≤ t + 1 / ((n : ℝ) + 1) := by
    calc
      _ ≤ (((n : ℝ) + 1) * t + 1) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (Int.ceil_lt_add_one (((n : ℝ) + 1) * t)).le (by positivity)
      _ = _ := by field_simp
  apply measurable_of_tendsto_metrizable hmeas
  apply tendsto_pi_nhds.mpr
  intro p
  have hu : Tendsto (fun n : ℕ => p.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 p.1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hq : Tendsto (fun n => q n p.1) atTop (𝓝 p.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => hlo n p.1) (fun n => hhi n p.1)
  exact Filter.Tendsto.comp (hc p.2 p.1) (tendsto_nhdsWithin_iff.mpr
    ⟨hq, Eventually.of_forall fun n => hlo n p.1⟩)

theorem path_realTime_rightContinuous_joint (ω : Path) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => ω.val s.toNNReal) (Ici t) t := by
  have ht : Tendsto Real.toNNReal (𝓝[Ici t] t) (𝓝[Ici t.toNNReal] t.toNNReal) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_real_toNNReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.toNNReal_mono hs
  exact Filter.Tendsto.comp (ω.property.1 t.toNNReal) ht

theorem measurable_pathEval_realTime_joint :
    Measurable (fun p : ℝ × Path => p.2.val p.1.toNNReal) := by
  let : MetrizableSpace Configuration := metrizable_configuration
  have hcomp {E : Type} [TopologicalSpace E] [PseudoMetrizableSpace E]
      [MeasurableSpace E] [BorelSpace E] {f : State → E}
      (hf : Continuous f) (hm : Measurable f) :
      Measurable (fun p : ℝ × Path => f (p.2.val p.1.toNNReal)) := by
    exact measurable_uncurry_of_rightContinuous
      (fun t => hm.comp (measurable_pathEval t.toNNReal))
      (fun ω t => hf.continuousAt.tendsto.comp (path_realTime_rightContinuous_joint ω t))
  let empty := SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0
  let val : State → Configuration := Sum.elim id (fun _ => empty)
  let alive : State → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hvC : Continuous val := continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩
  have hv := hcomp hvC (measurable_id.sumElim measurable_const)
  have ha := hcomp (f := alive) (continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩)
    (measurable_const.sumElim measurable_const)
  have hr : Measurable (fun p : ℝ × Path =>
      if alive (p.2.val p.1.toNNReal) = 1 then Sum.inl (val (p.2.val p.1.toNNReal)) else cemetery) :=
    Measurable.ite (measurableSet_eq_fun ha measurable_const) (measurable_inl.comp hv) measurable_const
  convert hr using 1
  funext p
  cases p.2.val p.1.toNNReal <;> simp [alive, val, cemetery]

theorem measurable_pathEval_joint :
    Measurable (fun p : Time × Path => p.2.val p.1) := by
  convert measurable_pathEval_realTime_joint.comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd) using 1
  funext p
  simp only [Function.comp_apply, Real.toNNReal_coe]

theorem measurable_transition_realTime_joint {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {f : Configuration → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × Configuration => transition X.laws p.1.toNNReal f p.2) := by
  let : IsMarkovKernel X.laws := X.markov
  let κ : Kernel (ℝ × Configuration) Path :=
    X.laws.comap (fun p : ℝ × Configuration => p.2) measurable_snd
  have hm : Measurable (fun p : (ℝ × Configuration) × Path =>
      onState f (p.2.val p.1.1.toNNReal)) :=
    (hf.sumElim measurable_const).comp (measurable_pathEval_realTime_joint.comp
      ((measurable_fst.fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem ae_time_transition_eq_of_fixedTime_ae {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {f : Configuration → ℝ} (hf : Measurable f)
    (hfixed : ∀ t : Time, 0 < t → transition X.laws t f =ᵐ[(μ : Measure Configuration)] f) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      transition X.laws t.toNNReal f θ = f θ := by
  apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ).restrict (Ioi 0))
    (ν := (μ : Measure Configuration))
    (measurableSet_eq_fun (measurable_transition_realTime_joint X hf) (hf.comp measurable_snd))).mp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hfixed t.toNNReal (Real.toNNReal_pos.mpr ht)

end
end CollisionNoncollision

end
