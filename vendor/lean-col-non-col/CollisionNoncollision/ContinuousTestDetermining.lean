module

public import CollisionNoncollision.SeparatingCore
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.PiSystem

                                                                      
                                                                            

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology

noncomputable section

private abbrev TestIndex := Finset (ℕ × ℚ) × ℕ

private def coordinateBox {μ : Law} (g : ℕ → Core μ) (s : Finset (ℕ × ℚ)) : Set Configuration :=
  {θ | ∀ j ∈ s, (g j.1).val θ ≤ (j.2 : ℝ)}

private def boxTest {μ : Law} (g : ℕ → Core μ) (s : Finset (ℕ × ℚ)) (k : ℕ)
    (θ : Configuration) : ℝ :=
  ∏ j ∈ s, (1 - Real.smoothTransition (((k : ℝ) + 1) * ((g j.1).val θ - (j.2 : ℝ))))

private theorem continuous_boxTest {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val) (s : Finset (ℕ × ℚ)) (k : ℕ) :
    Continuous (boxTest g s k) := by
  apply continuous_finsetProd
  intro j _
  exact continuous_const.sub (Real.smoothTransition.continuous.comp
    (continuous_const.mul ((hg j.1).sub continuous_const)))

private theorem boxTest_mem_Icc {μ : Law} (g : ℕ → Core μ)
    (s : Finset (ℕ × ℚ)) (k : ℕ) (θ : Configuration) : boxTest g s k θ ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · calc
      _ ≤ ∏ _j ∈ s, (1 : ℝ) := Finset.prod_le_prod₀
        (fun j _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (fun j _ => sub_le_self _ (Real.smoothTransition.nonneg _))
      _ = 1 := by simp

private theorem factor_tendsto_sublevel (v a : ℝ) :
    Tendsto (fun k : ℕ => 1 - Real.smoothTransition (((k : ℝ) + 1) * (v - a)))
      atTop (𝓝 (if v ≤ a then 1 else 0)) := by
  by_cases h : v ≤ a
  · have he (k : ℕ) : Real.smoothTransition (((k : ℝ) + 1) * (v - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
    simpa only [h, ite_true, he, sub_zero] using tendsto_const_nhds
  · have hp : 0 < v - a := sub_pos.mpr (lt_of_not_ge h)
    have hlarge : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [hlarge.eventually (eventually_ge_atTop (1 / (v - a)))] with k hk
    have hh : 1 ≤ ((k : ℝ) + 1) * (v - a) := (div_le_iff₀ hp).mp hk
    simp only [Real.smoothTransition.one_of_one_le hh, sub_self]

private theorem boxTest_tendsto_indicator {μ : Law} (g : ℕ → Core μ)
    (s : Finset (ℕ × ℚ)) (θ : Configuration) :
    Tendsto (fun k => boxTest g s k θ) atTop
      (𝓝 ((coordinateBox g s).indicator (fun _ => (1 : ℝ)) θ)) := by
  have hh := tendsto_finsetProd s (fun j _ => factor_tendsto_sublevel ((g j.1).val θ) (j.2 : ℝ))
  have he : (∏ j ∈ s, if (g j.1).val θ ≤ (j.2 : ℝ) then (1 : ℝ) else 0) =
      (coordinateBox g s).indicator (fun _ => (1 : ℝ)) θ := by
    by_cases h : θ ∈ coordinateBox g s
    · have hs : ∀ j ∈ s, (g j.1).val θ ≤ (j.2 : ℝ) := h
      rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun j hj => ite_eq_left (hs j hj)
    · have hs : ∃ j ∈ s, ¬ (g j.1).val θ ≤ (j.2 : ℝ) := by
        by_contra hn
        apply h
        intro j hj
        by_contra hjn
        exact hn ⟨j, hj, hjn⟩
      obtain ⟨j, hj, hjn⟩ := hs
      rw [indicator_of_notMem h]
      exact Finset.prod_eq_zero hj (ite_eq_right hjn)
  simpa only [he, boxTest] using hh

private theorem measurableSet_coordinateBox {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val) (s : Finset (ℕ × ℚ)) :
    MeasurableSet (coordinateBox g s) := by
  have he : coordinateBox g s = ⋂ j ∈ s, {θ | (g j.1).val θ ≤ (j.2 : ℝ)} := by
    ext θ
    simp [coordinateBox]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (hg j.1).measurable measurable_const

private theorem coordinateBoxes_isPiSystem {μ : Law} (g : ℕ → Core μ) :
    IsPiSystem (range (coordinateBox g)) := by
  rintro A ⟨s, rfl⟩ B ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext θ
  simp [coordinateBox, Finset.mem_union, or_imp, forall_and]

private theorem measurableSpace_eq_generate_coordinateBoxes {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val)
    (hsep : ∀ θ η : Configuration, θ ≠ η → ∃ n, (g n).val θ ≠ (g n).val η) :
    (inferInstance : MeasurableSpace Configuration) =
      MeasurableSpace.generateFrom (range (coordinateBox g)) := by
  have hle : MeasurableSpace.generateFrom (range (coordinateBox g)) ≤
      (inferInstance : MeasurableSpace Configuration) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact measurableSet_coordinateBox g hg s
  have hcoord (n : ℕ) : @Measurable Configuration ℝ
      (MeasurableSpace.generateFrom (range (coordinateBox g))) inferInstance (g n).val := by
    apply measurable_of_Iic
    intro a
    have he : (g n).val ⁻¹' Iic a = ⋂ q : ℚ, ⋂ (_ : a < (q : ℝ)), coordinateBox g {(n, q)} := by
      ext θ
      simp only [mem_preimage, mem_Iic, mem_iInter]
      constructor
      · intro h q hq
        simpa only [coordinateBox, mem_ofPred_eq, Finset.mem_singleton, forall_eq] using h.trans hq.le
      · intro h
        by_contra hn
        obtain ⟨q, hqa, haq⟩ := exists_rat_btwn (lt_of_not_ge hn)
        have hh := h q hqa
        have hleq : (g n).val θ ≤ (q : ℝ) := by simpa [coordinateBox] using hh
        exact (not_lt_of_ge hleq) haq
    rw [he]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      MeasurableSpace.measurableSet_generateFrom (mem_range_self {(n, q)})
  have hge : MeasurableSpace.comap (fun θ n => (g n).val θ) inferInstance ≤
      MeasurableSpace.generateFrom (range (coordinateBox g)) := by
    let : MeasurableSpace Configuration := MeasurableSpace.generateFrom (range (coordinateBox g))
    have hm : Measurable (fun θ n => (g n).val θ) := measurable_pi_iff.mpr hcoord
    exact hm.comap_le
  rw [core_coordinates_comap_eq g hg hsep] at hge
  exact le_antisymm hge hle

private theorem integral_boxTest_tendsto {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val) (s : Finset (ℕ × ℚ))
    (ν : Measure Configuration) [IsFiniteMeasure ν] :
    Tendsto (fun k => ∫ θ, boxTest g s k θ ∂ν) atTop (𝓝 (ν.real (coordinateBox g s))) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := ν)
    (bound := fun _ => (1 : ℝ))
    (fun k => (continuous_boxTest g hg s k).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun k => Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (boxTest_mem_Icc g s k θ).1]
      exact (boxTest_mem_Icc g s k θ).2)
    (Eventually.of_forall (boxTest_tendsto_indicator g s))
  simpa only [integral_indicator (measurableSet_coordinateBox g hg s), setIntegral_const,
    smul_eq_mul, mul_one] using hh

private theorem measure_eq_of_boxTests {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val)
    (hsep : ∀ θ η : Configuration, θ ≠ η → ∃ n, (g n).val θ ≠ (g n).val η)
    (ν ρ : Measure Configuration) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ∀ s k, (∫ θ, boxTest g s k θ ∂ν) = ∫ θ, boxTest g s k θ ∂ρ) : ν = ρ := by
  have hbox (s : Finset (ℕ × ℚ)) : ν (coordinateBox g s) = ρ (coordinateBox g s) := by
    have hν := integral_boxTest_tendsto g hg s ν
    have hρ := integral_boxTest_tendsto g hg s ρ
    have he : ν.real (coordinateBox g s) = ρ.real (coordinateBox g s) :=
      tendsto_nhds_unique (hν.congr' (Eventually.of_forall fun k => h s k)) hρ
    calc
      ν (coordinateBox g s) = ENNReal.ofReal (ν.real (coordinateBox g s)) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (ρ.real (coordinateBox g s)) := congrArg ENNReal.ofReal he
      _ = ρ (coordinateBox g s) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  apply ext_of_generate_finite (range (coordinateBox g))
    (measurableSpace_eq_generate_coordinateBoxes g hg hsep) (coordinateBoxes_isPiSystem g)
  · rintro _ ⟨s, rfl⟩
    exact hbox s
  · simpa [coordinateBox] using hbox ∅

/-- One countable family of continuous tests taking values in `[0,1]`
determines every finite measure on configuration space. Matching the empty
product test also supplies equality of total masses. -/
theorem exists_countable_continuous_measureDetermining :
    ∃ F : ℕ → Configuration → ℝ,
      (∀ n, Continuous (F n)) ∧ (∀ n θ, F n θ ∈ Icc (0 : ℝ) 1) ∧
      ∀ (ν ρ : Measure Configuration) [IsFiniteMeasure ν] [IsFiniteMeasure ρ],
        (∀ n, (∫ θ, F n θ ∂ν) = ∫ θ, F n θ ∂ρ) → ν = ρ := by
  let μ : Law := ⟨Measure.dirac (SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0), inferInstance⟩
  obtain ⟨g, hg, hsep⟩ := exists_countable_continuous_core_separating μ
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp (Set.countable_univ : (univ : Set TestIndex).Countable)
  refine ⟨fun n => boxTest g (e n).1 (e n).2, fun n => continuous_boxTest g hg _ _,
    fun n θ => boxTest_mem_Icc g _ _ θ, ?_⟩
  intro ν ρ _ _ h
  apply measure_eq_of_boxTests g hg hsep ν ρ
  intro s k
  obtain ⟨n, hn⟩ := he (mem_univ (s, k))
  simpa only [hn] using h n

end
end CollisionNoncollision

end
