module

public import CollisionNoncollision.OpenOccupation
public import CollisionNoncollision.PathShift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Scalar absolutely-continuous exponential occupation calculus. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section


/-- The real indicator rate along the actual living path. -/
def openOccupationRate (O : Set Configuration) (ω : Path) (s : ℝ) : ℝ :=
  onState (O.indicator (1 : Configuration → ℝ)) (ω.val s.toNNReal)

theorem openOccupationRate_mem_Icc (O : Set Configuration) (ω : Path) (s : ℝ) :
    openOccupationRate O ω s ∈ Icc (0 : ℝ) 1 := by
  cases he : ω.val s.toNNReal with
  | inl θ =>
    by_cases hθ : θ ∈ O <;> simp [openOccupationRate, he, onState, hθ]
  | inr u => simp [openOccupationRate, he, onState]

theorem measurable_openOccupationRate_joint {O : Set Configuration} (hO : MeasurableSet O) :
    Measurable (fun p : ℝ × Path => openOccupationRate O p.2 p.1) :=
  ((measurable_const.indicator hO).sumElim measurable_const).comp measurable_pathEval_realTime_joint

theorem intervalIntegrable_openOccupationRate {O : Set Configuration} (hO : MeasurableSet O)
    (ω : Path) (a b : ℝ) : IntervalIntegrable (openOccupationRate O ω) volume a b := by
  apply intervalIntegrable_iff.mpr
  let : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_uIoc])
  apply Integrable.of_bound
    (((measurable_openOccupationRate_joint hO).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
  exact Eventually.of_forall fun s => by
    change ‖openOccupationRate O ω s‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (openOccupationRate_mem_Icc O ω s).1]
    exact (openOccupationRate_mem_Icc O ω s).2

theorem ofReal_openOccupationRate (O : Set Configuration) (ω : Path) (s : ℝ) :
    ENNReal.ofReal (openOccupationRate O ω s) =
      (Sum.inl '' O).indicator (1 : State → ℝ≥0∞) (ω.val s.toNNReal) := by
  rw [openOccupationRate, onState_indicator]
  by_cases hs : ω.val s.toNNReal ∈ Sum.inl '' O <;> simp [hs]

theorem openOccupation_eq_intervalIntegral {O : Set Configuration} (hO : MeasurableSet O)
    {t : ℝ} (ht : 0 ≤ t) (ω : Path) :
    openOccupation O t ω = ∫ s in (0 : ℝ)..t, openOccupationRate O ω s := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun s => (openOccupationRate_mem_Icc O ω s).1)
    (((measurable_openOccupationRate_joint hO).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)]
  simp only [ofReal_openOccupationRate, openOccupation, openOccupationVolume]

theorem openOccupationRate_add_compl (O : Set Configuration) (ω : Path) (s : ℝ)
    (hs : ω.val s.toNNReal ≠ cemetery) :
    openOccupationRate O ω s + openOccupationRate Oᶜ ω s = 1 := by
  cases he : ω.val s.toNNReal with
  | inl θ =>
    by_cases hθ : θ ∈ O <;> simp [openOccupationRate, he, onState, hθ]
  | inr u => cases u; exact (hs he).elim

theorem openOccupation_add_compl {O : Set Configuration} (hO : MeasurableSet O)
    {t : ℝ} (ht : 0 ≤ t) (ω : Path)
    (halive : ∀ s ∈ Icc (0 : ℝ) t, ω.val s.toNNReal ≠ cemetery) :
    openOccupation O t ω + openOccupation Oᶜ t ω = t := by
  rw [openOccupation_eq_intervalIntegral hO ht, openOccupation_eq_intervalIntegral hO.compl ht,
    ← intervalIntegral.integral_add (intervalIntegrable_openOccupationRate hO ω 0 t)
      (intervalIntegrable_openOccupationRate hO.compl ω 0 t)]
  calc
    _ = ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact openOccupationRate_add_compl O ω s (halive s hs)
    _ = t := by simp


                                                                             
theorem openOccupation_add_shift {O : Set Configuration} (hO : MeasurableSet O)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ω : Path) :
    openOccupation O (s + t) ω = openOccupation O s ω +
      openOccupation O t (pathShift s.toNNReal ω) := by
  rw [openOccupation_eq_intervalIntegral hO (add_nonneg hs ht),
    openOccupation_eq_intervalIntegral hO hs, openOccupation_eq_intervalIntegral hO ht]
  have hshift : (∫ x in (0 : ℝ)..t, openOccupationRate O (pathShift s.toNNReal ω) x) =
      ∫ x in s..(s + t), openOccupationRate O ω x := by
    calc
      _ = ∫ x in (0 : ℝ)..t, openOccupationRate O ω (x + s) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ht] at hx
        have htime : s.toNNReal + x.toNNReal = (x + s).toNNReal := by
          apply NNReal.coe_injective
          simp only [NNReal.coe_add, Real.coe_toNNReal s hs, Real.coe_toNNReal x hx.1,
            Real.coe_toNNReal (x + s) (add_nonneg hx.1 hs)]
          ring
        simp only [openOccupationRate, pathShift_apply, htime]
      _ = _ := by
        simpa only [zero_add, add_comm t s] using
          (intervalIntegral.integral_comp_add_right (openOccupationRate O ω) s (a := 0) (b := t))
  rw [hshift]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_openOccupationRate hO ω 0 s)
    (intervalIntegrable_openOccupationRate hO ω s (s + t))).symm

/-- The exponential of minus an integrated nonnegative rate has the expected
integrated hazard, without any continuity assumption on the rate. -/
theorem integral_hazard_exp_neg_integral {f : ℝ → ℝ} {t n : ℝ}
    (ht : 0 ≤ t) (hn : 0 ≤ n) (hf : IntervalIntegrable f volume 0 t)
    (hf0 : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ f x) :
    (∫ x in (0 : ℝ)..t, n * f x * Real.exp (-n * ∫ y in (0 : ℝ)..x, f y)) =
      1 - Real.exp (-n * ∫ y in (0 : ℝ)..t, f y) := by
  let F (x : ℝ) := -n * ∫ y in (0 : ℝ)..x, f y
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)).const_mul (-n)
  have hLip : LipschitzOnWith 1 Real.exp (Iic (0 : ℝ)) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => Real.differentiable_exp x) _ (convex_Iic _)
    intro x hx
    rw [Real.deriv_exp]
    change |Real.exp x| ≤ 1
    rw [abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_one_iff.mpr hx
  have hmap : MapsTo F (uIcc (0 : ℝ) t) (Iic 0) := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    change -n * (∫ y in (0 : ℝ)..x, f y) ≤ 0
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    exact intervalIntegral.integral_nonneg hx.1 (fun y hy => hf0 y ⟨hy.1, hy.2.trans hx.2⟩)
  have hExp := hLip.comp_absolutelyContinuousOnInterval hmap hF
  have hDeriv : ∀ᵐ x, x ∈ uIcc (0 : ℝ) t →
      deriv (Real.exp ∘ F) x = -(n * f x * Real.exp (F x)) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxmem
    have hd := ((hx hxmem 0 (by simp)).const_mul (-n)).exp
    change HasDerivAt (Real.exp ∘ F) _ x at hd
    rw [hd.deriv]
    ring
  have hInt : (∫ x in (0 : ℝ)..t, deriv (Real.exp ∘ F) x) =
      -(∫ x in (0 : ℝ)..t, n * f x * Real.exp (F x)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hDeriv] with x hx hxmem
    exact hx (uIoc_subset_uIcc hxmem)
  have hEq := hExp.integral_deriv_eq_sub
  rw [hInt] at hEq
  simp only [Function.comp_apply, F, intervalIntegral.integral_same, mul_zero, Real.exp_zero] at hEq
  change _ = _
  linarith

                                                                            
                                                                   
theorem openOccupation_survival_renewal {O : Set Configuration} (hO : MeasurableSet O)
    {t n : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n) (ω : Path)
    (halive : ∀ s ∈ Icc (0 : ℝ) t, ω.val s.toNNReal ≠ cemetery) :
    Real.exp (-n * openOccupation O t ω) = Real.exp (-n * t) +
      ∫ s in (0 : ℝ)..t, n * openOccupationRate Oᶜ ω s * Real.exp (-n * s) *
        Real.exp (-n * (openOccupation O t ω - openOccupation O s ω)) := by
  have hHaz := integral_hazard_exp_neg_integral ht hn
    (intervalIntegrable_openOccupationRate hO.compl ω 0 t)
    (fun s _ => (openOccupationRate_mem_Icc Oᶜ ω s).1)
  have hHaz' : (∫ s in (0 : ℝ)..t,
      n * openOccupationRate Oᶜ ω s * Real.exp (-n * openOccupation Oᶜ s ω)) =
      1 - Real.exp (-n * openOccupation Oᶜ t ω) := by
    rw [openOccupation_eq_intervalIntegral hO.compl ht]
    convert hHaz using 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [openOccupation_eq_intervalIntegral hO.compl hs.1]
  have hcomp := openOccupation_add_compl hO ht ω halive
  have hExp : Real.exp (-n * openOccupation O t ω) * Real.exp (-n * openOccupation Oᶜ t ω) =
      Real.exp (-n * t) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -n * hcomp
  have hInt : Real.exp (-n * openOccupation O t ω) *
      (∫ s in (0 : ℝ)..t, n * openOccupationRate Oᶜ ω s *
        Real.exp (-n * openOccupation Oᶜ s ω)) =
      ∫ s in (0 : ℝ)..t, n * openOccupationRate Oᶜ ω s * Real.exp (-n * s) *
        Real.exp (-n * (openOccupation O t ω - openOccupation O s ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hcomps := openOccupation_add_compl hO hs.1 ω
      (fun u hu => halive u ⟨hu.1, hu.2.trans hs.2⟩)
    have he : Real.exp (-n * openOccupation O t ω) * Real.exp (-n * openOccupation Oᶜ s ω) =
        Real.exp (-n * s) * Real.exp (-n * (openOccupation O t ω - openOccupation O s ω)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination -n * hcomps
    linear_combination (n * openOccupationRate Oᶜ ω s) * he
  rw [hHaz'] at hInt
  nlinarith only [hExp, hInt]

end
end CollisionNoncollision
