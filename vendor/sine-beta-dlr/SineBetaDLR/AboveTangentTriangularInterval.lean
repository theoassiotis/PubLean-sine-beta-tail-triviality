module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

def intervalClip (a b x : ℝ) : ℝ :=
  max a (min b x)

private theorem intervalClip_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalClip a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem intervalClip_eq {a b x : ℝ} (hx : x ∈ Icc a b) :
    intervalClip a b x = x := by
  rw [intervalClip, min_eq_right hx.2, max_eq_right hx.1]

/-- Extend a positive interval density by its endpoint values. -/
def intervalDensityExtension (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (intervalClip a b x)

theorem intervalDensityExtension_eq {a b : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc a b) :
    intervalDensityExtension a b f x = f x := by
  rw [intervalDensityExtension, intervalClip_eq hx]

theorem continuous_intervalDensityExtension {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Continuous (intervalDensityExtension a b f) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (intervalClip_mem hab)

theorem intervalDensityExtension_pos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, 0 < f x) (x : ℝ) :
    0 < intervalDensityExtension a b f x :=
  hf _ (intervalClip_mem hab x)

private theorem intervalDensityExtension_boundedBelow {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ intervalDensityExtension a b f x := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  exact ⟨f x, hpos x hx, fun y => hmin (intervalClip_mem hab y)⟩

/-- The interval primitive with positive constant-density continuations at both ends. -/
def intervalDensityPrimitive (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in a..x, intervalDensityExtension a b f y

theorem intervalDensityPrimitive_left (a b : ℝ) (f : ℝ → ℝ) :
    intervalDensityPrimitive a b f a = 0 := by
  simp [intervalDensityPrimitive]

theorem intervalDensityPrimitive_right {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) :
    intervalDensityPrimitive a b f b = ∫ x in a..b, f x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun x hx => intervalDensityExtension_eq hx

theorem hasDerivAt_intervalDensityPrimitive {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (x : ℝ) :
    HasDerivAt (intervalDensityPrimitive a b f) (intervalDensityExtension a b f x) x := by
  have h := continuous_intervalDensityExtension hab hf
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem intervalDensityPrimitive_sub {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (x y : ℝ) :
    intervalDensityPrimitive a b f y - intervalDensityPrimitive a b f x =
      ∫ z in x..y, intervalDensityExtension a b f z := by
  have h := continuous_intervalDensityExtension hab hf
  exact (intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable a y) (h.intervalIntegrable a x))

theorem strictMono_intervalDensityPrimitive {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < f x) :
    StrictMono (intervalDensityPrimitive a b f) := by
  intro x y hxy
  apply sub_pos.mp
  rw [intervalDensityPrimitive_sub hab hf x y]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_intervalDensityExtension hab hf).intervalIntegrable _ _)
    (intervalDensityExtension_pos hab hpos) hxy

theorem continuous_intervalDensityPrimitive {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Continuous (intervalDensityPrimitive a b f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_intervalDensityPrimitive hab hf x).continuousAt

theorem surjective_intervalDensityPrimitive {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < f x) :
    Function.Surjective (intervalDensityPrimitive a b f) := by
  intro y
  obtain ⟨c, hc, hmin⟩ := intervalDensityExtension_boundedBelow hab hf hpos
  let u := a - |y| / c
  let v := a + |y| / c
  have hua : u ≤ a := sub_le_self _ (by positivity)
  have hav : a ≤ v := le_add_of_nonneg_right (by positivity)
  have hI := continuous_intervalDensityExtension hab hf
  have hLower {l r : ℝ} (hlr : l ≤ r) :
      (r - l) * c ≤ ∫ z in l..r, intervalDensityExtension a b f z := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hlr (intervalIntegrable_const (c := c))
      (hI.intervalIntegrable l r) (fun x _ => hmin x)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hU : intervalDensityPrimitive a b f u ≤ y := by
    have h := hLower hua
    rw [← intervalDensityPrimitive_sub hab hf u a, intervalDensityPrimitive_left] at h
    have hu : (a - u) * c = |y| := by
      dsimp [u]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hc.ne']
    linarith [neg_abs_le y]
  have hV : y ≤ intervalDensityPrimitive a b f v := by
    have h := hLower hav
    rw [← intervalDensityPrimitive_sub hab hf a v, intervalDensityPrimitive_left, sub_zero] at h
    have hv : (v - a) * c = |y| := by
      dsimp [v]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hc.ne']
    linarith [le_abs_self y]
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (hua.trans hav)
    (continuous_intervalDensityPrimitive hab hf).continuousOn ⟨hU, hV⟩
  exact ⟨x, hxy⟩

/-- The increasing primitive of the extended positive density as an order isomorphism. -/
def intervalDensityPrimitiveIso {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < f x) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (intervalDensityPrimitive a b f)
    (strictMono_intervalDensityPrimitive hab hf hpos)
    (surjective_intervalDensityPrimitive hab hf hpos)

/-- The scalar increasing rearrangement, using the same compact interval at both ends. -/
def intervalDensityTransport {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfp : ∀ x ∈ Icc a b, 0 < f x) (hgp : ∀ x ∈ Icc a b, 0 < g x) : ℝ ≃o ℝ :=
  (intervalDensityPrimitiveIso hab hf hfp).trans (intervalDensityPrimitiveIso hab hg hgp).symm

theorem intervalDensityTransport_equation {a b : ℝ} {f g : ℝ → ℝ} {hab : a ≤ b}
    {hf : ContinuousOn f (Icc a b)} {hg : ContinuousOn g (Icc a b)}
    {hfp : ∀ x ∈ Icc a b, 0 < f x} {hgp : ∀ x ∈ Icc a b, 0 < g x} (x : ℝ) :
    intervalDensityPrimitive a b g (intervalDensityTransport hab hf hg hfp hgp x) =
      intervalDensityPrimitive a b f x :=
  (intervalDensityPrimitiveIso hab hg hgp).apply_symm_apply _

theorem intervalDensityTransport_left {a b : ℝ} {f g : ℝ → ℝ} {hab : a ≤ b}
    {hf : ContinuousOn f (Icc a b)} {hg : ContinuousOn g (Icc a b)}
    {hfp : ∀ x ∈ Icc a b, 0 < f x} {hgp : ∀ x ∈ Icc a b, 0 < g x} :
    intervalDensityTransport hab hf hg hfp hgp a = a := by
  apply (strictMono_intervalDensityPrimitive hab hg hgp).injective
  rw [intervalDensityTransport_equation, intervalDensityPrimitive_left,
    intervalDensityPrimitive_left]

theorem intervalDensityTransport_right {a b : ℝ} {f g : ℝ → ℝ} {hab : a ≤ b}
    {hf : ContinuousOn f (Icc a b)} {hg : ContinuousOn g (Icc a b)}
    {hfp : ∀ x ∈ Icc a b, 0 < f x} {hgp : ∀ x ∈ Icc a b, 0 < g x}
    (hMass : (∫ x in a..b, f x) = ∫ x in a..b, g x) :
    intervalDensityTransport hab hf hg hfp hgp b = b := by
  apply (strictMono_intervalDensityPrimitive hab hg hgp).injective
  rw [intervalDensityTransport_equation, intervalDensityPrimitive_right hab,
    intervalDensityPrimitive_right hab, hMass]

theorem hasDerivAt_intervalDensityTransport {a b : ℝ} {f g : ℝ → ℝ} {hab : a ≤ b}
    {hf : ContinuousOn f (Icc a b)} {hg : ContinuousOn g (Icc a b)}
    {hfp : ∀ x ∈ Icc a b, 0 < f x} {hgp : ∀ x ∈ Icc a b, 0 < g x} (x : ℝ) :
    HasDerivAt (intervalDensityTransport hab hf hg hfp hgp)
      (intervalDensityExtension a b f x /
        intervalDensityExtension a b g (intervalDensityTransport hab hf hg hfp hgp x)) x := by
  let p := intervalDensityPrimitiveIso hab hf hfp
  let q := intervalDensityPrimitiveIso hab hg hgp
  have hp : HasDerivAt p (intervalDensityExtension a b f x) x :=
    hasDerivAt_intervalDensityPrimitive hab hf x
  have hq : HasDerivAt q (intervalDensityExtension a b g (q.symm (p x))) (q.symm (p x)) :=
    hasDerivAt_intervalDensityPrimitive hab hg _
  have hi := hq.of_local_left_inverse (q.symm.continuous.continuousAt)
    (intervalDensityExtension_pos hab hgp _).ne' (Eventually.of_forall q.apply_symm_apply)
  change HasDerivAt (q.symm ∘ p)
    (intervalDensityExtension a b f x / intervalDensityExtension a b g (q.symm (p x))) x
  simpa only [div_eq_mul_inv, mul_comm] using hi.comp x hp


/-- Substitution by the increasing rearrangement on the common interval. -/
theorem intervalDensityTransport_integral {a b : ℝ} {f g : ℝ → ℝ} {hab : a ≤ b}
    {hf : ContinuousOn f (Icc a b)} {hg : ContinuousOn g (Icc a b)}
    {hfp : ∀ x ∈ Icc a b, 0 < f x} {hgp : ∀ x ∈ Icc a b, 0 < g x}
    (hMass : (∫ x in a..b, f x) = ∫ x in a..b, g x)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc a b)) :
    (∫ x in a..b, H (intervalDensityTransport hab hf hg hfp hgp x) * f x) =
      ∫ x in a..b, H x * g x := by
  let T := intervalDensityTransport hab hf hg hfp hgp
  let D := fun x => intervalDensityExtension a b f x / intervalDensityExtension a b g (T x)
  have ha : T a = a := intervalDensityTransport_left
  have hb : T b = b := intervalDensityTransport_right hMass
  have hImage : T '' Icc a b = Icc a b := by
    rw [OrderIso.image_Icc, ha, hb]
  have hD : Continuous D :=
    (continuous_intervalDensityExtension hab hf).div
      ((continuous_intervalDensityExtension hab hg).comp T.continuous)
      (fun x => (intervalDensityExtension_pos hab hgp _).ne')
  have hInt := intervalIntegral.integral_comp_mul_deriv'
    (a := a) (b := b) (f := T) (f' := D) (g := fun x => H x * g x)
    (fun x _ => hasDerivAt_intervalDensityTransport x) hD.continuousOn
    (by rw [uIcc_of_le hab, hImage]; exact hH.mul hg)
  rw [ha, hb] at hInt
  refine (?_ : (∫ x in a..b, H (T x) * f x) =
    ∫ x in a..b, ((fun x => H x * g x) ∘ T) x * D x).trans hInt
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  have hTx : T x ∈ Icc a b := hImage ▸ mem_image_of_mem T hx
  simp only [Function.comp_apply, D, intervalDensityExtension_eq hx, intervalDensityExtension_eq hTx]
  field_simp [(hgp _ hTx).ne']

/-- The derivative term in one triangular coordinate is integrated by parts.
The endpoint values of the displacement vanish. -/
theorem intervalTransport_displacement_integral {a b : ℝ} {T D f f' : ℝ → ℝ}
    (hab : a ≤ b) (hTa : T a = a) (hTb : T b = b)
    (hT : ContinuousOn T (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hTd : ∀ x ∈ Ioo a b, HasDerivAt T (D x) x)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    (∫ x in a..b, (T x - x) * f' x) = -(∫ x in a..b, (D x - 1) * f x) := by
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => T x - x) (u' := fun x => D x - 1) (v := f) (v' := f')
    (by rw [uIcc_of_le hab]; exact hT.sub continuousOn_id)
    (by simpa only [uIcc_of_le hab] using hf)
    (by
      intro x hx
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact (hTd x hx).sub (hasDerivAt_id x))
    (by simpa only [min_eq_left hab, max_eq_right hab] using hfd)
    ((hD.sub continuousOn_const).intervalIntegrable_of_Icc hab) (hf'.intervalIntegrable_of_Icc hab)
  simpa only [hTa, hTb, sub_self, zero_mul, zero_sub] using hIBP

/-- The contribution of one diagonal entry to cost minus entropy is nonpositive. -/
theorem intervalTransport_log_defect_nonpos {a b : ℝ} {T D f f' : ℝ → ℝ}
    (hab : a ≤ b) (hTa : T a = a) (hTb : T b = b)
    (hT : ContinuousOn T (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hTd : ∀ x ∈ Ioo a b, HasDerivAt T (D x) x)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hDpos : ∀ x ∈ Icc a b, 0 < D x) (hfpos : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (∫ x in a..b, Real.log (D x) * f x + (T x - x) * f' x) ≤ 0 := by
  have hLog : ContinuousOn (fun x => Real.log (D x)) (Icc a b) :=
    Real.continuousOn_log.comp hD (fun x hx => (hDpos x hx).ne')
  have hL : IntervalIntegrable (fun x => Real.log (D x) * f x) volume a b :=
    (hLog.mul hf).intervalIntegrable_of_Icc hab
  have hR : IntervalIntegrable (fun x => (T x - x) * f' x) volume a b :=
    ((hT.sub continuousOn_id).mul hf').intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add hL hR,
    intervalTransport_displacement_integral hab hTa hTb hT hD hf hf' hTd hfd,
    ← sub_eq_add_neg]
  refine sub_nonpos.mpr (intervalIntegral.integral_mono_on (μ := volume) hab
    ((hLog.mul hf).intervalIntegrable_of_Icc hab)
    (((hD.sub continuousOn_const).mul hf).intervalIntegrable_of_Icc hab) ?_)
  intro x hx
  exact mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (hDpos x hx)) (hfpos x hx)

end

end SineBetaDLR

end
