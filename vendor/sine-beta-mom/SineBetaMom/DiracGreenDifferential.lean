module

public import SineBetaMom.DiracGreenIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Topology

namespace SineBetaMom

private theorem diracTime_restrict_left {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    diracTimeVolume.restrict (Iic s) = volume.restrict (Ioc 0 s) := by
  rw [diracTimeVolume, Measure.restrict_restrict measurableSet_Iic]
  by_cases he : s = 1
  · subst s
    have h : Iic (1:ℝ) ∩ Ico 0 1 = Ico 0 1 := inter_eq_right.mpr fun _ hx => hx.2.le
    rw [h, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  · have h : Iic s ∩ Ico (0:ℝ) 1 = Icc 0 s := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      have hlt : s < 1 := lt_of_le_of_ne hs.2 he
      exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx => ⟨hx.2,hx.1,hx.2.trans_lt hlt⟩⟩
    rw [h, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

private theorem diracTime_restrict_right {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    diracTimeVolume.restrict (Ioi s) = volume.restrict (Ioc s 1) := by
  rw [diracTimeVolume, Measure.restrict_restrict measurableSet_Ioi]
  have h : Ioi s ∩ Ico (0:ℝ) 1 = Ioo s 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ico, mem_Ioo]
    exact ⟨fun hx => ⟨hx.1,hx.2.2⟩, fun hx => ⟨hx.1,hs.1.trans hx.1.le,hx.2⟩⟩
  rw [h, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem integral_diracTime_left (g : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in Iic s, g t ∂diracTimeVolume) = ∫ t in 0..s, g t := by
  rw [diracTime_restrict_left hs, intervalIntegral.integral_of_le hs.1]

theorem integral_diracTime_right (g : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioi s, g t ∂diracTimeVolume) = ∫ t in s..1, g t := by
  rw [diracTime_restrict_right hs, intervalIntegral.integral_of_le hs.2]

theorem intervalIntegrable_diracTime_left {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hi : IntegrableOn g (Iic s) diracTimeVolume) : IntervalIntegrable g volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
  simpa only [IntegrableOn, ← diracTime_restrict_left hs] using hi

theorem intervalIntegrable_diracTime {g : ℝ → ℝ} (hi : Integrable g diracTimeVolume) :
    IntervalIntegrable g volume 0 1 := by
  apply intervalIntegrable_diracTime_left (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  exact hi.integrableOn

private theorem diracGreenPrimitive_eq_integrals (P : DiracPath) (f : DiracHilbertSpace)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    diracGreenPrimitive P f t =
      (∫ s in t..1, diracGreenPairing P true f s) • diracLeftBoundary +
      (∫ s in 0..t, diracGreenPairing P false f s) • diracRightBoundary P.endpoint := by
  rw [diracGreenPrimitive, integral_diracTime_left _ ht, integral_diracTime_right _ ht]

theorem diracGreenPrimitive_zero (P : DiracPath) (f : DiracHilbertSpace) :
    diracGreenPrimitive P f 0 =
      (∫ s in 0..1, diracGreenPairing P true f s) • diracLeftBoundary := by
  rw [diracGreenPrimitive_eq_integrals P f (by norm_num : (0:ℝ) ∈ Icc 0 1)]
  simp

theorem diracGreenPrimitive_rightPairing (P : DiracPath) (f : DiracHilbertSpace) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    diracGreenPrimitive P f t ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) =
      ∫ s in t..1, diracGreenPairing P true f s := by
  rw [diracGreenPrimitive_eq_integrals P f ht]
  simp [diracJ, diracLeftBoundary, diracRightBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem intervalIntegrable_diracTime_right {g : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn g (Ioi s) diracTimeVolume) : IntervalIntegrable g volume s 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
  simpa only [IntegrableOn, ← diracTime_restrict_right hs] using hi

theorem diracGreenPrimitive_second (P : DiracPath) (f : DiracHilbertSpace) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    diracGreenPrimitive P f t 1 = -(∫ s in 0..t, diracGreenPairing P false f s) := by
  rw [diracGreenPrimitive_eq_integrals P f ht]
  simp [diracLeftBoundary, diracRightBoundary]

/-- The Green primitive is absolutely continuous on a compact interval where
both truncated integrals are defined, including at one regular endpoint. -/
theorem absolutelyContinuousOnInterval_diracGreenPrimitive_on (P : DiracPath) (f : DiracHilbertSpace)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hR : IntervalIntegrable (diracGreenPairing P true f) volume a 1)
    (hL : IntervalIntegrable (diracGreenPairing P false f) volume 0 b) :
    AbsolutelyContinuousOnInterval (diracGreenPrimitive P f) a b := by
  have hA : uIcc a b ⊆ uIcc a (1:ℝ) := by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hb)]
    exact Icc_subset_Icc_right hb
  have hB : uIcc a b ⊆ uIcc (0:ℝ) b := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  have hAR := (hR.absolutelyContinuousOnInterval_intervalIntegral
    (c := 1) (right_mem_uIcc : (1:ℝ) ∈ uIcc a 1)).neg.mono hA
  have hAL := (hL.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 b)).mono hB
  have hConst (v : Fin 2 → ℝ) : AbsolutelyContinuousOnInterval (fun _ => v) a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    intro x _ y _
    simp
  have h := (hAR.smul (hConst diracLeftBoundary)).add (hAL.smul (hConst (diracRightBoundary P.endpoint)))
  apply h.congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hab] at ht
    exact ⟨ha.trans ht.1,ht.2.trans hb⟩
  change (-(∫ v in 1..t, diracGreenPairing P true f v)) • diracLeftBoundary +
      (∫ v in 0..t, diracGreenPairing P false f v) • diracRightBoundary P.endpoint = _
  rw [diracGreenPrimitive_eq_integrals P f ht', intervalIntegral.integral_symm (a := t) (b := 1)]
  simp only [neg_neg]

theorem absolutelyContinuousOnInterval_diracGreenPrimitive (P : DiracPath) (f : DiracHilbertSpace)
    {T : ℝ} (hT : T ∈ Icc (0:ℝ) 1)
    (hR : IntervalIntegrable (diracGreenPairing P true f) volume 0 1)
    (hL : IntervalIntegrable (diracGreenPairing P false f) volume 0 T) :
    AbsolutelyContinuousOnInterval (diracGreenPrimitive P f) 0 T :=
  absolutelyContinuousOnInterval_diracGreenPrimitive_on P f le_rfl hT.1 hT.2 hR hL

/-- The local inverse derivative holds throughout any compact interior
interval where both Green pairings are integrable on the needed tails. -/
theorem ae_hasDerivAt_diracGreenPrimitive_on (P : DiracPath) (f : DiracHilbertSpace)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hR : IntervalIntegrable (diracGreenPairing P true f) volume a 1)
    (hL : IntervalIntegrable (diracGreenPairing P false f) volume 0 b) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b →
      HasDerivAt (diracGreenPrimitive P f)
        (-(diracJ *ᵥ ((diracFrame P t)ᵀ *ᵥ (fun i => f (t,i))))) t := by
  filter_upwards [hR.ae_hasDerivAt_integral, hL.ae_hasDerivAt_integral] with t htR htL ht
  have htr : t ∈ uIcc a (1:ℝ) := by
    rw [uIcc_of_le (hab.trans hb)]
    exact ⟨ht.1.le, ht.2.le.trans hb⟩
  have htl : t ∈ uIcc (0:ℝ) b := by
    rw [uIcc_of_le (ha.trans hab)]
    exact ⟨ha.trans ht.1.le,ht.2.le⟩
  have h₀ := (htR htr 1 right_mem_uIcc).neg.smul_const diracLeftBoundary
  have h₁ := (htL htl 0 left_mem_uIcc).smul_const (diracRightBoundary P.endpoint)
  have h := h₀.add h₁
  have he (b : Bool) : diracGreenPairing P b f t = diracGreenVector P b t ⬝ᵥ (fun i => f (t,i)) := rfl
  rw [he true, he false] at h
  have hD : (- (diracGreenVector P true t ⬝ᵥ (fun i => f (t,i)))) • diracLeftBoundary +
      (diracGreenVector P false t ⬝ᵥ (fun i => f (t,i))) • diracRightBoundary P.endpoint =
      -(diracJ *ᵥ ((diracFrame P t)ᵀ *ᵥ (fun i => f (t,i)))) := by
    rw [neg_smul, add_comm, ← sub_eq_add_neg, diracGreenVector_boundary_jump]
  rw [hD] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩)] with s hs
  change _ = (-(∫ v in 1..s, diracGreenPairing P true f v)) • diracLeftBoundary +
    (∫ v in 0..s, diracGreenPairing P false f v) • diracRightBoundary P.endpoint
  rw [diracGreenPrimitive_eq_integrals P f (Ioo_subset_Icc_self hs),
    intervalIntegral.integral_symm (a := s) (b := 1), neg_neg]

theorem ae_hasDerivAt_diracGreenPrimitive (P : DiracPath) (f : DiracHilbertSpace) {T : ℝ}
    (hT : T ∈ Icc (0:ℝ) 1)
    (hR : IntervalIntegrable (diracGreenPairing P true f) volume 0 1)
    (hL : IntervalIntegrable (diracGreenPairing P false f) volume 0 T) :
    ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) T →
      HasDerivAt (diracGreenPrimitive P f)
        (-(diracJ *ᵥ ((diracFrame P t)ᵀ *ᵥ (fun i => f (t,i))))) t :=
  ae_hasDerivAt_diracGreenPrimitive_on P f le_rfl hT.1 hT.2 hR hL

end SineBetaMom

end
