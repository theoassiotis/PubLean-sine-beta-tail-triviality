module

public import SineBetaMom.DiracGreenAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace SineBetaMom

theorem measurable_diracGreenVector_flat (P : DiracPath) (hx : Measurable P.x)
    (hy : Measurable P.y) (right : Bool) :
    Measurable (fun p : ℝ × Fin 2 => diracGreenVector P right p.1 p.2) := by
  let f₀ (t : ℝ) := diracGreenVector P right t 0
  let f₁ (t : ℝ) := diracGreenVector P right t 1
  have hf₀ : Measurable f₀ := by
    cases right
    · simp only [f₀, diracGreenVector_left, Matrix.cons_val_zero]
      exact (Real.continuous_sqrt.measurable.comp (hy.const_mul _)).inv
    · simp only [f₀, diracGreenVector_right, Matrix.cons_val_zero]
      exact (hx.sub_const _).div (Real.continuous_sqrt.measurable.comp (hy.const_mul _))
  have hf₁ : Measurable f₁ := by
    cases right
    · simp [f₁, diracGreenVector_left]
    · simp only [f₁, diracGreenVector_right, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hy.neg.div (Real.continuous_sqrt.measurable.comp (hy.const_mul _))
  have he : (fun p : ℝ × Fin 2 => diracGreenVector P right p.1 p.2) =
      fun p => if p.2 = 0 then f₀ p.1 else f₁ p.1 := by
    funext p
    rcases p with ⟨t,i⟩
    fin_cases i <;> simp [f₀,f₁]
  rw [he]
  exact (hf₀.comp measurable_fst).ite (measurableSet_eq_fun measurable_snd measurable_const)
    (hf₁.comp measurable_fst)

private theorem ae_diracHilbert_mem_time : ∀ᵐ p ∂diracHilbertVolume, p.1 ∈ Ico (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae ae_diracTimeVolume_mem

private theorem inverse_two_height_le {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ t : ℝ}
    (hP : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (ht : t ∈ Ico (0 : ℝ) 1) :
    (2*P.y t)⁻¹ ≤ (κ/2)*diracStepRadius N t^(-c₂) := by
  have hr := (diracStepRadius_bounds N ht).1.trans_le (diracStepRadius_bounds N ht).2.1
  have hp : 0 < 2*(κ⁻¹*diracStepRadius N t^c₂) := by positivity
  have hi := inv_anti₀ hp (mul_le_mul_of_nonneg_left (hP.lower t ht) (by norm_num : (0:ℝ) ≤ 2))
  refine hi.trans_eq ?_
  rw [Real.rpow_neg hr.le, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  ring

private theorem square_right_boundary_le {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ t : ℝ}
    (hP : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (ht : t ∈ Ico (0 : ℝ) 1) (i : Fin 2) :
    (diracGreenVector P true t i)^2 ≤
      (κ^3/2)*(1-t)^(min 0 (2*c₃-c₂)) + (κ/2)*(1-t)^(min 0 c₁) := by
  let R := diracStepRadius N t
  have hy := hP.height_pos hκ ht
  have hr := diracStepRadius_bounds N ht
  have hR : 0 < R := hr.1.trans_le hr.2.1
  have hSqrt := Real.sq_sqrt (by positivity : 0 ≤ 2*P.y t)
  have hCmp (e : ℝ) : R^e ≤ (1-t)^(min 0 e) := by
    rcases le_total e 0 with he | he
    · rw [min_eq_right he]
      exact Real.rpow_le_rpow_of_nonpos hr.1 hr.2.1 he
    · rw [min_eq_left he, Real.rpow_zero]
      exact Real.rpow_le_one hR.le hr.2.2 he
  rw [diracGreenVector_right]
  fin_cases i
  · change ((P.x t-P.endpoint)/√(2*P.y t))^2 ≤ _
    rw [div_pow, hSqrt]
    rw [div_eq_mul_inv]
    have hAbs : |P.x t-P.endpoint| ≤ κ*R^c₃ := by
      rw [abs_sub_comm]
      exact hP.right t ht
    have hSq : (P.x t-P.endpoint)^2 ≤ (κ*R^c₃)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hAbs _
    calc
      _ ≤ (κ*R^c₃)^2*((κ/2)*R^(-c₂)) := mul_le_mul hSq (inverse_two_height_le hP hκ ht)
        (by positivity) (sq_nonneg _)
      _ = (κ^3/2)*R^(2*c₃-c₂) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hR.le]
        norm_num only [Nat.cast_ofNat]
        rw [mul_comm c₃ 2]
        rw [show 2*c₃-c₂ = 2*c₃+(-c₂) by ring, Real.rpow_add hR]
        ring
      _ ≤ (κ^3/2)*(1-t)^(min 0 (2*c₃-c₂)) :=
        mul_le_mul_of_nonneg_left (hCmp _) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _))
  · change (-P.y t/√(2*P.y t))^2 ≤ _
    rw [div_pow, neg_sq, hSqrt]
    rw [show (P.y t)^2/(2*P.y t) = P.y t/2 by field_simp [hy.ne']]
    have hU := mul_le_mul_of_nonneg_left (hCmp c₁) (by positivity : 0 ≤ κ/2)
    change (κ/2)*R^c₁ ≤ (κ/2)*(1-t)^(min 0 c₁) at hU
    have h1 : P.y t/2 ≤ (κ/2)*R^c₁ := by
      have h := hP.upper t ht
      change P.y t ≤ κ*R^c₁ at h
      linarith
    exact h1.trans (hU.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _))))

/-- The right vector is square integrable even when the left endpoint vector
has a singularity at time one. This is the integrability needed by the Green formula. -/
theorem memLp_diracGreenVector_right {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ : ℝ}
    (hP : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h23 : c₂-1 < c₃) (hx : Measurable P.x) (hy : Measurable P.y) :
    MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume := by
  have hM := measurable_diracGreenVector_flat P hx hy true
  have h1 := (integrableOn_one_sub_rpow (s := 0) (b := min 0 (2*c₃-c₂))
    (lt_min (by norm_num) (by linarith)) zero_le_one).const_mul (κ^3/2)
  have h2 := (integrableOn_one_sub_rpow (s := 0) (b := min 0 c₁)
    (lt_min (by norm_num) hc₁) zero_le_one).const_mul (κ/2)
  have hI := (h1.add h2).comp_fst (Measure.count : Measure (Fin 2))
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  refine hI.mono' (hM.pow_const (2:ℕ)).aestronglyMeasurable (ae_diracHilbert_mem_time.mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact square_right_boundary_le hP hκ hp p.2

theorem memLp_diracGreenVector_left_on {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ s : ℝ}
    (hP : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (hc₂ : 0 ≤ c₂)
    (hx : Measurable P.x) (hy : Measurable P.y) (hs : s ∈ Ico (0 : ℝ) 1) :
    MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2
      (diracHilbertVolume.restrict (Iic s ×ˢ univ)) := by
  have hM := measurable_diracGreenVector_flat P hx hy false
  let A : Set (ℝ × Fin 2) := Iic s ×ˢ univ
  let M := (κ/2)*(1-s)^(-c₂)
  have hMpos : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  refine (integrable_const M).mono' (hM.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards [ae_diracHilbert_mem_time.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ := diracHilbertVolume) hA] with p hp hpa
  obtain ⟨t,i⟩ := p
  rw [Real.norm_of_nonneg (sq_nonneg _), diracGreenVector_left]
  have hT := diracStepRadius_bounds N hp
  have hR : 1-s ≤ diracStepRadius N t :=
    (sub_le_sub_left hpa.1 1).trans hT.2.1
  have hStep := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) hR (neg_nonpos.mpr hc₂)
  fin_cases i
  · change (√(2*P.y t))⁻¹ ^ 2 ≤ _
    rw [inv_pow, Real.sq_sqrt (by positivity [hP.height_pos hκ hp] : 0 ≤ 2*P.y t)]
    exact (inverse_two_height_le hP hκ hp).trans (mul_le_mul_of_nonneg_left hStep (by positivity))
  · simpa using hMpos

/-- On every bounded path, the compact resolvent has the original Green
variation-of-constants form, with all pairing integrals justified. -/
theorem diracResolventOperator_ae_greenPrimitive_of_bounds {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ : ℝ}
    (hP : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (hc₁ : -1 < c₁)
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (h13 : c₂-2 < c₁) (h23 : c₂-1 < c₃)
    (hx : Measurable P.x) (hy : Measurable P.y) (f : DiracHilbertSpace) :
    ∀ᵐ p ∂diracHilbertVolume,
      diracResolventOperator P hx hy (integrable_diracResolventKernel_sq hκ hc₁ hc₃ h13 h23 hP hx hy) f p =
        (diracFrame P p.1 *ᵥ diracGreenPrimitive P f p.1) p.2 := by
  apply diracResolventOperator_ae_greenPrimitive P hx hy _ (fun _ ht => hP.height_pos hκ ht) f
  · exact integrable_realL2_product (memLp_diracGreenVector_right hP hκ hc₁ hc₃ h23 hx hy) (Lp.memLp f)
  · intro s hs
    exact integrable_realL2_product (memLp_diracGreenVector_left_on hP hκ hc₂ hx hy hs)
      ((Lp.memLp f).mono_measure Measure.restrict_le_self)

end SineBetaMom

end
