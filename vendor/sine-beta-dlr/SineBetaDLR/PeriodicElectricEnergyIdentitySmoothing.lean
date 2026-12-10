module

public import SineBetaDLR.PeriodicElectricCompatibilityBackground
public import SineBetaDLR.PeriodicElectricCompatibilityPole
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth approximations to the capped logarithmic pole and background cusp -/

@[expose] public section

open Filter InnerProductSpace
open scoped Topology

namespace SineBetaDLR
noncomputable section

def periodicElectricSmoothAbs (δ x : ℝ) : ℝ := Real.sqrt (x ^ 2 + δ ^ 2)

theorem periodicElectricSmoothAbs_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < periodicElectricSmoothAbs δ x :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ))

theorem abs_le_periodicElectricSmoothAbs (δ x : ℝ) : |x| ≤ periodicElectricSmoothAbs δ x := by
  unfold periodicElectricSmoothAbs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem periodicElectricSmoothAbs_le {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    periodicElectricSmoothAbs δ x ≤ |x| + δ := by
  apply (Real.sqrt_le_iff).2
  refine ⟨add_nonneg (abs_nonneg _) hδ, ?_⟩
  nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) hδ]

theorem contDiff_periodicElectricSmoothAbs {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricSmoothAbs δ) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun x =>
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hδ)).ne'

theorem hasDerivAt_periodicElectricSmoothAbs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (periodicElectricSmoothAbs δ) (x / periodicElectricSmoothAbs δ x) x := by
  have h := (Real.hasDerivAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hδ)).ne').comp x
    ((hasDerivAt_pow 2 x).add_const (δ ^ 2))
  convert h using 1
  · rfl
  · norm_num only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    change x / periodicElectricSmoothAbs δ x = 1 / (2 * periodicElectricSmoothAbs δ x) * (2*x)
    field_simp [(periodicElectricSmoothAbs_pos hδ x).ne']

theorem abs_div_periodicElectricSmoothAbs_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x / periodicElectricSmoothAbs δ x| ≤ 1 := by
  rw [abs_div, abs_of_pos (periodicElectricSmoothAbs_pos hδ x)]
  exact (div_le_one (periodicElectricSmoothAbs_pos hδ x)).mpr
    (abs_le_periodicElectricSmoothAbs δ x)

theorem tendsto_periodicElectricSmoothAbs {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => periodicElectricSmoothAbs (δ n) x) l (𝓝 |x|) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x^2)).add (hδ.pow 2))
  simpa [periodicElectricSmoothAbs, Real.sqrt_sq_eq_abs, Function.comp_def] using h

def periodicElectricSmoothMax (a δ x : ℝ) : ℝ :=
  (x + a + periodicElectricSmoothAbs δ (x - a)) / 2

def periodicElectricSmoothMaxSlope (a δ x : ℝ) : ℝ :=
  (1 + (x-a) / periodicElectricSmoothAbs δ (x-a)) / 2

theorem le_periodicElectricSmoothMax (a δ x : ℝ) : max x a ≤ periodicElectricSmoothMax a δ x := by
  unfold periodicElectricSmoothMax
  have h := abs_le.mp (abs_le_periodicElectricSmoothAbs δ (x-a))
  exact max_le (by linarith [h.2]) (by linarith [h.1])

theorem periodicElectricSmoothMax_le {δ : ℝ} (hδ : 0 ≤ δ) (a x : ℝ) :
    periodicElectricSmoothMax a δ x ≤ max x a + δ / 2 := by
  have h := periodicElectricSmoothAbs_le hδ (x-a)
  unfold periodicElectricSmoothMax
  rcases le_total a x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    rw [max_eq_left hle]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    rw [max_eq_right hle]
    linarith

theorem periodicElectricSmoothMaxSlope_mem {δ : ℝ} (hδ : 0 < δ) (a x : ℝ) :
    periodicElectricSmoothMaxSlope a δ x ∈ Set.Icc 0 1 := by
  have h := abs_le.mp (abs_div_periodicElectricSmoothAbs_le_one hδ (x-a))
  unfold periodicElectricSmoothMaxSlope
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem contDiff_periodicElectricSmoothMax (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricSmoothMax a δ) :=
  ((contDiff_id.add contDiff_const).add
    ((contDiff_periodicElectricSmoothAbs hδ).comp (contDiff_id.sub contDiff_const))).div_const _

theorem hasDerivAt_periodicElectricSmoothMax (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (periodicElectricSmoothMax a δ) (periodicElectricSmoothMaxSlope a δ x) x := by
  have h := (((hasDerivAt_id x).add_const a).add
    ((hasDerivAt_periodicElectricSmoothAbs hδ (x-a)).comp x ((hasDerivAt_id x).sub_const a))).div_const 2
  convert h using 1
  · rfl
  · simp only [periodicElectricSmoothMaxSlope, mul_one]

theorem tendsto_periodicElectricSmoothMax {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (a x : ℝ) :
    Tendsto (fun n => periodicElectricSmoothMax a (δ n) x) l (𝓝 (max x a)) := by
  have h := ((tendsto_const_nhds (x := x+a)).add (tendsto_periodicElectricSmoothAbs hδ (x-a))).div_const 2
  have hm : (x + a + |x-a|) / 2 = max x a := by
    rcases le_total a x with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
  rw [← hm]
  exact h

theorem tendsto_periodicElectricSmoothAbsSlope {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => x / periodicElectricSmoothAbs (δ n) x) l (𝓝 (if 0 < x then 1 else -1)) := by
  have h := (tendsto_const_nhds (x := x)).div (tendsto_periodicElectricSmoothAbs hδ x) (abs_ne_zero.mpr hx)
  have hval : x / |x| = if 0 < x then 1 else -1 := by
    split_ifs with hp
    · rw [abs_of_pos hp, div_self hx]
    · rw [abs_of_neg ((lt_or_gt_of_ne hx).resolve_right hp), div_neg, div_self hx]
  rw [← hval]
  exact h

theorem tendsto_periodicElectricSmoothMaxSlope {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {a x : ℝ} (hx : x ≠ a) :
    Tendsto (fun n => periodicElectricSmoothMaxSlope a (δ n) x) l (𝓝 (if a < x then 1 else 0)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_periodicElectricSmoothAbsSlope hδ (sub_ne_zero.mpr hx))).div_const 2
  simp only [sub_pos] at h
  by_cases hn : a < x
  · simpa [periodicElectricSmoothMaxSlope, hn] using h
  · simpa [periodicElectricSmoothMaxSlope, hn] using h

/-- A logarithmic pole smoothly capped near radius `ε`. -/
def periodicElectricSmoothPole (ε δ : ℝ) (A X : Plane) : ℝ :=
  -(1/2) * Real.log (periodicElectricSmoothMax (ε ^ 2) δ (‖X - A‖ ^ 2))

def periodicElectricClippedPole (ε : ℝ) (A X : Plane) : ℝ := -Real.log (max ‖X-A‖ ε)

theorem contDiff_periodicElectricSmoothPole {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Plane) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricSmoothPole ε δ A) := by
  have hn : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun X : Plane => ‖X-A‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub (contDiff_const (c := A)))
  have hm := (contDiff_periodicElectricSmoothMax (ε^2) hδ).comp hn
  exact contDiff_const.mul (hm.log fun X =>
    ((sq_pos_of_pos hε).trans_le ((le_max_right _ _).trans (le_periodicElectricSmoothMax _ _ _))).ne')

theorem continuous_periodicElectricClippedPole {ε : ℝ} (hε : 0 < ε) (A : Plane) :
    Continuous (periodicElectricClippedPole ε A) :=
  (((continuous_id.sub continuous_const).norm.max continuous_const).log fun X =>
    (hε.trans_le (le_max_right ‖X-A‖ ε)).ne').neg

theorem periodicElectricClippedPole_eq {ε : ℝ} (hε : 0 < ε) {A X : Plane} (hX : X ≠ A) :
    periodicElectricClippedPole ε A X = -Real.log ‖X - A‖ - truncationPotential ε (X-A) := by
  have hn : 0 < ‖X-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX)
  have hLog := Real.log_div hε.ne' hn.ne'
  unfold periodicElectricClippedPole truncationPotential
  rw [ite_eq_right (sub_ne_zero.mpr hX), hLog]
  rcases le_total ε ‖X-A‖ with h | h
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr (Real.log_le_log hε h)), sub_zero]
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr (Real.log_le_log hn h))]; ring

private theorem max_sq_periodicElectric {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (x^2) (y^2) = (max x y)^2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right (pow_le_pow_left₀ hx h 2), max_eq_right h]
  · rw [max_eq_left (pow_le_pow_left₀ hy h 2), max_eq_left h]

theorem tendsto_periodicElectricSmoothPole {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (A X : Plane) :
    Tendsto (fun n => periodicElectricSmoothPole ε (δ n) A X) l
      (𝓝 (periodicElectricClippedPole ε A X)) := by
  have hpos : 0 < max (‖X-A‖ ^ 2) (ε^2) := (sq_pos_of_pos hε).trans_le (le_max_right _ _)
  have h := ((tendsto_periodicElectricSmoothMax hδ (ε^2) (‖X-A‖^2)).log hpos.ne').const_mul (-(1/2))
  rw [max_sq_periodicElectric (norm_nonneg _) hε.le, Real.log_pow] at h
  convert h using 2 <;> simp [periodicElectricSmoothPole, periodicElectricClippedPole]

theorem fderiv_periodicElectricSmoothPole {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A X : Plane) :
    fderiv ℝ (periodicElectricSmoothPole ε δ A) X =
      (-(periodicElectricSmoothMaxSlope (ε^2) δ (‖X-A‖^2) /
        periodicElectricSmoothMax (ε^2) δ (‖X-A‖^2))) • innerSL ℝ (X-A) := by
  have hQ := (hasStrictFDerivAt_norm_sq (X-A)).hasFDerivAt.comp X ((hasFDerivAt_id X).sub_const A)
  have hM := (hasDerivAt_periodicElectricSmoothMax (ε^2) hδ (‖X-A‖^2)).comp_hasFDerivAt X hQ
  have hm : 0 < periodicElectricSmoothMax (ε^2) δ (‖X-A‖^2) :=
    (sq_pos_of_pos hε).trans_le ((le_max_right _ _).trans (le_periodicElectricSmoothMax _ _ _))
  have h := (hM.log hm.ne').const_mul (-(1/2))
  have he := h.fderiv
  change fderiv ℝ (periodicElectricSmoothPole ε δ A) X = _ at he
  rw [he]
  ext V
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, neg_mul, div_eq_mul_inv,
    Function.comp_apply, id_eq]
  ring

theorem norm_fderiv_periodicElectricSmoothPole_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A X : Plane) : ‖fderiv ℝ (periodicElectricSmoothPole ε δ A) X‖ ≤ (ε^2)⁻¹ * ‖X-A‖ := by
  have hm : ε^2 ≤ periodicElectricSmoothMax (ε^2) δ (‖X-A‖^2) :=
    (le_max_right _ _).trans (le_periodicElectricSmoothMax _ _ _)
  have hmp := (sq_pos_of_pos hε).trans_le hm
  have hs := periodicElectricSmoothMaxSlope_mem hδ (ε^2) (‖X-A‖^2)
  rw [fderiv_periodicElectricSmoothPole hε hδ, norm_smul, innerSL_apply_norm, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1 hmp.le)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((div_le_div_of_nonneg_right hs.2 hmp.le).trans_eq (one_div _)).trans
    (inv_anti₀ (sq_pos_of_pos hε) hm)

theorem tendsto_fderiv_periodicElectricSmoothPole {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hδPos : ∀ n, 0 < δ n) {ε : ℝ} (hε : 0 < ε)
    (A X : Plane) (hX : ‖X-A‖ ≠ ε) :
    Tendsto (fun n => fderiv ℝ (periodicElectricSmoothPole ε (δ n) A) X) l
      (𝓝 (innerSL ℝ (planarLogPoleField A X - truncationGradient ε (X-A)))) := by
  have hne : ‖X-A‖ ^ 2 ≠ ε^2 := by
    rcases lt_or_gt_of_ne hX with h | h
    · exact (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)).ne
    · exact (pow_lt_pow_left₀ h hε.le (by decide : 2 ≠ 0)).ne'
  have hpos : 0 < max (‖X-A‖ ^ 2) (ε^2) := (sq_pos_of_pos hε).trans_le (le_max_right _ _)
  have h := (((tendsto_periodicElectricSmoothMaxSlope hδ hne).div
    (tendsto_periodicElectricSmoothMax hδ _ _) hpos.ne').neg).smul
      (tendsto_const_nhds (x := innerSL ℝ (X-A)))
  simp_rw [fderiv_periodicElectricSmoothPole hε (hδPos _)]
  convert h using 2
  rcases lt_or_gt_of_ne hX with hSmall | hLarge
  · have hn : ¬ ε^2 < ‖X-A‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hSmall.le 2).not_gt
    simp [planarLogPoleField, truncationGradient, hSmall, hn]
  · have hn : ε^2 < ‖X-A‖^2 := pow_lt_pow_left₀ hLarge hε.le (by decide : 2 ≠ 0)
    simp [planarLogPoleField, truncationGradient, hLarge.not_gt, hn, max_eq_left hn.le]

def periodicElectricSmoothCusp (δ : ℝ) (X : Plane) : ℝ :=
  Real.pi * periodicElectricSmoothAbs δ (X 1)

theorem contDiff_periodicElectricSmoothCusp {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricSmoothCusp δ) :=
  contDiff_const.mul ((contDiff_periodicElectricSmoothAbs hδ).comp
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff)

theorem tendsto_periodicElectricSmoothCusp {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (X : Plane) :
    Tendsto (fun n => periodicElectricSmoothCusp (δ n) X) l (𝓝 (Real.pi * |X 1|)) :=
  (tendsto_periodicElectricSmoothAbs hδ (X 1)).const_mul Real.pi

theorem fderiv_periodicElectricSmoothCusp {δ : ℝ} (hδ : 0 < δ) (X : Plane) :
    fderiv ℝ (periodicElectricSmoothCusp δ) X =
      (Real.pi * (X 1 / periodicElectricSmoothAbs δ (X 1))) • EuclideanSpace.proj (1 : Fin 2) := by
  have h := ((hasDerivAt_periodicElectricSmoothAbs hδ (X 1)).comp_hasFDerivAt X
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt).const_mul Real.pi
  have he := h.fderiv
  change fderiv ℝ (periodicElectricSmoothCusp δ) X = _ at he
  simpa only [smul_smul] using he

theorem norm_fderiv_periodicElectricSmoothCusp_le {δ : ℝ} (hδ : 0 < δ) (X : Plane) :
    ‖fderiv ℝ (periodicElectricSmoothCusp δ) X‖ ≤ Real.pi * ‖(EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)‖ := by
  rw [fderiv_periodicElectricSmoothCusp hδ, norm_smul, norm_mul, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le).trans_eq (mul_one _)
  exact abs_div_periodicElectricSmoothAbs_le_one hδ (X 1)

private theorem smoothing_innerSL_vertical :
    innerSL ℝ planeVerticalVector = EuclideanSpace.proj (1 : Fin 2) := by
  ext X
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, planeVerticalVector]

theorem tendsto_fderiv_periodicElectricSmoothCusp {ι : Type*} {l : Filter ι} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hδPos : ∀ n, 0 < δ n) (X : Plane) (hx : X 1 ≠ 0) :
    Tendsto (fun n => fderiv ℝ (periodicElectricSmoothCusp (δ n)) X) l
      (𝓝 (innerSL ℝ (planarAxisBackgroundField X))) := by
  simp_rw [fderiv_periodicElectricSmoothCusp (hδPos _)]
  have h := ((tendsto_periodicElectricSmoothAbsSlope hδ hx).const_mul Real.pi).smul
    (tendsto_const_nhds (x := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)))
  rw [planarAxisBackgroundField, map_smul, smoothing_innerSL_vertical]
  split <;> simpa [*] using h

def periodicElectricSmoothingScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem periodicElectricSmoothingScale_pos (n : ℕ) : 0 < periodicElectricSmoothingScale n := by
  unfold periodicElectricSmoothingScale
  positivity

theorem periodicElectricSmoothingScale_le_one (n : ℕ) : periodicElectricSmoothingScale n ≤ 1 := by
  unfold periodicElectricSmoothingScale
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem tendsto_periodicElectricSmoothingScale : Tendsto periodicElectricSmoothingScale atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

end
end SineBetaDLR
end
