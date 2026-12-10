module

public import SineBetaDLR.PeriodicStieltjes
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- Smooth fixed cutoffs have uniform first and second derivative bounds on
the compact transition interval. -/
theorem exists_cutoff_derivative_bounds {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (1 : ℝ) 2,
      ‖deriv χ s‖ ≤ M ∧ ‖deriv (deriv χ) s‖ ≤ M := by
  have hc1 := (contDiff_infty_iff_deriv.mp hχ).2
  have hc2 := (contDiff_infty_iff_deriv.mp hc1).2
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp (isCompact_Icc.image hc1.continuous).isBounded
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isCompact_Icc.image hc2.continuous).isBounded
  refine ⟨max 0 (max A B), le_max_left _ _, ?_⟩
  intro s hs
  exact ⟨(hA _ ⟨s, hs, rfl⟩).trans ((le_max_left A B).trans (le_max_right _ _)),
    (hB _ ⟨s, hs, rfl⟩).trans ((le_max_right A B).trans (le_max_right _ _))⟩

/-- On the endpoint transition layer the first derivative has its exact
inverse-gap size, with a numerical constant independent of `n` and `δ`. -/
theorem norm_periodicErrorPotentialDeriv_le_transition {n δ t : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4)
    (ht : t ∈ Icc (n - 2 * δ) (n - δ)) :
    ‖periodicErrorPotentialDeriv n t‖ ≤ 3 / δ := by
  have htp : 0 < t := by linarith [ht.1]
  have hgap : 0 < n - t := by linarith [ht.2]
  have hgap2 : n - t ≤ n / 2 := by linarith [ht.1]
  have hsinarg : (Real.pi / n) * t = Real.pi - (Real.pi / n) * (n - t) := by
    field_simp
    ring
  have hsin : 2 * (n - t) / n ≤ Real.sin ((Real.pi / n) * t) := by
    have hh := Real.mul_le_sin (mul_nonneg (div_pos Real.pi_pos hn).le hgap.le)
      (show (Real.pi / n) * (n - t) ≤ Real.pi / 2 by
        calc
          _ ≤ (Real.pi / n) * (n / 2) := mul_le_mul_of_nonneg_left hgap2 (div_pos Real.pi_pos hn).le
          _ = Real.pi / 2 := by field_simp)
    rw [hsinarg, Real.sin_pi_sub]
    convert hh using 1; field_simp
  have hspos : 0 < Real.sin ((Real.pi / n) * t) :=
    lt_of_lt_of_le (div_pos (by positivity) hn) hsin
  have hratio : |(Real.pi / n) * Real.cos ((Real.pi / n) * t) /
      Real.sin ((Real.pi / n) * t)| ≤ 2 / δ := by
    rw [abs_div, abs_mul, abs_of_pos (div_pos Real.pi_pos hn), abs_of_pos hspos]
    have hnum : Real.pi / n * |Real.cos ((Real.pi / n) * t)| ≤ Real.pi / n := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (div_pos Real.pi_pos hn).le
    apply (div_le_div_of_nonneg_right hnum hspos.le).trans
    apply (div_le_iff₀ hspos).mpr
    have hlow : 2 * δ / n ≤ Real.sin ((Real.pi / n) * t) :=
      (div_le_div_of_nonneg_right (by linarith [ht.2]) hn.le).trans hsin
    have hm := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 / δ by positivity)
    have he : 2 / δ * (2 * δ / n) = 4 / n := by field_simp; norm_num
    rw [he] at hm
    exact (div_le_div_of_nonneg_right Real.pi_lt_four.le hn.le).trans hm
  have hinv : |1 / t| ≤ 1 / δ := by
    rw [abs_of_pos (by positivity : 0 < 1 / t)]
    exact one_div_le_one_div_of_le hδ (by linarith [ht.1])
  calc
    ‖periodicErrorPotentialDeriv n t‖ ≤
        |(Real.pi / n) * Real.cos ((Real.pi / n) * t) / Real.sin ((Real.pi / n) * t)| + |1 / t| := by
      simpa only [periodicErrorPotentialDeriv, Real.norm_eq_abs] using abs_sub _ _
    _ ≤ 2 / δ + 1 / δ := add_le_add hratio hinv
    _ = 3 / δ := by ring

/-- The logarithmic transition difference is bounded uniformly: the growing
constant cap value cancels before derivatives of the cutoff appear. -/
theorem norm_periodicErrorPotential_sub_cap_le {n δ t : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4)
    (ht : t ∈ Icc (n - 2 * δ) (n - δ)) :
    ‖periodicErrorPotential n t - periodicErrorPotential n (n - 2 * δ)‖ ≤ 3 := by
  have hd (u : ℝ) (hu : u ∈ Icc (n - 2 * δ) (n - δ)) :
      HasDerivWithinAt (periodicErrorPotential n) (periodicErrorPotentialDeriv n u)
        (Icc (n - 2 * δ) (n - δ)) u := by
    apply (hasDerivAt_periodicErrorPotential hn (by linarith [hu.1]) ?_).hasDerivWithinAt
    rw [abs_of_pos (by linarith [hu.1] : 0 < u)]
    linarith [hu.2]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => norm_periodicErrorPotentialDeriv_le_transition hn hδ hδn hu)
    (convex_Icc _ _) (show n - 2 * δ ∈ Icc (n - 2 * δ) (n - δ) from ⟨le_rfl, by linarith⟩) ht
  apply he.trans
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
  calc
    3 / δ * (t - (n - 2 * δ)) ≤ 3 / δ * δ :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    _ = 3 := by field_simp


private def capDerivativeFormula (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv χ ((n - t) / δ) * (-1 / δ) *
      (periodicErrorPotential n t - periodicErrorPotential n (n - 2 * δ)) +
    χ ((n - t) / δ) * periodicErrorPotentialDeriv n t

private theorem hasDerivAt_cap_pos {n δ t : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (ht : t ∈ Ioo 0 n) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) :
    HasDerivAt (cappedPeriodicErrorPotential n δ χ) (capDerivativeFormula n δ χ t) t := by
  have hg : HasDerivAt (fun u : ℝ => (n - u) / δ) (-1 / δ) t := by
    convert ((hasDerivAt_const t n).sub (hasDerivAt_id t)).div_const δ using 1 <;> simp
  have hcut := ((contDiff_infty_iff_deriv.mp hχ).1 ((n - t) / δ)).hasDerivAt.comp t hg
  have hr := hasDerivAt_periodicErrorPotential hn ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
  have hd := ((hcut.mul (hr.sub_const (periodicErrorPotential n (n - 2 * δ)))).const_add
    (periodicErrorPotential n (n - 2 * δ)))
  apply hd.congr_of_eventuallyEq
  have he : ∀ᶠ u in 𝓝 t, u ∈ Ioo 0 n := isOpen_Ioo.mem_nhds ht
  filter_upwards [he] with u hu
  change cappedPeriodicErrorPotential n δ χ u = periodicErrorPotential n (n - 2 * δ) +
    χ ((n - u) / δ) * (periodicErrorPotential n u - periodicErrorPotential n (n - 2 * δ))
  unfold cappedPeriodicErrorPotential
  rw [abs_of_pos hu.1]
  split_ifs with hgap
  · rw [hχzero _ ⟨div_nonneg (by linarith [hu.2]) hδ.le, (div_le_one hδ).mpr hgap⟩]
    ring
  · ring

private theorem cappedPeriodicErrorKernel_formula_pos {n δ t : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (ht : t ∈ Ioo 0 n) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) :
    cappedPeriodicErrorKernel n δ χ t =
      χ ((n - t) / δ) * periodicErrorKernel n t +
        (2 / δ) * deriv χ ((n - t) / δ) * periodicErrorPotentialDeriv n t -
        (1 / δ ^ 2) * deriv (deriv χ) ((n - t) / δ) *
          (periodicErrorPotential n t - periodicErrorPotential n (n - 2 * δ)) := by
  have hg : HasDerivAt (fun u : ℝ => (n - u) / δ) (-1 / δ) t := by
    convert ((hasDerivAt_const t n).sub (hasDerivAt_id t)).div_const δ using 1 <;> simp
  have hc1 := (contDiff_infty_iff_deriv.mp hχ).2
  have ha := ((contDiff_infty_iff_deriv.mp hχ).1 ((n - t) / δ)).hasDerivAt.comp t hg
  have hda := ((contDiff_infty_iff_deriv.mp hc1).1 ((n - t) / δ)).hasDerivAt.comp t hg
  have hr := hasDerivAt_periodicErrorPotential hn ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
  have hdr := hasDerivAt_periodicErrorPotentialDeriv hn ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
  have hd := ((hda.mul_const (-1 / δ)).mul
    (hr.sub_const (periodicErrorPotential n (n - 2 * δ)))).add (ha.mul hdr)
  have he : deriv (cappedPeriodicErrorPotential n δ χ) =ᶠ[𝓝 t] capDerivativeFormula n δ χ := by
    have hloc : ∀ᶠ u in 𝓝 t, u ∈ Ioo 0 n := isOpen_Ioo.mem_nhds ht
    filter_upwards [hloc] with u hu
    exact (hasDerivAt_cap_pos hn hδ hu hχ hχzero).deriv
  have hde := hd.deriv
  change deriv (capDerivativeFormula n δ χ) t = _ at hde
  unfold cappedPeriodicErrorKernel
  rw [he.deriv_eq, hde]
  simp only [Function.comp_apply]
  ring


private theorem deriv2_even {f : ℝ → ℝ} (hf : Function.Even f) (t : ℝ) :
    deriv (deriv f) (-t) = deriv (deriv f) t := by
  have hfun : (fun u => f (-u)) = f := funext hf
  have hd (u : ℝ) : deriv f (-u) = -deriv f u := by
    have he := deriv_comp_neg f u
    rw [hfun] at he
    linarith
  have hdfun : (fun u => deriv f (-u)) = -(deriv f) := funext hd
  have he := congrArg (fun q : ℝ → ℝ => deriv q t) hdfun
  rw [deriv_comp_neg, deriv.neg] at he
  linarith

@[simp] theorem cappedPeriodicErrorKernel_neg (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    cappedPeriodicErrorKernel n δ χ (-t) = cappedPeriodicErrorKernel n δ χ t := by
  unfold cappedPeriodicErrorKernel
  rw [deriv2_even (cappedPeriodicErrorPotential_neg n δ χ)]

@[simp] theorem cappedPeriodicErrorKernel_abs (n δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    cappedPeriodicErrorKernel n δ χ |t| = cappedPeriodicErrorKernel n δ χ t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, cappedPeriodicErrorKernel_neg]

theorem cappedPeriodicErrorKernel_eq_zero_of_gap_lt {n δ t : ℝ} (χ : ℝ → ℝ)
    (ht : n - |t| < δ) : cappedPeriodicErrorKernel n δ χ t = 0 := by
  have he : cappedPeriodicErrorPotential n δ χ =ᶠ[𝓝 t]
      (fun _ => periodicErrorPotential n (n - 2 * δ)) := by
    have hloc : ∀ᶠ u in 𝓝 t, n - |u| < δ :=
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).mem_nhds ht
    filter_upwards [hloc] with u hu
    exact cappedPeriodicErrorPotential_eq_of_gap_le χ hu.le
  unfold cappedPeriodicErrorKernel
  rw [he.deriv.deriv_eq]
  simp

/-- A numerical transition-layer estimate prior to replacing `δ` by the
regularized distance `n-|t|+δ`. -/
theorem norm_cappedPeriodicErrorKernel_le_transition {n δ t M : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4)
    (ht : t ∈ Icc (n - 2 * δ) (n - δ)) (hM : 0 ≤ M)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχM : ∀ s ∈ Icc (1 : ℝ) 2, ‖deriv χ s‖ ≤ M ∧ ‖deriv (deriv χ) s‖ ≤ M) :
    ‖cappedPeriodicErrorKernel n δ χ t‖ ≤ (2 * periodicErrorKernelBound + 9 * M) / δ ^ 2 := by
  have htp : 0 < t := by linarith [ht.1]
  have htn : t < n := by linarith [ht.2]
  have hg : (n - t) / δ ∈ Icc (1 : ℝ) 2 :=
    ⟨(one_le_div hδ).mpr (by linarith [ht.2]), (div_le_iff₀ hδ).mpr (by linarith [ht.1])⟩
  have hcut : ‖χ ((n - t) / δ)‖ ≤ 1 := by
    have he := hχrange ((n - t) / δ) (show (n - t) / δ ∈ Ici (0 : ℝ) from le_trans (by norm_num) hg.1)
    simpa only [Real.norm_eq_abs, abs_of_nonneg he.1] using he.2
  have hkb := periodicErrorKernel_bounds hn (t := t) (by rw [abs_of_pos htp]; exact htn)
  have hk : ‖periodicErrorKernel n t‖ ≤ 2 * periodicErrorKernelBound / δ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hkb.1]
    apply hkb.2.trans
    have hninv : 1 / n ^ 2 ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hδ)
      (by nlinarith)
    have hginv : 1 / (n - t) ^ 2 ≤ 1 / δ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hδ) (by nlinarith [ht.2])
    calc
      periodicErrorKernelBound * (1 / n ^ 2 + 1 / (n - |t|) ^ 2) =
        periodicErrorKernelBound * (1 / n ^ 2 + 1 / (n - t) ^ 2) := by rw [abs_of_pos htp]
      _ ≤ periodicErrorKernelBound * (1 / δ ^ 2 + 1 / δ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hninv hginv) periodicErrorKernelBound_pos.le
      _ = _ := by ring
  rw [cappedPeriodicErrorKernel_formula_pos hn hδ ⟨htp, htn⟩ hχ hχzero]
  calc
    _ ≤ ‖χ ((n - t) / δ) * periodicErrorKernel n t‖ +
        ‖(2 / δ) * deriv χ ((n - t) / δ) * periodicErrorPotentialDeriv n t‖ +
        ‖(1 / δ ^ 2) * deriv (deriv χ) ((n - t) / δ) *
          (periodicErrorPotential n t - periodicErrorPotential n (n - 2 * δ))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1 * (2 * periodicErrorKernelBound / δ ^ 2) + (2 / δ) * M * (3 / δ) +
        (1 / δ ^ 2) * M * 3 := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / δ),
        abs_of_pos (by positivity : 0 < 1 / δ ^ 2)]
      gcongr
      · simpa only [Real.norm_eq_abs] using hcut
      · simpa only [Real.norm_eq_abs] using hk
      · simpa only [Real.norm_eq_abs] using (hχM _ hg).1
      · simpa only [Real.norm_eq_abs] using norm_periodicErrorPotentialDeriv_le_transition hn hδ hδn ht
      · simpa only [Real.norm_eq_abs] using (hχM _ hg).2
      · simpa only [Real.norm_eq_abs] using norm_periodicErrorPotential_sub_cap_le hn hδ hδn ht
    _ = _ := by ring


/-- An explicit admissible constant for the paper's cap estimate. -/
def cappedPeriodicCurvatureConstant (M : ℝ) : ℝ := 100 * (periodicErrorKernelBound + M + 1)

private theorem norm_cappedPeriodicErrorKernel_le_nonneg {n δ t M : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4) (ht0 : 0 ≤ t) (htn : t ≤ n)
    (hM : 0 ≤ M) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1)
    (hχM : ∀ s ∈ Icc (1 : ℝ) 2, ‖deriv χ s‖ ≤ M ∧ ‖deriv (deriv χ) s‖ ≤ M) :
    ‖cappedPeriodicErrorKernel n δ χ t‖ ≤
      cappedPeriodicCurvatureConstant M * (1 / n ^ 2 + 1 / (n - t + δ) ^ 2) := by
  have hK := periodicErrorKernelBound_pos
  have hC : 0 ≤ cappedPeriodicCurvatureConstant M := by
    unfold cappedPeriodicCurvatureConstant
    positivity
  have hden : 0 < n - t + δ := by linarith
  by_cases hcore : t < n - 2 * δ
  · rw [cappedPeriodicErrorKernel_eq hn hδ hχone (by rwa [abs_of_nonneg ht0])]
    have hg : 0 < n - t := by linarith
    have hk := periodicErrorKernel_bounds hn (t := t) (by rw [abs_of_nonneg ht0]; linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
    apply hk.2.trans
    rw [abs_of_nonneg ht0]
    have hrat : 1 / (n - t) ^ 2 ≤ 4 / (n - t + δ) ^ 2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hg) (sq_pos_of_pos hden)).mpr
      nlinarith
    have hcoef : 4 * periodicErrorKernelBound ≤ cappedPeriodicCurvatureConstant M := by
      unfold cappedPeriodicCurvatureConstant
      nlinarith [periodicErrorKernelBound_pos]
    calc
      _ ≤ periodicErrorKernelBound * (1 / n ^ 2 + 4 / (n - t + δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hrat) periodicErrorKernelBound_pos.le
      _ ≤ (4 * periodicErrorKernelBound) * (1 / n ^ 2 + 1 / (n - t + δ) ^ 2) := by
        have he : periodicErrorKernelBound * (1 / n ^ 2 + 4 / (n - t + δ) ^ 2) =
            (4 * periodicErrorKernelBound) * (1 / n ^ 2 + 1 / (n - t + δ) ^ 2) -
              3 * periodicErrorKernelBound * (1 / n ^ 2) := by ring
        rw [he]
        exact sub_le_self _ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  · by_cases hfar : n - t < δ
    · rw [cappedPeriodicErrorKernel_eq_zero_of_gap_lt χ (by rwa [abs_of_nonneg ht0]), norm_zero]
      positivity
    · have ht : t ∈ Icc (n - 2 * δ) (n - δ) := ⟨by linarith, by linarith⟩
      have hb := norm_cappedPeriodicErrorKernel_le_transition hn hδ hδn ht hM hχ hχzero hχrange hχM
      apply hb.trans
      let B := 2 * periodicErrorKernelBound + 9 * M
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hrat : 1 / δ ^ 2 ≤ 9 / (n - t + δ) ^ 2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hδ) (sq_pos_of_pos hden)).mpr
        nlinarith [ht.1]
      have hcoef : 9 * B ≤ cappedPeriodicCurvatureConstant M := by
        dsimp [B, cappedPeriodicCurvatureConstant]
        nlinarith [periodicErrorKernelBound_pos]
      calc
        B / δ ^ 2 = B * (1 / δ ^ 2) := by ring
        _ ≤ B * (9 / (n - t + δ) ^ 2) := mul_le_mul_of_nonneg_left hrat hB
        _ = (9 * B) * (1 / (n - t + δ) ^ 2) := by ring
        _ ≤ cappedPeriodicCurvatureConstant M * (1 / (n - t + δ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC

/-- Equation (38), with an explicit constant in terms of compact transition
bounds for the fixed cutoff's first two derivatives. -/
theorem norm_cappedPeriodicErrorKernel_le {n δ t M : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n / 4) (ht : |t| ≤ n)
    (hM : 0 ≤ M) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1)
    (hχM : ∀ s ∈ Icc (1 : ℝ) 2, ‖deriv χ s‖ ≤ M ∧ ‖deriv (deriv χ) s‖ ≤ M) :
    ‖cappedPeriodicErrorKernel n δ χ t‖ ≤
      cappedPeriodicCurvatureConstant M * (1 / n ^ 2 + 1 / (n - |t| + δ) ^ 2) := by
  rw [← cappedPeriodicErrorKernel_abs n δ χ t]
  exact norm_cappedPeriodicErrorKernel_le_nonneg hn hδ hδn (abs_nonneg t) ht hM
    hχ hχzero hχrange hχone hχM

/-- A fixed smooth bounded cutoff supplies one cap constant simultaneously
for all positive periods and all admissible cap widths. -/
theorem exists_cappedPeriodicErrorKernel_bound {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n δ t : ℝ}, 0 < n → 0 < δ → δ < n / 4 → |t| ≤ n →
      ‖cappedPeriodicErrorKernel n δ χ t‖ ≤ C * (1 / n ^ 2 + 1 / (n - |t| + δ) ^ 2) := by
  obtain ⟨M, hM, hχM⟩ := exists_cutoff_derivative_bounds hχ
  refine ⟨cappedPeriodicCurvatureConstant M, ?_, ?_⟩
  · unfold cappedPeriodicCurvatureConstant
    have hK := periodicErrorKernelBound_pos
    positivity
  · intro n δ t hn hδ hδn ht
    exact norm_cappedPeriodicErrorKernel_le hn hδ hδn ht hM hχ hχzero hχrange hχone hχM


private theorem tupleCumulative_zero_of_le {N : ℕ} (x : Fin N → ℝ) {t : ℝ}
    (ht : ∀ i, t ≤ x i) : tupleCumulative x t = 0 := by
  unfold tupleCumulative
  apply Finset.sum_eq_zero
  intro i _
  exact Set.indicator_of_notMem (not_lt.mpr (ht i)) _

private theorem tupleCumulative_full_of_lt {N : ℕ} (x : Fin N → ℝ) {t : ℝ}
    (ht : ∀ i, x i < t) : tupleCumulative x t = N := by
  have he : tupleCumulative x t = ∑ _i : Fin N, (1 : ℝ) := by
    unfold tupleCumulative
    apply Finset.sum_congr rfl
    intro i _
    exact Set.indicator_of_mem (ht i) _
  simpa using he

/-- A finite neutral tuple with no endpoint atoms has a common endpoint gap.
Its strict cumulative discrepancy consequently vanishes at least linearly at
both cell endpoints. -/
theorem exists_tupleDiscrepancy_endpoint_bound (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Ioo 0 (N : ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc 0 (N : ℝ),
      ‖tupleDiscrepancy x t‖ ≤ B * min t ((N : ℝ) - t) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin N,
      ε ∈ Ioo 0 (min (x i) ((N : ℝ) - x i)) :=
    Filter.eventually_all.mpr (fun i => Ioo_mem_nhdsGT (lt_min (hx i).1 (sub_pos.mpr (hx i).2)))
  obtain ⟨ε, hεall⟩ := hev.exists
  have hε : 0 < ε := (hεall ⟨0, hN⟩).1
  have hεx (i : Fin N) : ε < x i ∧ ε < (N : ℝ) - x i :=
    lt_min_iff.mp (hεall i).2
  let B : ℝ := (N : ℝ) / ε + 1
  have hB : 1 ≤ B := by
    have he : 0 ≤ (N : ℝ) / ε := by positivity
    dsimp [B]
    linarith
  have hBN : (N : ℝ) ≤ B * ε := by
    have he : (N : ℝ) / ε * ε = N := div_mul_cancel₀ _ hε.ne'
    dsimp [B]
    nlinarith
  refine ⟨B, hB, ?_⟩
  intro t ht
  by_cases hhalf : t ≤ (N : ℝ) - t
  · rw [min_eq_left hhalf]
    by_cases hnear : t < ε
    · have hc := tupleCumulative_zero_of_le x (fun i => by linarith [(hεx i).1])
      rw [tupleDiscrepancy, hc, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (one_mul t).symm.trans_le (mul_le_mul_of_nonneg_right hB ht.1)
    · exact (norm_tupleDiscrepancy_le x ht).trans
        (hBN.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ B)))
  · rw [min_eq_right (by linarith : (N : ℝ) - t ≤ t)]
    by_cases hnear : (N : ℝ) - t < ε
    · have hc := tupleCumulative_full_of_lt x (fun i => by linarith [(hεx i).2])
      rw [tupleDiscrepancy, hc, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (one_mul ((N : ℝ) - t)).symm.trans_le
        (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr ht.2))
    · exact (norm_tupleDiscrepancy_le x ht).trans
        (hBN.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ B)))

/-- The corner cancellation is the elementary inequality
`st/(s+t)^2 ≤ 1/4`, expressed symmetrically for cell margins. -/
theorem cell_margins_mul_le_gap_sq {n u v : ℝ}
    (hu : u ∈ Icc 0 n) (hv : v ∈ Icc 0 n) :
    4 * (min u (n - u) * min v (n - v)) ≤ (n - |u - v|) ^ 2 := by
  have hmu : 0 ≤ min u (n - u) := le_min hu.1 (sub_nonneg.mpr hu.2)
  have hmv : 0 ≤ min v (n - v) := le_min hv.1 (sub_nonneg.mpr hv.2)
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    have hp : min u (n - u) * min v (n - v) ≤ u * (n - v) :=
      mul_le_mul (min_le_left _ _) (min_le_right _ _) hmv hu.1
    nlinarith [sq_nonneg (u - (n - v))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hp : min u (n - u) * min v (n - v) ≤ (n - u) * v :=
      mul_le_mul (min_le_right _ _) (min_le_left _ _) hmv (sub_nonneg.mpr hu.2)
    nlinarith [sq_nonneg (v - (n - u))]


private theorem cumulative_curvature_product_bound {N : ℕ} (hN : 0 < N)
    (x : Fin N → ℝ) {B C δ u v κ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hx : ∀ t ∈ Icc 0 (N : ℝ), ‖tupleDiscrepancy x t‖ ≤ B * min t ((N : ℝ) - t))
    (hu : u ∈ Icc 0 (N : ℝ)) (hv : v ∈ Icc 0 (N : ℝ))
    (hden : 0 < (N : ℝ) - |u - v| + δ)
    (hκ : ‖κ‖ ≤ C * (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) - |u - v| + δ) ^ 2)) :
    ‖tupleDiscrepancy x u * tupleDiscrepancy x v * κ‖ ≤ 2 * B ^ 2 * C := by
  let a := min u ((N : ℝ) - u)
  let b := min v ((N : ℝ) - v)
  let D := (N : ℝ) - |u - v| + δ
  have ha : 0 ≤ a := le_min hu.1 (sub_nonneg.mpr hu.2)
  have hb : 0 ≤ b := le_min hv.1 (sub_nonneg.mpr hv.2)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have han : a ≤ N := (min_le_left _ _).trans hu.2
  have hbn : b ≤ N := (min_le_left _ _).trans hv.2
  have hpN : a * b ≤ (N : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul han hbn hb hn.le
  have hgap : 0 ≤ (N : ℝ) - |u - v| := by
    have he : |u - v| ≤ N := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    linarith
  have hpD : a * b ≤ D ^ 2 := by
    have he := cell_margins_mul_le_gap_sq hu hv
    change 4 * (a * b) ≤ ((N : ℝ) - |u - v|) ^ 2 at he
    have he2 : ((N : ℝ) - |u - v|) ^ 2 ≤ D ^ 2 := by dsimp [D]; nlinarith
    nlinarith [mul_nonneg ha hb]
  have hf1 : a * b / (N : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hn)).mpr hpN
  have hf2 : a * b / D ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hden)).mpr hpD
  have hf : a * b * (1 / (N : ℝ) ^ 2 + 1 / D ^ 2) ≤ 2 := by
    rw [mul_add, mul_one_div, mul_one_div]
    linarith
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (B * a) * (B * b) * (C * (1 / (N : ℝ) ^ 2 + 1 / D ^ 2)) := by
      gcongr
      · exact hx u hu
      · exact hx v hv
    _ = B ^ 2 * C * (a * b * (1 / (N : ℝ) ^ 2 + 1 / D ^ 2)) := by ring
    _ ≤ B ^ 2 * C * 2 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

theorem measurable_periodicErrorKernel (n : ℝ) : Measurable (periodicErrorKernel n) := by
  unfold periodicErrorKernel
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_eq_fun continuous_abs.measurable measurable_const) measurable_const
  unfold cyclicGapCurvature
  fun_prop

private theorem measurable_cappedPeriodicErrorKernel {n δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hδn : δ < n / 4) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0) (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Measurable (cappedPeriodicErrorKernel n δ χ) := by
  have hc := contDiff_cappedPeriodicErrorPotential hn hδ hδn hχ hχzero hχone
  have hc1 := (contDiff_infty_iff_deriv.mp hc).2
  have hc2 := (contDiff_infty_iff_deriv.mp hc1).2
  exact hc2.continuous.neg.measurable


private theorem ae_pair_mem_Ioc (N : ℕ) :
    ∀ᵐ p ∂(volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ))),
      p.1 ∈ Ioc 0 (N : ℝ) ∧ p.2 ∈ Ioc 0 (N : ℝ) := by
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_snd))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact ⟨hu, hv⟩

private theorem abs_sub_lt_of_Ioc {n u v : ℝ} (hu : u ∈ Ioc 0 n) (hv : v ∈ Ioc 0 n) :
    |u - v| < n := by
  rw [abs_lt]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private theorem ae_tuple_curvature_product_bound (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) {B C δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hx : ∀ t ∈ Icc 0 (N : ℝ), ‖tupleDiscrepancy x t‖ ≤ B * min t ((N : ℝ) - t))
    {k : ℝ → ℝ}
    (hk : ∀ t : ℝ, |t| < (N : ℝ) → ‖k t‖ ≤ C * (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) - |t| + δ) ^ 2)) :
    ∀ᵐ p ∂(volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ))),
      ‖tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 * k (p.1 - p.2)‖ ≤ 2 * B ^ 2 * C := by
  filter_upwards [ae_pair_mem_Ioc N] with p hp
  have hgap := abs_sub_lt_of_Ioc hp.1 hp.2
  exact cumulative_curvature_product_bound hN x hB hC hδ hx
    ⟨hp.1.1.le, hp.1.2⟩ ⟨hp.2.1.le, hp.2.2⟩ (by linarith)
    (hk _ hgap)

private theorem measurable_tuple_curvature_product {N : ℕ} (x : Fin N → ℝ)
    {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (fun p : ℝ × ℝ => tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 * k (p.1 - p.2)) :=
  (((measurable_tupleDiscrepancy x).comp measurable_fst).mul
    ((measurable_tupleDiscrepancy x).comp measurable_snd)).mul
      (hk.comp (measurable_fst.sub measurable_snd))

private theorem integrable_tuple_curvature_product_of_bound (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) {B C δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hx : ∀ t ∈ Icc 0 (N : ℝ), ‖tupleDiscrepancy x t‖ ≤ B * min t ((N : ℝ) - t))
    {k : ℝ → ℝ} (hkm : Measurable k)
    (hk : ∀ t : ℝ, |t| < (N : ℝ) → ‖k t‖ ≤ C * (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) - |t| + δ) ^ 2)) :
    Integrable (fun p : ℝ × ℝ => tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 * k (p.1 - p.2))
      ((volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ)))) :=
  (integrable_const (2 * B ^ 2 * C)).mono'
    (measurable_tuple_curvature_product x hkm).aestronglyMeasurable
    (ae_tuple_curvature_product_bound N hN x hB hC hδ hx hk)

/-- The actual singular curvature integrand is absolutely integrable, because
the cumulative charge factors cancel both opposite-corner singularities. -/
theorem integrable_tupleDiscrepancy_periodicErrorKernel (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Ioo 0 (N : ℝ)) :
    Integrable (fun p : ℝ × ℝ => tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 *
      periodicErrorKernel (N : ℝ) (p.1 - p.2))
      ((volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ)))) := by
  obtain ⟨B, hB, hxB⟩ := exists_tupleDiscrepancy_endpoint_bound N hN x hx
  apply integrable_tuple_curvature_product_of_bound N hN x (C := periodicErrorKernelBound) (δ := 0)
    (by linarith) periodicErrorKernelBound_pos.le le_rfl hxB (measurable_periodicErrorKernel _)
  intro t ht
  have hk := periodicErrorKernel_bounds (Nat.cast_pos.mpr hN) ht
  rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
  simpa only [add_zero] using hk.2

/-- Dominated convergence for the genuine cap curvatures against the neutral
cumulative product; the majorant is constant on the compact square. -/
theorem tendsto_integral_tupleDiscrepancy_cappedKernel (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Ioo 0 (N : ℝ)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Tendsto (fun δ => ∫ p, tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 *
      cappedPeriodicErrorKernel (N : ℝ) δ χ (p.1 - p.2)
      ∂(volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, tupleDiscrepancy x p.1 * tupleDiscrepancy x p.2 *
        periodicErrorKernel (N : ℝ) (p.1 - p.2)
        ∂(volume.restrict (Ioc 0 (N : ℝ))).prod (volume.restrict (Ioc 0 (N : ℝ))))) := by
  obtain ⟨B, hB, hxB⟩ := exists_tupleDiscrepancy_endpoint_bound N hN x hx
  obtain ⟨C, hC, hcap⟩ := exists_cappedPeriodicErrorKernel_bound hχ hχzero hχrange hχone
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ × ℝ => 2 * B ^ 2 * C)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (N : ℝ) / 4 by positivity)] with δ hδ
    exact (measurable_tuple_curvature_product x
      (measurable_cappedPeriodicErrorKernel hn hδ.1 hδ.2 hχ hχzero hχone)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (N : ℝ) / 4 by positivity)] with δ hδ
    exact ae_tuple_curvature_product_bound N hN x (by linarith) hC.le hδ.1.le hxB
      (fun t ht => hcap hn hδ.1 hδ.2 ht.le)
  · exact integrable_const _
  · filter_upwards [ae_pair_mem_Ioc N] with p hp
    have he := eventually_cappedPeriodicErrorKernel_eq hn (abs_sub_lt_of_Ioc hp.1 hp.2) hχone
    apply Filter.EventuallyEq.tendsto
    filter_upwards [he] with δ hδ
    rw [hδ]


/-- The curvature convergence in the iterated interval representation used in
Equations (35) and (39); all Fubini hypotheses are proved from the corner bound. -/
theorem tendsto_iterated_tupleDiscrepancy_cappedKernel (N : ℕ) (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, x i ∈ Ioo 0 (N : ℝ)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    Tendsto (fun δ => ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
      tupleDiscrepancy x u * tupleDiscrepancy x v * cappedPeriodicErrorKernel (N : ℝ) δ χ (u - v))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
        tupleDiscrepancy x u * tupleDiscrepancy x v * periodicErrorKernel (N : ℝ) (u - v))) := by
  obtain ⟨B, hB, hxB⟩ := exists_tupleDiscrepancy_endpoint_bound N hN x hx
  obtain ⟨C, hC, hcap⟩ := exists_cappedPeriodicErrorKernel_bound hχ hχzero hχrange hχone
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht := tendsto_integral_tupleDiscrepancy_cappedKernel N hN x hx hχ hχzero hχrange hχone
  rw [integral_prod _ (integrable_tupleDiscrepancy_periodicErrorKernel N hN x hx)] at ht
  simp_rw [intervalIntegral.integral_of_le hn.le]
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (N : ℝ) / 4 by positivity)] with δ hδ
  exact integral_prod _ (integrable_tuple_curvature_product_of_bound N hN x (by linarith)
    hC.le hδ.1.le hxB (measurable_cappedPeriodicErrorKernel hn hδ.1 hδ.2 hχ hχzero hχone)
      (fun t ht => hcap hn hδ.1 hδ.2 ht.le))

/-- The deterministic uncapped Eq. (35), obtained from the paper's exact cap.
The cutoff is arbitrary subject to its stated smoothness, range, and plateaux. -/
theorem periodicConfigurationError_eq_cumulative_of_cutoff (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχzero : ∀ s ∈ Icc (0 : ℝ) 1, χ s = 0)
    (hχrange : ∀ s ∈ Ici (0 : ℝ), χ s ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ s, 2 ≤ s → χ s = 1) :
    periodicConfigurationError (N : ℝ) γ =
      ∫ u in (0 : ℝ)..(N : ℝ), ∫ v in (0 : ℝ)..(N : ℝ),
        configurationDiscrepancy γ u * configurationDiscrepancy γ v * periodicErrorKernel (N : ℝ) (u - v) := by
  have hlim := tendsto_capped_cumulative_periodicError N hN γ hγ hs h0 hNN
    hχ hχzero hχrange hχone
  obtain ⟨x, _, hx, heq, _⟩ := exists_tuple_periodicComparisonBridge N hN γ hγ hs h0 hNN
  subst γ
  simp_rw [configurationDiscrepancy_ofTuple] at hlim ⊢
  exact tendsto_nhds_unique hlim
    (tendsto_iterated_tupleDiscrepancy_cappedKernel N hN x hx hχ hχzero hχrange hχone)

/-- A concrete fixed cutoff with the exact plateaux required in Section 5.2. -/
def periodicCapCutoff (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem contDiff_periodicCapCutoff : ContDiff ℝ (↑(⊤ : ℕ∞)) periodicCapCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem periodicCapCutoff_zero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : periodicCapCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.2)

theorem periodicCapCutoff_range (s : ℝ) (_hs : s ∈ Ici (0 : ℝ)) :
    periodicCapCutoff s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem periodicCapCutoff_one (s : ℝ) (hs : 2 ≤ s) : periodicCapCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Equation (35) with the actual uncapped kernel, independent of all cutoff
choices. The source's closed-box endpoint convention is retained exactly. -/
theorem periodicConfigurationError_eq_cumulative (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) :
    periodicConfigurationError (N : ℝ) γ =
      ∫ u in box (N : ℝ), ∫ v in box (N : ℝ),
        configurationDiscrepancy γ u * configurationDiscrepancy γ v * periodicErrorKernel (N : ℝ) (u - v) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [box_of_pos hn, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hn.le]
  exact periodicConfigurationError_eq_cumulative_of_cutoff N hN γ hγ hs h0 hNN
    contDiff_periodicCapCutoff periodicCapCutoff_zero periodicCapCutoff_range periodicCapCutoff_one

/-- Absolute integrability of the actual Eq. (35) integrand on the closed box. -/
theorem integrable_configurationDiscrepancy_periodicErrorKernel (N : ℕ) (hN : 0 < N)
    (γ : Configuration) (hγ : γ ∈ Configuration.fibre (box (N : ℝ)) N) (hs : γ.Simple)
    (h0 : γ.measure {0} = 0) (hNN : γ.measure {(N : ℝ)} = 0) :
    Integrable (fun p : ℝ × ℝ => configurationDiscrepancy γ p.1 * configurationDiscrepancy γ p.2 *
      periodicErrorKernel (N : ℝ) (p.1 - p.2))
      ((volume.restrict (box (N : ℝ))).prod (volume.restrict (box (N : ℝ)))) := by
  obtain ⟨x, _, hx, heq, _⟩ := exists_tuple_periodicComparisonBridge N hN γ hγ hs h0 hNN
  subst γ
  simp_rw [configurationDiscrepancy_ofTuple]
  have hLeb : volume.restrict (box (N : ℝ)) = volume.restrict (Ioc 0 (N : ℝ)) := by
    rw [box_of_pos (Nat.cast_pos.mpr hN)]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hLeb]
  exact integrable_tupleDiscrepancy_periodicErrorKernel N hN x hx

end
end SineBetaDLR
end
