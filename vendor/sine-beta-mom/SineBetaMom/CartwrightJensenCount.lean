module

public import SineBetaMom.CartwrightFactorization
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.CastCard

@[expose] public section

open Complex Filter InnerProductSpace Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The strict Jensen sum over the real zeros, counted once. -/
noncomputable def cartwrightJensenSum (points : Set ℝ) (R : ℝ) : ℝ :=
  ∑ x ∈ symmetricTruncation points R, Real.log (R / |x|)

/-- Jensen's identity at a radius avoiding the real zeros. -/
theorem cartwrightJensenSum_eq_circleAverage {f : ℂ → ℂ} {points : Set ℝ} {R : ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0)
    (hLocal : (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) (hR : R ∈ regularZeroRadii points) :
    cartwrightJensenSum points R = Real.circleAverage (fun z => Real.log ‖f z‖) 0 R - Real.log ‖f 0‖ := by
  classical
  obtain ⟨g, hg, hgN, hgEq⟩ := exists_cartwright_disk_correction hf hf₀ hR.1 hLocal hZeros hSimple hR.2
  have hzF (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : f z ≠ 0 := by
    intro h
    obtain ⟨x, hx, rfl⟩ := hZeros ▸ (show z ∈ f ⁻¹' {0} from h)
    apply hR.2 x hx
    simpa [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hz
  have hx0 (x : ℝ) (hx : x ∈ symmetricTruncation points R) : x ≠ 0 := by
    rintro rfl
    have h := (mem_symmetricTruncation_of_finite hLocal).mp hx
    apply hf₀
    change (0 : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨0, h.1, by simp⟩
  have hBall (x : ℝ) (hx : x ∈ symmetricTruncation points R) : (x : ℂ) ∈ ball 0 R := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
      ((mem_symmetricTruncation_of_finite hLocal).mp hx).2
  have hH : HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall (0 : ℂ) |R|) := by
    rw [abs_of_pos hR.1]
    exact fun z hz => (hg z hz).harmonicAt_log_norm (hgN z hz)
  have hC : Real.circleAverage (fun z => Real.log ‖g z‖) 0 R =
      Real.circleAverage (fun z => Real.log ‖f z‖) 0 R := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hR.1] at hz
    have hNorm : ‖∏ x ∈ symmetricTruncation points R, canonicalFactor R (x : ℂ) z‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun x hx => norm_canonicalFactor_eval_circle_eq_one (hBall x hx) hz
    change Real.log ‖g z‖ = Real.log ‖f z‖
    rw [hgEq z (sphere_subset_closedBall hz) (hzF z hz), norm_mul, hNorm, one_mul]
  have hAt (x : ℝ) (hx : x ∈ symmetricTruncation points R) :
      ‖canonicalFactor R (x : ℂ) 0‖ = R / |x| := by
    simp [canonicalFactor_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR.1]
    field_simp [hR.1.ne', abs_ne_zero.mpr (hx0 x hx)]
  rw [← hC, hH.circleAverage_eq, hgEq 0 (mem_closedBall_self hR.1.le) hf₀, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun x hx =>
      canonicalFactor_ne_zero (hBall x hx) (mem_closedBall_self hR.1.le) (by exact_mod_cast (hx0 x hx).symm)))
      (norm_ne_zero_iff.mpr hf₀), add_sub_cancel_right, norm_prod]
  rw [Real.log_prod (fun x hx => by rw [hAt x hx]; exact (div_pos hR.1 (abs_pos.mpr (hx0 x hx))).ne'),
    cartwrightJensenSum]
  exact Finset.sum_congr rfl fun x hx => congrArg Real.log (hAt x hx).symm

theorem symmetricTruncation_mono {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) {r R : ℝ} (h : r ≤ R) :
    symmetricTruncation points r ⊆ symmetricTruncation points R := by
  intro x hx
  obtain ⟨hxP, hxr⟩ := (mem_symmetricTruncation_of_finite (hLocal r)).mp hx
  exact (mem_symmetricTruncation_of_finite (hLocal R)).mpr ⟨hxP, hxr.trans_le h⟩

private theorem cartwrightJensenSum_compare {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (h₀ : 0 ∉ points)
    {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    ((symmetricTruncation points r).card : ℝ) * Real.log (R / r) ≤
      cartwrightJensenSum points R - cartwrightJensenSum points r ∧
    cartwrightJensenSum points R - cartwrightJensenSum points r ≤
      ((symmetricTruncation points R).card : ℝ) * Real.log (R / r) := by
  classical
  let s := symmetricTruncation points r
  let S := symmetricTruncation points R
  have hs : s ⊆ S := symmetricTruncation_mono hLocal h
  have hRR : 0 < R := hr.trans_le h
  have hAbs (x : ℝ) (hx : x ∈ S) : 0 < |x| := by
    apply abs_pos.mpr
    rintro rfl
    exact h₀ ((mem_symmetricTruncation_of_finite (hLocal R)).mp hx).1
  have hLog (x : ℝ) (hx : x ∈ s) : Real.log (R / |x|) =
      Real.log (r / |x|) + Real.log (R / r) := by
    rw [Real.log_div hRR.ne' (hAbs x (hs hx)).ne',
      Real.log_div hr.ne' (hAbs x (hs hx)).ne', Real.log_div hRR.ne' hr.ne']
    ring
  have hSum : (∑ x ∈ s, Real.log (R / |x|)) =
      cartwrightJensenSum points r + (s.card : ℝ) * Real.log (R / r) := by
    calc
      _ = ∑ x ∈ s, (Real.log (r / |x|) + Real.log (R / r)) := Finset.sum_congr rfl hLog
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
  have hE : cartwrightJensenSum points R - cartwrightJensenSum points r =
      (∑ x ∈ S \ s, Real.log (R / |x|)) + (s.card : ℝ) * Real.log (R / r) := by
    have h := Finset.sum_sdiff (f := fun x : ℝ => Real.log (R / |x|)) hs
    change _ + _ = cartwrightJensenSum points R at h
    rw [hSum] at h
    linarith
  have hTerm (x : ℝ) (hx : x ∈ S \ s) : 0 ≤ Real.log (R / |x|) ∧ Real.log (R / |x|) ≤ Real.log (R / r) := by
    obtain ⟨hxS, hxs⟩ := Finset.mem_sdiff.mp hx
    have hxR := (mem_symmetricTruncation_of_finite (hLocal R)).mp hxS
    have hxr : r ≤ |x| := not_lt.mp fun h => hxs ((mem_symmetricTruncation_of_finite (hLocal r)).mpr ⟨hxR.1, h⟩)
    exact ⟨Real.log_nonneg ((one_le_div (hAbs x hxS)).mpr hxR.2.le),
      Real.log_le_log (div_pos hRR (hAbs x hxS)) (div_le_div_of_nonneg_left hRR.le hr hxr)⟩
  constructor
  · rw [hE]
    linarith [Finset.sum_nonneg (fun x hx => (hTerm x hx).1)]
  · rw [hE]
    calc
      _ ≤ (∑ x ∈ S \ s, Real.log (R / r)) + (s.card : ℝ) * Real.log (R / r) :=
        add_le_add_left (Finset.sum_le_sum fun x hx => (hTerm x hx).2) _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← add_mul, Finset.cast_card_sdiff hs, sub_add_cancel]

private theorem monotoneOn_cartwrightJensenSum {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (h₀ : 0 ∉ points) :
    MonotoneOn (cartwrightJensenSum points) (Ioi 0) := by
  intro r hr R hR h
  have hr₀ : 0 < r := hr
  have hJ := (cartwrightJensenSum_compare hLocal h₀ hr₀ h).1
  have hLog := Real.log_nonneg ((one_le_div hr₀).mpr h)
  exact sub_nonneg.mp ((mul_nonneg (Nat.cast_nonneg _) hLog).trans hJ)

private theorem tendsto_normalized_monotone_of_nearby {A : ℝ → ℝ} {good : Set ℝ} {a : ℝ}
    (hMono : MonotoneOn A (Ioi 0)) (hG : hasNearbyGoodZeroRadii good)
    (hA : Tendsto (fun R => A R / R) (atTop ⊓ 𝓟 good) (𝓝 a)) :
    Tendsto (fun R => A R / R) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds] at hA ⊢
  intro ε hε
  let η := min 1 (ε / (4 * (|a| + 2)))
  have hk : 0 < |a| + 2 := by positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hk))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hηε : η * (|a| + 2) ≤ ε / 4 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) hk)).mp (min_le_right 1 (ε / (4 * (|a| + 2))))
    change η * (4 * (|a| + 2)) ≤ ε at h
    linarith
  have hηP : 0 < 1 + η := by positivity
  have hScale : Tendsto (fun R : ℝ => (1 + η) * R) atTop atTop := tendsto_id.const_mul_atTop hηP
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_inf_principal.mp (hA η hη))
  let M := max 1 L
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hLM : L ≤ M := le_max_right ..
  filter_upwards [hG η hη, hScale.eventually (hG η hη), eventually_ge_atTop ((1 + η) * M)] with R h₁ h₂ hlarge
  obtain ⟨r, hrG, hrlo, hrhi⟩ := h₁
  obtain ⟨s, hsG, hslo, hshi⟩ := h₂
  rw [mul_div_cancel_left₀ _ hηP.ne'] at hslo
  have hMr : M ≤ r := ((le_div_iff₀ hηP).mpr (by linarith)).trans hrlo
  have hr₀ : 0 < r := hM.trans_le hMr
  have hR₀ : 0 < R := hr₀.trans_le hrhi
  have hs₀ : 0 < s := hR₀.trans_le hslo
  have hrC := hL r (hLM.trans hMr) hrG
  have hsC := hL s (hLM.trans (hMr.trans (hrhi.trans hslo))) hsG
  simp only [Real.dist_eq] at hrC hsC ⊢
  have hRatio₁ : |r / R - 1| ≤ η := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hR₀).mpr hrhi))]
    have h := (div_le_iff₀ hηP).mp hrlo
    have hh : R - r ≤ η * r := by linarith
    have hD : 1 - r / R ≤ η := by
      rw [← div_self hR₀.ne', ← sub_div]
      exact (div_le_iff₀ hR₀).mpr (hh.trans (mul_le_mul_of_nonneg_left (show r ≤ R by linarith) hη.le))
    linarith
  have hRatio₂ : |s / R - 1| ≤ η := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hR₀).mpr (by rwa [one_mul])))]
    rw [← div_self hR₀.ne', ← sub_div]
    apply (div_le_iff₀ hR₀).mpr
    linarith
  have hPert (u : ℝ) (hu : 0 < u) (huC : |A u / u - a| < η) (huR : |u / R - 1| ≤ η) :
      |A u / R - a| ≤ ε / 4 := by
    have huN : |u / R| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg hu.le hR₀.le)]
      linarith [(abs_le.mp huR).2]
    have hId : A u / R - a = (A u / u - a) * (u / R) + a * (u / R - 1) := by
      field_simp [hu.ne', hR₀.ne']
      ring
    rw [hId]
    calc
      _ ≤ |(A u / u - a) * (u / R)| + |a * (u / R - 1)| := abs_add_le ..
      _ ≤ η * 2 + |a| * η := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul huC.le huN (abs_nonneg _) hη.le)
          (mul_le_mul_of_nonneg_left huR (abs_nonneg _))
      _ ≤ _ := by linarith
  have hLo := div_le_div_of_nonneg_right (hMono hr₀ hR₀ hrhi) hR₀.le
  have hHi := div_le_div_of_nonneg_right (hMono hR₀ hs₀ hslo) hR₀.le
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp (hPert r hr₀ hrC hRatio₁)).1],
    by linarith [(abs_le.mp (hPert s hs₀ hsC hRatio₂)).2]⟩

private theorem circleAverage_indicatorFun_div (σ R : ℝ) (hR : 0 < R) :
    Real.circleAverage (fun z => σ * |z.im| / R) 0 R =
      Real.circleAverage (fun z => σ * |z.im|) 0 1 := by
  unfold Real.circleAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change σ * |(circleMap 0 R t).im| / R = σ * |(circleMap 0 1 t).im|
  have hMap : (circleMap 0 R t).im = R * (circleMap 0 1 t).im := by
    simp [circleMap_zero, Complex.mul_im]
  rw [hMap, abs_mul, abs_of_pos hR]
  field_simp

private theorem tendsto_jensenSum_normalized_of_indicator {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (h₀ : f 0 ≠ 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) {σ : ℝ} {good : Set ℝ}
    (hReg : good ⊆ regularZeroRadii points) (hNear : hasNearbyGoodZeroRadii good)
    (hInd : Tendsto (fun R => Real.circleAverage
      (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R) (atTop ⊓ 𝓟 good) (𝓝 0)) :
    Tendsto (fun R => cartwrightJensenSum points R / R) atTop
      (𝓝 (Real.circleAverage (fun z => σ * |z.im|) 0 1)) := by
  have hp0 : 0 ∉ points := by
    intro h
    apply h₀
    change (0 : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨0, h, by simp⟩
  let D := Real.circleAverage (fun z => σ * |z.im|) 0 1
  have hEvents : ∀ᶠ (R : ℝ) in atTop ⊓ 𝓟 good, R ∈ regularZeroRadii points :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => hReg h)
  have hAbs {R : ℝ} (hR : 0 < R) :
      |Real.circleAverage (fun z => Real.log ‖f z‖) 0 R / R - D| ≤
        Real.circleAverage (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R := by
    have hfI : CircleIntegrable (fun z => Real.log ‖f z‖) 0 R :=
      MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)
    have hI : CircleIntegrable (fun z => σ * |z.im|) 0 R :=
      (show Continuous (fun t : ℝ => σ * |(circleMap 0 R t).im|) by fun_prop).intervalIntegrable ..
    have hLeft :
        Real.circleAverage (fun z => Real.log ‖f z‖) 0 R / R - D =
          Real.circleAverage (fun z => (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R := by
      rw [show D = _ from (circleAverage_indicatorFun_div σ R hR).symm]
      have hDiv (g : ℂ → ℝ) : Real.circleAverage (fun z => g z / R) 0 R =
          Real.circleAverage g 0 R / R := by
        simp only [div_eq_inv_mul]
        change Real.circleAverage (fun z => R⁻¹ • g z) 0 R = R⁻¹ • Real.circleAverage g 0 R
        rw [Real.circleAverage_fun_smul]
      rw [hDiv, hDiv, Real.circleAverage_fun_sub hfI hI, sub_div]
    rw [hLeft]
    have hB := Real.norm_circleAverage_le_circleAverage_norm
      (f := fun z => (Real.log ‖f z‖ - σ * |z.im|) / R) (c := 0) (R := R)
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hR] using hB
  have hCL : Tendsto (fun R => Real.circleAverage (fun z => Real.log ‖f z‖) 0 R / R)
      (atTop ⊓ 𝓟 good) (𝓝 D) := by
    rw [Metric.tendsto_nhds] at hInd ⊢
    intro ε hε
    filter_upwards [hEvents, hInd ε hε] with R hR hL
    rw [Real.dist_eq] at hL ⊢
    simp only [sub_zero] at hL
    exact (hAbs hR.1).trans_lt ((le_abs_self _).trans_lt hL)
  have hSmall : Tendsto (fun R : ℝ => Real.log ‖f 0‖ / R) (atTop ⊓ 𝓟 good) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log ‖f 0‖)).mono_left
        (inf_le_left : atTop ⊓ 𝓟 good ≤ atTop)
  apply tendsto_normalized_monotone_of_nearby (monotoneOn_cartwrightJensenSum hLocal hp0) hNear
  have hT := hCL.sub hSmall
  rw [sub_zero] at hT
  exact hT.congr' (by
    filter_upwards [hEvents] with R hR
    rw [cartwrightJensenSum_eq_circleAverage hf h₀ (hLocal R) hZeros hSimple hR, sub_div])

private theorem normalized_absoluteZeroCount_tendsto_of_jensenSum {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (h₀ : 0 ∉ points) {d : ℝ}
    (hJ : Tendsto (fun R => cartwrightJensenSum points R / R) atTop (𝓝 d)) :
    Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop (𝓝 d) := by
  let J := cartwrightJensenSum points
  let N := fun R => ((symmetricTruncation points R).card : ℝ)
  let L := fun u : ℝ => (d - Real.exp (-u) * d) / u
  let U := fun u : ℝ => (Real.exp u * d - d) / u
  have hDpos : HasDerivAt (fun u => Real.exp u * d) d 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const d
  have hDneg : HasDerivAt (fun u => -(Real.exp (-u) * d)) d 0 := by
    have h := (((Real.hasDerivAt_exp (- (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).neg)).mul_const d).neg
    have hEq : (-(fun y : ℝ => (Real.exp ∘ Neg.neg) y * d)) = (fun u => -(Real.exp (-u) * d)) := by
      funext u
      rfl
    rw [hEq] at h
    simpa only [Real.exp_zero, neg_zero, one_mul, neg_one_mul, neg_neg] using h
  have hL : Tendsto L (𝓝[>] 0) (𝓝 d) := by
    refine hDneg.tendsto_slope_zero_right.congr fun u => ?_
    simp only [zero_add, neg_zero, Real.exp_zero, one_mul, smul_eq_mul, L, div_eq_inv_mul, sub_neg_eq_add]
    ring
  have hU : Tendsto U (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, Real.exp_zero, one_mul, smul_eq_mul, div_eq_inv_mul, U] using hDpos.tendsto_slope_zero_right
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, huL, huU, hu⟩ := ((hL.eventually (Metric.ball_mem_nhds d (half_pos hε))).and
    ((hU.eventually (Metric.ball_mem_nhds d (half_pos hε))).and self_mem_nhdsWithin)).exists
  change 0 < u at hu
  have hP : 0 < Real.exp u := Real.exp_pos _
  have hM : 0 < Real.exp (-u) := Real.exp_pos _
  have hP₁ : 1 ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hM₁ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let A := fun R : ℝ => (J R - J (Real.exp (-u) * R)) / R / u
  let B := fun R : ℝ => (J (Real.exp u * R) - J R) / R / u
  have hAlim : Tendsto A atTop (𝓝 (L u)) := by
    have hScaled := (hJ.comp (tendsto_id.const_mul_atTop hM)).const_mul (Real.exp (-u))
    refine ((hJ.sub hScaled).div_const u).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change (J R / R - Real.exp (-u) * (J (Real.exp (-u) * R) / (Real.exp (-u) * R))) / u = _
    dsimp [A]
    field_simp [hR.ne', hM.ne', hu.ne']
  have hBlim : Tendsto B atTop (𝓝 (U u)) := by
    have hScaled := (hJ.comp (tendsto_id.const_mul_atTop hP)).const_mul (Real.exp u)
    refine ((hScaled.sub hJ).div_const u).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change (Real.exp u * (J (Real.exp u * R) / (Real.exp u * R)) - J R / R) / u = _
    dsimp [B]
    field_simp [hR.ne', hP.ne', hu.ne']
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hAlim.eventually (Metric.ball_mem_nhds (L u) (half_pos hε)),
    hBlim.eventually (Metric.ball_mem_nhds (U u) (half_pos hε))] with R hR hAr hBr
  have hLower : A R ≤ N R / R := by
    have h := (cartwrightJensenSum_compare hLocal h₀ (mul_pos hM hR)
      (mul_le_of_le_one_left hR.le hM₁)).2
    have he : Real.log (R / (Real.exp (-u) * R)) = u := by
      rw [Real.log_div hR.ne' (mul_ne_zero hM.ne' hR.ne'), Real.log_mul hM.ne' hR.ne', Real.log_exp]
      ring
    rw [he] at h
    change J R - J (Real.exp (-u) * R) ≤ N R * u at h
    dsimp [A]
    refine (div_le_iff₀ hu).mpr ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hR.le
  have hUpper : N R / R ≤ B R := by
    have h := (cartwrightJensenSum_compare hLocal h₀ hR (le_mul_of_one_le_left hR.le hP₁)).1
    rw [mul_div_cancel_right₀ _ hR.ne', Real.log_exp] at h
    dsimp [B]
    refine (le_div_iff₀ hu).mpr ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hR.le
  change dist (N R / R) d < ε
  rw [Real.dist_eq]
  have hAA : dist (A R) d < ε := (dist_triangle (A R) (L u) d).trans_lt (by
    have h₁ := Metric.mem_ball.mp hAr
    have h₂ := Metric.mem_ball.mp huL
    linarith)
  have hBB : dist (B R) d < ε := (dist_triangle (B R) (U u) d).trans_lt (by
    have h₁ := Metric.mem_ball.mp hBr
    have h₂ := Metric.mem_ball.mp huU
    linarith)
  rw [Real.dist_eq] at hAA hBB
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hAA).1], by linarith [(abs_lt.mp hBB).2]⟩

/-- The total zero density follows from the L¹ circle-indicator asymptotic.
The proof applies the two Jensen logarithmic difference quotients. -/
theorem tendsto_absoluteZeroCount_of_indicator {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (h₀ : f 0 ≠ 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) {σ : ℝ} {good : Set ℝ}
    (hReg : good ⊆ regularZeroRadii points) (hNear : hasNearbyGoodZeroRadii good)
    (hInd : Tendsto (fun R => Real.circleAverage
      (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R) (atTop ⊓ 𝓟 good) (𝓝 0)) :
    Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop
      (𝓝 (Real.circleAverage (fun z => σ * |z.im|) 0 1)) := by
  have hp0 : 0 ∉ points := by
    intro h
    apply h₀
    change (0 : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨0, h, by simp⟩
  exact normalized_absoluteZeroCount_tendsto_of_jensenSum hLocal hp0
    (tendsto_jensenSum_normalized_of_indicator hf h₀ hLocal hZeros hSimple hReg hNear hInd)

end SineBetaMom

end
