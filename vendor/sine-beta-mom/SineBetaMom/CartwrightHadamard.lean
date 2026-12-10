module

public import SineBetaMom.CartwrightCanonicalApproximation
public import SineBetaMom.SecularZeroCount
import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

open Complex Filter Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem tendsto_log_genusOne_truncations {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (h₀ : f 0 = 1) (hG : CartwrightExponentialBound f)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) {t : ℝ} (ht : f (t : ℂ) ≠ 0) :
    Tendsto (fun R => Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖)
      (atTop ⊓ 𝓟 (regularZeroRadii points)) (𝓝 (Real.log ‖f (t : ℂ)‖ - t * (deriv f 0).re)) := by
  obtain ⟨Δ, hΔ, hGrow⟩ := hG
  let e (R : ℝ) := Real.log ‖f (t : ℂ)‖ - Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖ -
    t * (deriv f 0).re
  let A₁ (R : ℝ) := (4 * t ^ 2 / R ^ 2) * (2 * (1 + R) * Real.log Δ)
  let A₂ (R : ℝ) := (2 * t ^ 2 / R ^ 2) * ((1 + 2 * R) * Real.log Δ / Real.log 2)
  have hB₁ : Tendsto A₁ atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add tendsto_inv_atTop_zero
    have h' := h.const_mul (8 * t ^ 2 * Real.log Δ)
    rw [zero_pow two_ne_zero, zero_add, mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [A₁]
    field_simp [hR.ne']
    ring
  have hB₂ : Tendsto A₂ atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
    have h' := h.const_mul (2 * t ^ 2 * Real.log Δ / Real.log 2)
    rw [zero_pow two_ne_zero, mul_zero, zero_add, mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp [A₂]
    field_simp [hR.ne', Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hBound : ∀ᶠ R in atTop ⊓ 𝓟 (regularZeroRadii points), ‖e R‖ ≤ A₁ R + A₂ R := by
    refine eventually_inf_principal.mpr ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 * |t|))] with R hR hRegular
    have hR₁ : 1 ≤ R := (le_max_left ..).trans hR
    have hR₂ : |t| ≤ R / 2 := by linarith [(le_max_right 1 (2 * |t|)).trans hR]
    have hC := circleAverage_abs_log_norm_le_exponential_type hf h₀ hΔ hR₁ hGrow
    have hN := finite_real_zero_count_le hf h₀ hΔ hRegular.1 hGrow (symmetricTruncation points R)
      (fun x hx => by
        have hX := (mem_symmetricTruncation_of_finite (hLocal R)).mp hx
        refine ⟨hX.2.le, ?_⟩
        change (x : ℂ) ∈ f ⁻¹' {0}
        rw [hZeros]
        exact ⟨x, hX.1, rfl⟩)
    rw [Real.norm_eq_abs]
    apply (log_norm_sub_log_genusOne_truncation_le hf h₀ hRegular (hLocal R) hZeros hSimple hR₂ ht).trans
    exact add_le_add (mul_le_mul_of_nonneg_left hC (by positivity)) (mul_le_mul_of_nonneg_left hN (by positivity))
  have hE : Tendsto e (atTop ⊓ 𝓟 (regularZeroRadii points)) (𝓝 0) :=
    squeeze_zero_norm' hBound (by simpa only [add_zero] using (hB₁.add hB₂).mono_left inf_le_left)
  have hEq (R : ℝ) : Real.log ‖f (t : ℂ)‖ - t * (deriv f 0).re - e R =
      Real.log ‖normalizedGenusOneProduct points 0 R (t : ℂ)‖ := by
    dsimp [e]
    ring
  simpa only [sub_zero] using (tendsto_const_nhds.sub hE).congr hEq

private theorem normalizedGenusOneProduct_real (points : Set ℝ) (γ R t : ℝ) :
    (normalizedGenusOneProduct points γ R (t : ℂ)).im = 0 := by
  have hF : normalizedGenusOneProduct points γ R (t : ℂ) =
      ((Real.exp (-γ * t) * ∏ x ∈ symmetricTruncation points R, (1 - t / x) * Real.exp (t / x) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [hF, Complex.ofReal_im]

private theorem frequently_complex_ofReal_eq_of_eventually_real_eq {f g : ℂ → ℂ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (t : ℂ) = g (t : ℂ)) : ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = g z := by
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
  exact hT.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-- The normalized real genus-one Hadamard factorization follows from
exponential type and simple real zeros. The proof uses the finite canonical
disk decomposition and the second-order Poisson remainder. -/
theorem hasNormalizedGenusOneProduct_of_exponential_type_real_zeros {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (h₀ : f 0 = 1) (hReal : ∀ t : ℝ, (f (t : ℂ)).im = 0)
    (hG : CartwrightExponentialBound f) (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points) (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) :
    HasNormalizedGenusOneProduct f points := by
  let d := (deriv f 0).re
  let p : ℂ → ℂ := fun z => ∏' x : points, genusOneFactor (x : ℝ) z
  let g : ℂ → ℂ := fun z => Complex.exp ((d : ℂ) * z) * p z
  have hXS (x : ℝ) (hx : x ∈ points) : f (x : ℂ) = 0 := by
    change (x : ℂ) ∈ f ⁻¹' {0}
    rw [hZeros]
    exact ⟨x, hx, rfl⟩
  have hSq := summable_reciprocalSquare_of_exponential_bound hf h₀ hG hLocal hXS
  have hP' : TendstoLocallyUniformly (normalizedGenusOneProduct points 0) p atTop := by
    have h := genusOneProduct_tendstoLocallyUniformly hLocal hSq
    convert h using 1
    funext R z
    simp [normalizedGenusOneProduct, genusOneFactor]
  have hGU : TendstoLocallyUniformly (normalizedGenusOneProduct points (-d)) g atTop := by
    let e : ℂ → ℂ := fun z => Complex.exp ((d : ℂ) * z)
    have hE : Continuous e := by dsimp [e]; fun_prop
    have hEC : TendstoLocallyUniformly (fun _ : ℝ => e) e atTop := by
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun ε hε => Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
    have hPC : Continuous p := hP'.continuous (Eventually.of_forall fun R => by
      unfold normalizedGenusOneProduct
      fun_prop).frequently
    convert hEC.mul₀ hP' hE hPC using 1
    funext R z
    simp [normalizedGenusOneProduct, e]
  have hGD : Differentiable ℂ g := by
    apply differentiableOn_univ.mp
    exact (hGU.tendstoLocallyUniformlyOn (s := univ)).differentiableOn
      (Eventually.of_forall fun R => by unfold normalizedGenusOneProduct; fun_prop) isOpen_univ
  have hAtZero (γ : ℝ) (R : ℝ) : normalizedGenusOneProduct points γ R 0 = 1 := by
    simp [normalizedGenusOneProduct]
  have hp₀ : p 0 = 1 := tendsto_nhds_unique
    ((hP'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (0 : ℂ)))
    (tendsto_const_nhds.congr fun R => (hAtZero 0 R).symm)
  have hg₀ : g 0 = 1 := by simp [g, hp₀]
  have hgR (t : ℝ) : (g (t : ℂ)).im = 0 := by
    have h := (Complex.continuous_im.tendsto _).comp
      ((hGU.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (t : ℂ)))
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun R => (normalizedGenusOneProduct_real points (-d) R t).symm)
  have hgP : ∀ᶠ t : ℝ in 𝓝 0, 0 < (g (t : ℂ)).re := by
    have hT := (Complex.continuous_re.tendsto (g 0)).comp
      (hGD.continuous.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto (0 : ℝ)))
    rw [hg₀, Complex.one_re] at hT
    exact hT.eventually (show ∀ᶠ y : ℝ in 𝓝 1, 0 < y from Ioi_mem_nhds zero_lt_one)
  have hfP : ∀ᶠ t : ℝ in 𝓝 0, 0 < (f (t : ℂ)).re := by
    have hT := (Complex.continuous_re.tendsto (f 0)).comp
      (hf.continuous.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto (0 : ℝ)))
    rw [h₀, Complex.one_re] at hT
    exact hT.eventually (show ∀ᶠ y : ℝ in 𝓝 1, 0 < y from Ioi_mem_nhds zero_lt_one)
  have heq : ∀ᶠ t : ℝ in 𝓝 0, f (t : ℂ) = g (t : ℂ) := by
    filter_upwards [hfP, hgP] with t hfp hgp
    have hfn : f (t : ℂ) ≠ 0 := fun he => hfp.ne' (congrArg Complex.re he)
    have hgn : g (t : ℂ) ≠ 0 := fun he => hgp.ne' (congrArg Complex.re he)
    have hpn : p (t : ℂ) ≠ 0 := by intro he; exact hgn (by simp [g, he])
    let l := atTop ⊓ 𝓟 (regularZeroRadii points)
    let _ : l.NeBot := neBot_atTop_regularZeroRadii hLocal
    have hpLim : Tendsto (fun R => normalizedGenusOneProduct points 0 R (t : ℂ)) l (𝓝 (p (t : ℂ))) :=
      ((hP'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (t : ℂ))).mono_left inf_le_left
    have hpLog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hpn)).tendsto.comp hpLim.norm
    have hL := tendsto_nhds_unique hpLog (tendsto_log_genusOne_truncations hf h₀ hG hLocal hZeros hSimple hfn)
    have hLog : Real.log ‖g (t : ℂ)‖ = Real.log ‖f (t : ℂ)‖ := by
      rw [show g (t : ℂ) = Complex.exp ((d : ℂ) * (t : ℂ)) * p (t : ℂ) from rfl,
        norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hpn),
        Real.log_exp, hL, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [d]
      ring
    have hN := (Real.log_injOn_pos (norm_pos_iff.mpr hgn) (norm_pos_iff.mpr hfn) hLog)
    have hFR : f (t : ℂ) = (((f (t : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hReal t]
    have hGR : g (t : ℂ) = (((g (t : ℂ)).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hgR t]
    rw [hFR, hGR, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hgp, abs_of_pos hfp] at hN
    exact Complex.ext hN.symm (by rw [hReal t, hgR t])
  have hFG : f = g := AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
    (fun z _ => hGD.analyticAt z) (frequently_complex_ofReal_eq_of_eventually_real_eq heq)
  exact ⟨-d, hFG.symm ▸ hGU⟩

end SineBetaMom

end
