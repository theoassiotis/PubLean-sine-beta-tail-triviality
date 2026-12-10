module

public import SineBetaDLR.Intensity
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
namespace StationaryVarianceFromFlux
noncomputable section

/-- The explicit deterministic two-scale estimate supplied by a smooth flux
argument. This definition does not assert that an actual field supplies it. -/
def TwoScaleBound (v tail : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ L T : ℝ, 1 ≤ L → 1 ≤ T → v L ≤ C * (1 + T + L ^ 2 / T * tail T)

/-- Substituting `T = δ L` and dividing by `L` separates the two limits. -/
theorem normalized_bound_fixed_scale {v tail : ℝ → ℝ} {C : ℝ}
    (hFlux : TwoScaleBound v tail C) {L δ : ℝ} (hL : 1 ≤ L)
    (hδ : 0 < δ) (hT : 1 ≤ δ * L) :
    v L / L ≤ C * (1 / L + δ + tail (δ * L) / δ) := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ (C * (1 + δ * L + L ^ 2 / (δ * L) * tail (δ * L))) / L :=
      div_le_div_of_nonneg_right (hFlux L (δ * L) hL hT) hLp.le
    _ = _ := by field_simp

/-- The two-scale conclusion of EHL (4.3), conditional only on the displayed
flux estimate, nonnegative discrepancy, and decay of the tail. First fix
`δ > 0` and put `T = δ L`; the final epsilon argument then sends `δ` to zero. -/
theorem normalized_variance_tendsto_zero {v tail : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ L : ℝ, 1 ≤ L → 0 ≤ v L)
    (hFlux : TwoScaleBound v tail C) (hTail : Tendsto tail atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => v L / L) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact ha.trans_le (div_nonneg (hv L hL) (by linarith))
  · intro a ha
    let δ : ℝ := a / (2 * (C + 1))
    have hden : 0 < 2 * (C + 1) := by positivity
    have hδ : 0 < δ := div_pos ha hden
    have hδeq : δ * (2 * (C + 1)) = a := div_mul_cancel₀ a hden.ne'
    have hCa : C * δ < a := by nlinarith
    have hScale : Tendsto (fun L : ℝ => δ * L) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_id
    have hRecip : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hBound : Tendsto (fun L : ℝ => C * (1 / L + δ + tail (δ * L) / δ))
        atTop (𝓝 (C * δ)) := by
      simpa using ((hRecip.add_const δ).add ((hTail.comp hScale).div_const δ)).const_mul C
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hScale.eventually (eventually_ge_atTop (1 : ℝ)), hBound.eventually_lt_const hCa]
      with L hL hT hb
    exact (normalized_bound_fixed_scale hFlux hL hδ hT).trans_lt hb

/-- The large linear estimate obtained by choosing `T = L`. A uniform tail
bound supplies a constant independent of `L`. -/
theorem variance_le_linear {v tail : ℝ → ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hFlux : TwoScaleBound v tail C)
    (hTail : ∀ T : ℝ, 1 ≤ T → tail T ≤ B) {L : ℝ} (hL : 1 ≤ L) :
    v L ≤ C * (2 + B) * L := by
  have hLp : 0 < L := by linarith
  have h := hFlux L L hL hL
  have hs : L ^ 2 / L = L := by field_simp
  rw [hs] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  nlinarith [mul_le_mul_of_nonneg_left (hTail L hL) hLp.le]

/-- Decay of the tail already gives an eventual linear bound with constant
`3 C`; no global tail bound is needed for large windows. -/
theorem eventually_variance_le_three_mul {v tail : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hFlux : TwoScaleBound v tail C)
    (hTail : Tendsto tail atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop, v L ≤ 3 * C * L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTail.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with L hL ht
  have hLp : 0 < L := by linarith
  have h := hFlux L L hL hL
  have hs : L ^ 2 / L = L := by field_simp
  rw [hs] at h
  calc
    _ ≤ C * (1 + L + L * tail L) := h
    _ ≤ C * (3 * L) := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left ht.le hLp.le]) hC
    _ = _ := by ring

section FluxCauchySchwarz

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- Volume Cauchy–Schwarz on an arbitrary finite support measure. All
integrability is with respect to volume on the support, with no surface trace. -/
theorem sq_integral_le_mass_mul_integral_sq (ν : Measure α) [IsFiniteMeasure ν]
    (hm : 0 < ν.real univ) {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => (f x) ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, (f x) ^ 2 ∂ν := by
  let a : ℝ := ∫ x, f x ∂ν
  let m : ℝ := ν.real univ
  let c : ℝ := a / m
  have hc : c * m = a := div_mul_cancel₀ a hm.ne'
  have he : (∫ x, (f x - c) ^ 2 ∂ν) =
      (∫ x, (f x) ^ 2 ∂ν) - (2*c)*a + m*c^2 := by
    have hfun : (fun x => (f x - c)^2) = fun x => (f x)^2 - (2*c)*f x + c^2 := by
      funext x
      ring
    rw [hfun, integral_add (f := fun x => (f x)^2 - (2*c)*f x) (g := fun _ => c^2)
      (hf2.sub (hf.const_mul (2*c))) (integrable_const _),
      integral_sub (f := fun x => (f x)^2) (g := fun x => (2*c)*f x)
        hf2 (hf.const_mul (2*c)), integral_const_mul, integral_const]
    rfl
  have hid : m * (∫ x, (f x - c) ^ 2 ∂ν) =
      m * (∫ x, (f x) ^ 2 ∂ν) - a^2 := by
    rw [he, ← hc]
    ring
  have hpos : 0 ≤ m * (∫ x, (f x - c) ^ 2 ∂ν) :=
    mul_nonneg hm.le (integral_nonneg fun x => sq_nonneg (f x - c))
  rw [hid] at hpos
  exact sub_nonneg.mp hpos

/-- A smooth volume flux bounded pointwise by `K` times a field norm has
square bounded by support volume times `K²` times the field mass. -/
theorem sq_volume_flux_le (ν : Measure α) [IsFiniteMeasure ν]
    (hm : 0 < ν.real univ) {f density : α → ℝ}
    (hf : Integrable f ν) (hf2 : Integrable (fun x => (f x)^2) ν)
    (hD : Integrable density ν) (K : ℝ)
    (hDom : ∀ᵐ x ∂ν, (f x)^2 ≤ K^2 * density x) :
    (∫ x, f x ∂ν)^2 ≤ ν.real univ * K^2 * ∫ x, density x ∂ν := by
  calc
    _ ≤ ν.real univ * ∫ x, (f x)^2 ∂ν := sq_integral_le_mass_mul_integral_sq ν hm hf hf2
    _ ≤ ν.real univ * ∫ x, K^2 * density x ∂ν :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hf2 (hD.const_mul _) hDom) hm.le
    _ = _ := by rw [integral_const_mul]; ring

/-- Expected volume-flux estimate. Joint measurability and expected field-mass
integrability also prove integrability of the squared flux; this is not a
surface integral or an assumption that an actual field realizes the premises. -/
theorem expected_sq_volume_flux_le (μ : Measure Ω) (ν : Measure α) [IsFiniteMeasure ν]
    (hm : 0 < ν.real univ) {f density : Ω → α → ℝ}
    (hfm : Measurable (fun p : Ω × α => f p.1 p.2))
    (hf : ∀ ω, Integrable (f ω) ν) (hf2 : ∀ ω, Integrable (fun x => (f ω x)^2) ν)
    (hD : ∀ ω, Integrable (density ω) ν)
    (hExpect : Integrable (fun ω => ∫ x, density ω x ∂ν) μ)
    (K : ℝ) (hDom : ∀ ω, ∀ᵐ x ∂ν, (f ω x)^2 ≤ K^2 * density ω x) :
    Integrable (fun ω => (∫ x, f ω x ∂ν)^2) μ ∧
      (∫ ω, (∫ x, f ω x ∂ν)^2 ∂μ) ≤
        ν.real univ * K^2 * ∫ ω, ∫ x, density ω x ∂ν ∂μ := by
  have hbound (ω : Ω) : (∫ x, f ω x ∂ν)^2 ≤
      ν.real univ * K^2 * ∫ x, density ω x ∂ν :=
    sq_volume_flux_le ν hm (hf ω) (hf2 ω) (hD ω) K (hDom ω)
  have hmeas : Measurable (fun ω => (∫ x, f ω x ∂ν)^2) :=
    hfm.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2
  have hi : Integrable (fun ω => (∫ x, f ω x ∂ν)^2) μ :=
    (hExpect.const_mul (ν.real univ * K^2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (∫ x, f ω x ∂ν))]
        exact hbound ω)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, ν.real univ * K^2 * (∫ x, density ω x ∂ν) ∂μ :=
      integral_mono hi (hExpect.const_mul _) hbound
    _ = _ := integral_const_mul _ _

/-- Combining support area, gradient, and expected field-mass bounds. This is
the generic estimate that can be applied to either smooth flux term. -/
theorem expected_sq_volume_flux_le_of_mass_bound (μ : Measure Ω) (ν : Measure α)
    [IsFiniteMeasure ν] (hm : 0 < ν.real univ) {f density : Ω → α → ℝ}
    (hfm : Measurable (fun p : Ω × α => f p.1 p.2))
    (hf : ∀ ω, Integrable (f ω) ν) (hf2 : ∀ ω, Integrable (fun x => (f ω x)^2) ν)
    (hD : ∀ ω, Integrable (density ω) ν)
    (hExpect : Integrable (fun ω => ∫ x, density ω x ∂ν) μ)
    (K : ℝ) (hDom : ∀ ω, ∀ᵐ x ∂ν, (f ω x)^2 ≤ K^2 * density ω x)
    {A B : ℝ} (hArea : ν.real univ ≤ A) (hB : 0 ≤ B)
    (hMass : (∫ ω, ∫ x, density ω x ∂ν ∂μ) ≤ B) :
    (∫ ω, (∫ x, f ω x ∂ν)^2 ∂μ) ≤ A * K^2 * B := by
  have h := (expected_sq_volume_flux_le μ ν hm hfm hf hf2 hD hExpect K hDom).2
  calc
    _ ≤ ν.real univ * K^2 * (∫ ω, ∫ x, density ω x ∂ν ∂μ) := h
    _ ≤ ν.real univ * K^2 * B :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hm.le (sq_nonneg K))
    _ ≤ A * K^2 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hArea (sq_nonneg K)) hB

end FluxCauchySchwarz

/-- Vertical smooth flux: support area is proportional to `T`, the gradient
bound is fixed, and the expected field mass has a uniform bound. -/
theorem vertical_flux_arithmetic {F area mass a b K T : ℝ}
    (_hT : 0 ≤ T) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hArea0 : 0 ≤ area)
    (hArea : area ≤ a * T) (hMass : mass ≤ b)
    (hFlux : F ≤ area * K^2 * mass) : F ≤ (a * K^2 * b) * T := by
  calc
    _ ≤ area * K^2 * mass := hFlux
    _ ≤ area * K^2 * b := mul_le_mul_of_nonneg_left hMass (mul_nonneg hArea0 (sq_nonneg K))
    _ ≤ (a * T) * K^2 * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hArea (sq_nonneg K)) hb
    _ = _ := by ring

/-- Horizontal smooth flux: support area is `O(L T)`, gradient is `O(1/T)`,
and expected field mass is `O(L tail(T))`. The resulting term is
`O(L² tail(T)/T)`. -/
theorem horizontal_flux_arithmetic {F area mass a b K L T τ : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hArea0 : 0 ≤ area) (hArea : area ≤ a * L * T) (hMass : mass ≤ b * L * τ)
    (hFlux : F ≤ area * (K/T)^2 * mass) :
    F ≤ (a * K^2 * b) * (L^2 / T * τ) := by
  calc
    _ ≤ area * (K/T)^2 * mass := hFlux
    _ ≤ area * (K/T)^2 * (b * L * τ) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hArea0 (sq_nonneg _))
    _ ≤ (a * L * T) * (K/T)^2 * (b * L * τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hArea (sq_nonneg _))
        (mul_nonneg (mul_nonneg hb hL) hτ)
    _ = _ := by field_simp

/-- Assembly of the two smooth volume-flux estimates into the displayed
two-scale discrepancy premise. The decomposition remains an explicit input. -/
theorem twoScaleBound_of_flux_terms {v tail : ℝ → ℝ}
    {vertical horizontal : ℝ → ℝ → ℝ} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hTail : ∀ T : ℝ, 1 ≤ T → 0 ≤ tail T)
    (hDecomp : ∀ L T : ℝ, 1 ≤ L → 1 ≤ T →
      v L ≤ a * (1 + vertical L T + horizontal L T))
    (hVertical : ∀ L T : ℝ, 1 ≤ L → 1 ≤ T → vertical L T ≤ b * T)
    (hHorizontal : ∀ L T : ℝ, 1 ≤ L → 1 ≤ T →
      horizontal L T ≤ d * (L^2 / T * tail T)) :
    TwoScaleBound v tail (a * (1+b+d)) := by
  intro L T hL hT
  have hTp : 0 ≤ T := by linarith
  have hY : 0 ≤ L^2 / T * tail T := mul_nonneg (div_nonneg (sq_nonneg L) hTp) (hTail T hT)
  have hcoef : 1 ≤ 1+b+d := by linarith
  calc
    _ ≤ a * (1 + vertical L T + horizontal L T) := hDecomp L T hL hT
    _ ≤ a * (1 + b*T + d*(L^2 / T * tail T)) :=
      mul_le_mul_of_nonneg_left (by linarith [hVertical L T hL hT, hHorizontal L T hL hT]) ha
    _ ≤ a * ((1+b+d) * (1+T+L^2 / T * tail T)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have ht := mul_le_mul_of_nonneg_right (show b ≤ 1+b+d by linarith) hTp
      have hy := mul_le_mul_of_nonneg_right (show d ≤ 1+b+d by linarith) hY
      nlinarith
    _ = _ := by ring

end
end StationaryVarianceFromFlux
end SineBetaDLR

end
