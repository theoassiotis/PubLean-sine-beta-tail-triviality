module

public import SineBetaMom.CartwrightGoodRadii
public import SineBetaMom.CartwrightHadamard
public import SineBetaMom.CartwrightProduct

@[expose] public section

open Complex Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Levin, Lectures on Entire Functions, §16.1 Theorem 2, in the form used
by the real, simple-zero factorization. The uniform error outside the
exceptional disks implies the displayed L¹ error on the good circles. -/
def RealZeroCartwrightIndicatorAsymptotics : Prop :=
  ∀ (f : ℂ → ℂ) (points : Set ℝ), IsCartwright f → f 0 ≠ 0 →
    (∀ t : ℝ, (f (t : ℂ)).im = 0) →
    (∀ R : ℝ, (points ∩ Icc (-R) R).Finite) →
    f ⁻¹' {0} = Complex.ofReal '' points →
    (∀ x ∈ points, deriv f (x : ℂ) ≠ 0) →
    ∃ (σ : ℝ) (good : Set ℝ), good ⊆ regularZeroRadii points ∧ hasNearbyGoodZeroRadii good ∧
      Tendsto (fun R => Real.circleAverage (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R) 0 R)
        (atTop ⊓ 𝓟 good) (𝓝 0)

/-- Levin, Lectures on Entire Functions, §17.2 Theorem 1(2), specialized to
simple real zeros. The common density need only exist for the factorization. -/
def RealZeroCartwrightBalancedDensities : Prop :=
  ∀ (f : ℂ → ℂ) (points : Set ℝ), IsCartwright f → f 0 ≠ 0 →
    (∀ t : ℝ, (f (t : ℂ)).im = 0) →
    (∀ R : ℝ, (points ∩ Icc (-R) R).Finite) →
    f ⁻¹' {0} = Complex.ofReal '' points →
    (∀ x ∈ points, deriv f (x : ℂ) ≠ 0) →
    ∃ d : ℝ,
      Tendsto (fun R => (((symmetricTruncation points R).filter (0 ≤ ·)).card : ℝ) / R) atTop (𝓝 d) ∧
      Tendsto (fun R => (((symmetricTruncation points R).filter (· < 0)).card : ℝ) / R) atTop (𝓝 d)

private theorem exponentialBound_div_const {f : ℂ → ℂ} (hG : CartwrightExponentialBound f) (c : ℂ) :
    CartwrightExponentialBound (fun z => f z / c) := by
  obtain ⟨Δ, hΔ, h⟩ := hG
  let a := max 1 ‖c‖⁻¹
  have ha : 1 ≤ a := le_max_left ..
  refine ⟨Δ * a, (lt_of_lt_of_le hΔ (le_mul_of_one_le_right (by positivity) ha)), fun z => ?_⟩
  rw [norm_div, div_eq_mul_inv, Real.mul_rpow (by positivity) (zero_le_one.trans ha)]
  have hA : ‖c‖⁻¹ ≤ a ^ (1 + ‖z‖) := by
    calc
      _ ≤ a := le_max_right ..
      _ = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ha (le_add_of_nonneg_right (norm_nonneg _))
  exact mul_le_mul (h z) hA (by positivity) (by positivity)

/-- The real, simple-zero symmetric product follows from the checked
genus-one representation and the reciprocal principal value. -/
theorem symmetric_product_identity_of_reciprocal_sum
    {f : ℂ → ℂ} {points : Set ℝ} (hf : IsCartwright f) (h₀ : f 0 ≠ 0)
    (hReal : ∀ x : ℝ, (f (x : ℂ)).im = 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0)
    (hSum : Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop
      (𝓝 (-(deriv f 0 / f 0).re))) :
    ∃ (a b : ℝ) (p : ℂ → ℂ),
      (∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (p z))) ∧
      ∀ z, f z = (a : ℂ) * Complex.exp (Complex.I * (b : ℂ) * z) * p z := by
  let g : ℂ → ℂ := fun z => f z / f 0
  have hg : Differentiable ℂ g := hf.1.div_const _
  have hg₀ : g 0 = 1 := div_self h₀
  have hDg (z : ℂ) : deriv g z = deriv f z / f 0 :=
    ((hf.1 z).hasDerivAt.div_const (f 0)).deriv
  have hRg (t : ℝ) : (g (t : ℂ)).im = 0 := by
    change (f (t : ℂ) / f 0).im = 0
    have hR₀ : (f 0).im = 0 := by simpa only [Complex.ofReal_zero] using hReal 0
    rw [Complex.div_im, hReal t, hR₀, zero_mul, mul_zero, sub_self]
  have hZG : g ⁻¹' {0} = Complex.ofReal '' points := by
    rw [← hZeros]
    ext z
    change f z / f 0 = 0 ↔ f z = 0
    rw [div_eq_zero_iff, or_iff_left h₀]
  have hSG (x : ℝ) (hx : x ∈ points) : deriv g (x : ℂ) ≠ 0 := by
    rw [hDg]
    exact div_ne_zero (hSimple x hx) h₀
  obtain ⟨γ, hGenus⟩ := hasNormalizedGenusOneProduct_of_exponential_type_real_zeros hg hg₀ hRg
    (exponentialBound_div_const hf.2.1 _) hLocal hZG hSG
  have hγ := congrArg Complex.re (deriv_zero_of_normalizedGenusOneProduct hGenus)
  rw [hDg, Complex.neg_re, Complex.ofReal_re] at hγ
  rw [hγ, neg_neg] at hSum
  refine ⟨(f 0).re, 0, g, symmetricRealZeroProduct_tendsto_of_genus_and_reciprocalSum hGenus hSum, fun z => ?_⟩
  have hC : ((f 0).re : ℂ) = f 0 := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im, Complex.ofReal_zero] using (hReal 0).symm
  rw [hC, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  change f z = f 0 * (f z / f 0)
  field_simp

/-- The real-zero Cartwright factorization used in Proposition 2.8 follows
from precisely the indicator and balanced-density parts of Levin's proof.
The finite-disk calculation and genus-one factorization are internal. -/
theorem realZeroCartwrightFactorization_of_asymptotics
    (hIndicator : RealZeroCartwrightIndicatorAsymptotics) (hDensity : RealZeroCartwrightBalancedDensities) :
    RealZeroCartwrightFactorization := by
  intro f points hf h₀ hReal hLocal hZeros hSimple
  obtain ⟨σ, good, hgReg, hgNear, hI⟩ := hIndicator f points hf h₀ hReal hLocal hZeros hSimple
  obtain ⟨d, hPos, hNeg⟩ := hDensity f points hf h₀ hReal hLocal hZeros hSimple
  have hBalanced : Tendsto (fun R => symmetricSignedZeroCount points R / R) atTop (𝓝 0) := by
    have h := hPos.sub hNeg
    rw [sub_self] at h
    refine h.congr fun R => ?_
    rw [symmetricSignedZeroCount_eq_card_difference, sub_div]
  have hCount : Tendsto (fun R => ((symmetricTruncation points R).card : ℝ) / R) atTop (𝓝 (d + d)) := by
    refine (hPos.add hNeg).congr fun R => ?_
    have h := Finset.card_filter_add_card_filter_not (s := symmetricTruncation points R) (0 ≤ ·)
    simp only [not_le] at h
    have hc : (((symmetricTruncation points R).filter (0 ≤ ·)).card : ℝ) +
        (((symmetricTruncation points R).filter (· < 0)).card : ℝ) = (symmetricTruncation points R).card := by
      exact_mod_cast h
    rw [← add_div, hc]
  have hReg : ∀ᶠ (R : ℝ) in atTop ⊓ 𝓟 good, R ∈ regularZeroRadii points :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => hgReg h)
  have hBound := tendsto_cartwrightBoundaryCoefficient_of_indicator_error hf.1 σ
    (hReg.mono fun _ hR => hR.1) hI
  have hAlong := tendsto_symmetricReciprocalSum_along_regular_radii hf.1 h₀ hLocal hZeros hSimple
    inf_le_left hReg hBound hBalanced
  have hSum := tendsto_symmetricReciprocalSum_of_nearby_good_radii hLocal hgNear hCount hAlong
  exact symmetric_product_identity_of_reciprocal_sum hf h₀ hReal hLocal hZeros hSimple hSum

end SineBetaMom

end
