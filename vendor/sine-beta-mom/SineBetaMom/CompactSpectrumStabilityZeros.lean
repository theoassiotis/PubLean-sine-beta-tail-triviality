module

public import SineBetaMom.CompactSpectrumStabilityDirac
public import SineBetaMom.CompactSpectrumStabilityMultiplicities
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Module.End Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem summable_norm_reciprocalFactor_sub_one {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (z : ℂ) :
    Summable (fun i => ‖reciprocalGenusOneFactor (r i) z - 1‖) := by
  have hNorm (i : ι) : ‖z * (r i : ℂ)‖^2 = ‖z‖^2 * (r i)^2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply (hr.mul_left (3 * ‖z‖^2)).of_norm_bounded_eventually
  filter_upwards [(hr.mul_left (‖z‖^2)).tendsto_cofinite_zero.eventually_le_const zero_lt_one]
    with i hi
  have hz : ‖z * (r i : ℂ)‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    simpa only [hNorm, one_pow] using hi
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_assoc, ← hNorm]
  exact norm_primaryFactor_sub_one_le hz

private theorem reciprocalFactor_eq_zero_iff {r : ℝ} {z : ℂ} :
    reciprocalGenusOneFactor r z = 0 ↔ z * (r : ℂ) = 1 := by
  rw [reciprocalGenusOneFactor, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _),
    sub_eq_zero, eq_comm]

/-- The normalized reciprocal product has a zero exactly when one of its
nonzero entries contributes that zero. Padding contributes factors equal to one. -/
theorem normalizedReciprocalSecular_eq_zero_iff {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (γ : ℝ) (z : ℂ) :
    normalizedReciprocalSecular r γ z = 0 ↔ ∃ i, z * (r i : ℂ) = 1 := by
  rw [normalizedReciprocalSecular, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  constructor
  · intro h
    by_contra! hNone
    have hF (i : ι) : 1 + (reciprocalGenusOneFactor (r i) z - 1) ≠ 0 := by
      rw [add_sub_cancel]
      exact fun h0 => hNone i (reciprocalFactor_eq_zero_iff.mp h0)
    have hNe := tprod_one_add_ne_zero_of_summable hF
      (summable_norm_reciprocalFactor_sub_one hr z)
    exact hNe (by simpa only [add_sub_cancel] using h)
  · rintro ⟨i, hi⟩
    have hs (s : Set ι) : Multipliable
        (fun x : s => reciprocalGenusOneFactor (r x) z) :=
      multipliable_reciprocalGenusOneFactor _ (hr.subtype _) _
    rw [← Multipliable.tprod_mul_tprod_compl (hs {i}) (hs ({i} : Set ι)ᶜ),
      tprod_singleton i (fun j : ι => reciprocalGenusOneFactor (r j) z),
      reciprocalFactor_eq_zero_iff.mpr hi, zero_mul]

/-- The real zeros of the normalized resolvent product are precisely the
reciprocal eigenvalues of the conjugated inverse. -/
theorem diracResolventSecular_real_zero_iff (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (x : ℝ) :
    diracResolventSecular P hx hy hI (x : ℂ) = 0 ↔
      x ≠ 0 ∧ HasEigenvalue (diracResolventOperator P hx hy hI).toLinearMap x⁻¹ := by
  let S := diracResolventSpectrum P hx hy hI
  have hs := (hasSum_diracResolventSpectrum_intValue_sq P hx hy hI).summable
  rw [diracResolventSecular, normalizedReciprocalSecular_eq_zero_iff hs]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : x * S.intValue k = 1 :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_one] using hk)
    have hx0 : x ≠ 0 := fun h => by simp [h] at hk'
    refine ⟨hx0, (S.hasEigenvalue_iff_exists_value
      (diracResolventOperator_isSymmetric P hx hy hI) (inv_ne_zero hx0)).mpr ?_⟩
    refine ⟨Equiv.intEquivNatSumNat k, ?_⟩
    change S.intValue k = x⁻¹
    calc
      S.intValue k = (x⁻¹ * x) * S.intValue k := by rw [inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ := by rw [mul_assoc, hk', mul_one]
  · rintro ⟨hx0, hEv⟩
    obtain ⟨i, hi⟩ := (S.hasEigenvalue_iff_exists_value
      (diracResolventOperator_isSymmetric P hx hy hI) (inv_ne_zero hx0)).mp hEv
    refine ⟨Equiv.intEquivNatSumNat.symm i, ?_⟩
    change (x : ℂ) * (S.value (Equiv.intEquivNatSumNat (Equiv.intEquivNatSumNat.symm i)) : ℂ) = 1
    rw [Equiv.apply_symm_apply, hi, ← Complex.ofReal_mul, mul_inv_cancel₀ hx0, Complex.ofReal_one]

/-- A simple signed reciprocal list gives the normalized real-zero
genus-one product after discarding the zero padding. -/
theorem hasNormalizedGenusOneProduct_of_injOn_reciprocal_set
    {ι : Type*} {r : ι → ℝ} {points : Set ℝ}
    (hSquare : Summable (fun i => (r i)^2))
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hRange : ∀ x : ℝ, x ∈ points ↔ x ≠ 0 ∧ ∃ i, r i = x⁻¹)
    (hInj : Set.InjOn r {i | r i ≠ 0}) (γ : ℝ) :
    HasNormalizedGenusOneProduct (normalizedReciprocalSecular r γ) points := by
  let I := {i // r i ≠ 0}
  let f (i : I) : points :=
    ⟨(r i)⁻¹, (hRange _).mpr ⟨inv_ne_zero i.property, i, (inv_inv _).symm⟩⟩
  have hInjective : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (hInj i.property j.property (inv_injective (congrArg Subtype.val hij)))
  have hSurjective : Function.Surjective f := by
    intro x
    obtain ⟨hx, i, hi⟩ := (hRange x).mp x.property
    refine ⟨⟨i, hi.trans_ne (inv_ne_zero hx)⟩, Subtype.ext ?_⟩
    change (r i)⁻¹ = x
    rw [hi, inv_inv]
  let e := Equiv.ofBijective f ⟨hInjective, hSurjective⟩
  have hEntry (i : I) : ((e i : points) : ℝ)⁻¹ = r i := inv_inv _
  have hRestricted : Summable (fun i : I => (((e i : points) : ℝ)⁻¹)^2) := by
    have hEq : (fun i : I => (((e i : points) : ℝ)⁻¹)^2) =
        (fun i : I => (r i)^2) := funext fun i => congrArg (· ^ 2) (hEntry i)
    rw [hEq]
    exact hSquare.subtype _
  have hProduct := hasNormalizedGenusOneProduct_normalizedReciprocalSecular
    e hLocal hRestricted γ
  have hFn : normalizedReciprocalSecular r γ =
      normalizedReciprocalSecular (fun i : I => (((e i : points) : ℝ)⁻¹)) γ := by
    funext z
    unfold normalizedReciprocalSecular
    simp only [hEntry]
    congr 1
    symm
    exact tprod_subtype_eq_of_mulSupport_subset (f := fun i => reciprocalGenusOneFactor (r i) z)
      (s := {i | r i ≠ 0}) fun i hi h0 => hi (by simp [h0, reciprocalGenusOneFactor])
  exact hFn ▸ hProduct

/-- Identification of the nonzero reciprocal eigenvalues with a simple
locally finite real point set supplies its normalized genus-one factorization. -/
theorem hasNormalizedGenusOneProduct_diracResolventSecular
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    {points : Set ℝ} (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hMatch : ∀ x : ℝ, x ∈ points ↔
      x ≠ 0 ∧ HasEigenvalue (diracResolventOperator P hx hy hI).toLinearMap x⁻¹)
    (hSimple : ∀ a : ℝ, a ≠ 0 →
      Module.finrank ℝ (eigenspace (diracResolventOperator P hx hy hI).toLinearMap a) ≤ 1) :
    HasNormalizedGenusOneProduct (diracResolventSecular P hx hy hI) points := by
  let S := diracResolventSpectrum P hx hy hI
  have hSym := diracResolventOperator_isSymmetric P hx hy hI
  apply hasNormalizedGenusOneProduct_of_injOn_reciprocal_set
    (hasSum_diracResolventSpectrum_intValue_sq P hx hy hI).summable hLocal
  · intro x
    rw [hMatch]
    apply and_congr_right
    intro hx0
    rw [S.hasEigenvalue_iff_exists_value hSym (inv_ne_zero hx0)]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Equiv.intEquivNatSumNat.symm i, ?_⟩
      change S.value (Equiv.intEquivNatSumNat (Equiv.intEquivNatSumNat.symm i)) = x⁻¹
      rwa [Equiv.apply_symm_apply]
    · rintro ⟨k, hk⟩
      exact ⟨Equiv.intEquivNatSumNat k, hk⟩
  · intro i hi j hj he
    apply Equiv.intEquivNatSumNat.injective
    exact S.injOn_value_of_finrank_le_one
      (isCompactOperator_diracResolventOperator P hx hy hI) hSym hSimple hi hj he

end SineBetaMom

end
