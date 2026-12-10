module

public import SineBetaDLR.CircularDysonBridge
public import CBetaE.JackCircularEigenfunction
public import CBetaE.JackElementaryPieri
public import CBetaE.CircularGradientOperator
public import CBetaE.CircularDensityIntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open CBetaE Filter Finset MeasureTheory
open scoped Classical ComplexConjugate ENNReal

namespace SineBetaDLR

noncomputable section

private theorem signature_eq_zero_of_degree_le_index {N k : ℕ} (top : Signature N)
    (hdegree : rowSum top.val = k) (j : Fin N) (hj : k ≤ (j : ℕ)) :
    top.val j = 0 := by
  by_contra h
  have hpos : 1 ≤ top.val j := Nat.one_le_iff_ne_zero.mpr h
  have hbound : (j : ℕ) + 1 ≤ rowSum top.val := by
    calc
      (j : ℕ) + 1 = ∑ _i ∈ Finset.Iic j, (1 : ℕ) := by simp [Fin.card_Iic]
      _ ≤ ∑ i ∈ Finset.Iic j, top.val i :=
        sum_le_sum fun i hi => hpos.trans (top.property (Finset.mem_Iic.mp hi))
      _ ≤ rowSum top.val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-- A Jack eigenvalue in a nonzero degree at most half the rank has a gap
of at least `δNk/2`. Only the pairs meeting a zero coordinate are needed. -/
theorem jackCircularEigenvalue_lowDegree {N k : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 0 < k) (hNk : 2 * k ≤ N) (top : Signature N)
    (hdegree : rowSum top.val = k) :
    δ * (N : ℝ) * (k : ℝ) / 2 ≤ jackCircularEigenvalue δ top := by
  let a : Fin N := ⟨k, by omega⟩
  let f (i j : Fin N) : ℝ := if i < j then (top.val i : ℝ) - top.val j else 0
  have hs : ∑ i, (top.val i : ℝ) = k := by exact_mod_cast hdegree
  have hf (i j : Fin N) : 0 ≤ f i j := by
    by_cases hij : i < j
    · simpa [f, hij] using (show (top.val j : ℝ) ≤ top.val i by
        exact_mod_cast top.property hij.le)
    · simp [f, hij]
  have hzero (j : Fin N) (hj : a ≤ j) : top.val j = 0 :=
    signature_eq_zero_of_degree_le_index top hdegree j hj
  have hhigh (j : Fin N) (hj : j ∈ Finset.Ici a) : ∑ i, f i j = (k : ℝ) := by
    rw [← hs]
    apply sum_congr rfl
    intro i _
    have hj' := Finset.mem_Ici.mp hj
    by_cases hij : i < j
    · simp [f, hij, hzero j hj']
    · simp [f, hij, hzero i (hj'.trans (le_of_not_gt hij))]
  have hpair : (N - k : ℕ) * (k : ℝ) ≤ ∑ i, ∑ j, f i j := by
    rw [sum_comm]
    calc
      _ = ∑ j ∈ Finset.Ici a, ∑ i, f i j := by
        rw [sum_congr rfl hhigh]
        simp [Fin.card_Ici, a]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => sum_nonneg fun i _ => hf i j)
  have hhalf : (N : ℝ) / 2 ≤ (N - k : ℕ) := by
    have hkn : k ≤ N := by omega
    have hh : (2 : ℝ) * k ≤ N := by exact_mod_cast hNk
    rw [Nat.cast_sub hkn]
    linarith
  calc
    _ = δ * ((N : ℝ) / 2 * k) := by ring
    _ ≤ δ * ∑ i, ∑ j, f i j :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hhalf (by positivity)).trans hpair) hδ
    _ ≤ jackCircularEigenvalue δ top := by
      rw [jackCircularEigenvalue]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => sq_nonneg _)

private def jackDegreeSpan (N k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Submodule ℝ (MvPolynomial (Fin N) ℝ) :=
  Submodule.span ℝ (Set.range fun top : {top : Signature N // rowSum top.val = k} =>
    jackPolynomial δ hδ top.val)

private theorem jackPolynomial_mem_degreeSpan {N k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (top : Signature N) (htop : rowSum top.val = k) :
    jackPolynomial δ hδ top ∈ jackDegreeSpan N k δ hδ :=
  Submodule.subset_span ⟨⟨top, htop⟩, rfl⟩

private theorem esymm_mul_mem_jackDegreeSpan {N k r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {p : MvPolynomial (Fin N) ℝ} (hp : p ∈ jackDegreeSpan N k δ hδ) :
    MvPolynomial.esymm (Fin N) ℝ r * p ∈ jackDegreeSpan N (k + r) δ hδ := by
  change p ∈ Submodule.span ℝ (Set.range _) at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨top, rfl⟩ := hq
    rw [jackPolynomial_pieri_esymm]
    apply Submodule.sum_mem
    intro s _
    rw [← MvPolynomial.smul_eq_C_mul]
    apply Submodule.smul_mem
    apply jackPolynomial_mem_degreeSpan
    rw [Signature.StripIndex.rowSum_raised, top.property]
  | zero => simpa only [mul_zero] using (jackDegreeSpan N (k + r) δ hδ).zero_mem
  | add p q _ _ hp hq =>
    rw [mul_add]
    exact (jackDegreeSpan N (k + r) δ hδ).add_mem hp hq
  | smul c p _ hp =>
    rw [mul_smul_comm]
    exact (jackDegreeSpan N (k + r) δ hδ).smul_mem c hp

private theorem esymm_mem_jackDegreeSpan {N r : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    MvPolynomial.esymm (Fin N) ℝ r ∈ jackDegreeSpan N r δ hδ := by
  have hzero : jackPolynomial δ hδ (constantSignature N 0) ∈ jackDegreeSpan N 0 δ hδ :=
    jackPolynomial_mem_degreeSpan hδ _ (by simp [rowSum, constantSignature])
  have h := esymm_mul_mem_jackDegreeSpan (r := r) hδ hzero
  simpa only [zero_add, jackPolynomial_constantSignature, pow_zero, prod_const_one, mul_one] using h

/-- Only Jack polynomials of the announced degree are required to represent
a positive power sum. Newton's identity and the checked Pieri rule suffice. -/
private theorem psum_mem_jackDegreeSpan {N k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    MvPolynomial.psum (Fin N) ℝ k ∈ jackDegreeSpan N k δ hδ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [MvPolynomial.psum_eq_mul_esymm_sub_sum _ _ _ hk]
    apply Submodule.sub_mem
    · have hscalar : (-1 : MvPolynomial (Fin N) ℝ) ^ (k + 1) *
          (k : MvPolynomial (Fin N) ℝ) = MvPolynomial.C ((-1 : ℝ) ^ (k + 1) * (k : ℝ)) := by simp
      rw [hscalar, ← MvPolynomial.smul_eq_C_mul]
      exact (jackDegreeSpan N k δ hδ).smul_mem _ (esymm_mem_jackDegreeSpan hδ)
    · apply Submodule.sum_mem
      intro ab hab
      obtain ⟨hab, ha⟩ := Finset.mem_filter.mp hab
      have hab := Finset.mem_antidiagonal.mp hab
      have ha₀ : 0 < ab.1 := ha.1
      have ha₁ : ab.1 < k := ha.2
      have hb : 0 < ab.2 := by omega
      have hbk : ab.2 < k := by omega
      have hs := esymm_mul_mem_jackDegreeSpan (r := ab.1) hδ (ih ab.2 hbk hb)
      rw [add_comm, hab] at hs
      have hscalar : (-1 : MvPolynomial (Fin N) ℝ) ^ ab.1 =
          MvPolynomial.C ((-1 : ℝ) ^ ab.1) := by simp
      rw [mul_assoc, hscalar, ← MvPolynomial.smul_eq_C_mul]
      exact (jackDegreeSpan N k δ hδ).smul_mem _ hs

private def jackPairing {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p q : MvPolynomial (Fin N) ℝ) : ℂ :=
  ∫ θ, (cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
    (star (circularPolynomialEvaluation p θ) * circularPolynomialEvaluation q θ)
    ∂torusMeasure N

private theorem integrable_jackPairing {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p q : MvPolynomial (Fin N) ℝ) :
    Integrable (fun θ => (cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
      (star (circularPolynomialEvaluation p θ) * circularPolynomialEvaluation q θ))
      (torusMeasure N) :=
  ((Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))).mul
      ((continuous_circularPolynomialEvaluation p).star.mul
        (continuous_circularPolynomialEvaluation q))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem jackPairing_operator {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : MvPolynomial (Fin N) ℝ) (q : MvPolynomial.symmetricSubalgebra (Fin N) ℝ) :
    jackPairing hδ p (circularJackOperator δ q) =
      ∑ i : Fin N, jackPairing hδ (jackEuler i p) (jackEuler i q.val) := by
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let f (i : Fin N) (θ : Fin N → Angle) : ℂ :=
    star (circularPolynomialEvaluation p θ) * circularPolynomialEvaluation (jackEuler i q.val) θ
  let df (i : Fin N) (θ : Fin N → Angle) : ℂ :=
    a * (star (circularPolynomialEvaluation p θ) *
      circularPolynomialEvaluation (jackEuler i (jackEuler i q.val)) θ -
      star (circularPolynomialEvaluation (jackEuler i p) θ) *
      circularPolynomialEvaluation (jackEuler i q.val) θ)
  have hfc (i : Fin N) : Continuous (f i) :=
    (continuous_circularPolynomialEvaluation p).star.mul
      (continuous_circularPolynomialEvaluation _)
  have hdfc (i : Fin N) : Continuous (df i) :=
    (((continuous_circularPolynomialEvaluation p).star.mul
        (continuous_circularPolynomialEvaluation _)).sub
      ((continuous_circularPolynomialEvaluation _).star.mul
        (continuous_circularPolynomialEvaluation _))).const_mul a
  have hderiv (i : Fin N) (θ : Fin N → Angle) (t : ℝ) :
      HasDerivAt (fun x : ℝ => f i (Function.update θ i (x : Angle)))
        (df i (Function.update θ i (t : Angle))) t := by
    have h := (hasDerivAt_circularPolynomialEvaluation p θ i t).star.mul
      (hasDerivAt_circularPolynomialEvaluation (jackEuler i q.val) θ i t)
    convert h using 1
    simp only [df, a, star_mul, Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hi (i : Fin N) :
      (∫ θ, (cbetaDensityGradient δ i θ : ℂ) * f i θ ∂torusMeasure N) =
        a * (jackPairing hδ (jackEuler i p) (jackEuler i q.val) -
          jackPairing hδ p (jackEuler i (jackEuler i q.val))) := by
    rw [integral_cbetaDensity_parts hδ i (f i) (df i) (hfc i) (hdfc i) (hderiv i)]
    have he :
        (fun θ => (cbetaDensity (2 * δ) (by positivity) θ : ℂ) * df i θ) =
          (fun θ => a * ((cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
            (star (circularPolynomialEvaluation p θ) *
              circularPolynomialEvaluation (jackEuler i (jackEuler i q.val)) θ) -
            (cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
            (star (circularPolynomialEvaluation (jackEuler i p) θ) *
              circularPolynomialEvaluation (jackEuler i q.val) θ))) := by
      funext θ
      dsimp only [df]
      ring
    rw [he, integral_const_mul, integral_sub (integrable_jackPairing hδ _ _)
      (integrable_jackPairing hδ _ _)]
    unfold jackPairing
    ring
  have hsum :
      (∑ i : Fin N, ∫ θ, (cbetaDensityGradient δ i θ : ℂ) * f i θ ∂torusMeasure N) =
        a * (jackPairing hδ p (circularJackOperator δ q) -
          ∑ i : Fin N, jackPairing hδ p (jackEuler i (jackEuler i q.val))) := by
    rw [← integral_finsetSum _ (fun i _ => integrable_cbetaDensityGradient_mul hδ i (f i) (hfc i))]
    have he (θ : Fin N → Angle) :
        (∑ i : Fin N, (cbetaDensityGradient δ i θ : ℂ) * f i θ) =
          a * ((cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
            (star (circularPolynomialEvaluation p θ) *
              circularPolynomialEvaluation (circularJackOperator δ q) θ) -
            ∑ i : Fin N, (cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
              (star (circularPolynomialEvaluation p θ) *
                circularPolynomialEvaluation (jackEuler i (jackEuler i q.val)) θ)) := by
      calc
        _ = star (circularPolynomialEvaluation p θ) *
            ∑ i : Fin N, (cbetaDensityGradient δ i θ : ℂ) *
              circularPolynomialEvaluation (jackEuler i q.val) θ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          unfold f
          ring
        _ = _ := by
          rw [sum_densityGradient_Euler hδ]
          simp only [a, mul_sub, mul_sum]
          congr 1
          · ring
          · apply sum_congr rfl
            intro i _
            ring
    simp_rw [he]
    rw [integral_const_mul, integral_sub (integrable_jackPairing hδ _ _) (integrable_finsetSum _
        (fun i _ => integrable_jackPairing hδ p (jackEuler i (jackEuler i q.val)))),
      integral_finsetSum _ (fun i _ => integrable_jackPairing hδ p (jackEuler i (jackEuler i q.val)))]
    rfl
  simp only [hi, ← mul_sum, sum_sub_distrib] at hsum
  have ha : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact (sub_left_inj.mp (mul_left_cancel₀ ha hsum)).symm

private theorem ofRealHom_apply (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl

private def jackInnerForm {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => (jackPairing hδ p q).re)
    (fun p p' q => by
      have h : jackPairing hδ (p + p') q = jackPairing hδ p q + jackPairing hδ p' q := by
        unfold jackPairing
        simp_rw [circularPolynomialEvaluation, MvPolynomial.eval₂_add, star_add, add_mul, mul_add]
        exact integral_add (integrable_jackPairing hδ p q) (integrable_jackPairing hδ p' q)
      simpa only [Complex.add_re] using congrArg Complex.re h)
    (fun c p q => by
      have h : jackPairing hδ (c • p) q = (c : ℂ) * jackPairing hδ p q := by
        unfold jackPairing
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with θ
        simp only [MvPolynomial.smul_eq_C_mul, circularPolynomialEvaluation, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, star_mul, Complex.star_def, ofRealHom_apply, Complex.conj_ofReal]
        ring
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        smul_eq_mul] using congrArg Complex.re h)
    (fun p q q' => by
      have h : jackPairing hδ p (q + q') = jackPairing hδ p q + jackPairing hδ p q' := by
        unfold jackPairing
        simp_rw [circularPolynomialEvaluation, MvPolynomial.eval₂_add, mul_add]
        exact integral_add (integrable_jackPairing hδ p q) (integrable_jackPairing hδ p q')
      simpa only [Complex.add_re] using congrArg Complex.re h)
    (fun c p q => by
      have h : jackPairing hδ p (c • q) = (c : ℂ) * jackPairing hδ p q := by
        unfold jackPairing
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with θ
        simp only [MvPolynomial.smul_eq_C_mul, circularPolynomialEvaluation, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, ofRealHom_apply]
        ring
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        smul_eq_mul] using congrArg Complex.re h)

private theorem jackInnerForm_symm {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p q : MvPolynomial (Fin N) ℝ) : jackInnerForm hδ p q = jackInnerForm hδ q p := by
  have h : star (jackPairing hδ p q) = jackPairing hδ q p := by
    unfold jackPairing
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with θ
    simp [mul_comm]
  simpa only [LinearMap.mk₂_apply, jackInnerForm, Complex.star_def, Complex.conj_re]
    using congrArg Complex.re h

private theorem jackInnerForm_diag {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : MvPolynomial (Fin N) ℝ) :
    jackInnerForm hδ p p = ∫ θ, cbetaDensity (2 * δ) (by positivity) θ *
      ‖circularPolynomialEvaluation p θ‖ ^ 2 ∂torusMeasure N := by
  change (jackPairing hδ p p).re = _
  unfold jackPairing
  have h := (integral_re (𝕜 := ℂ) (integrable_jackPairing hδ p p))
  change (∫ θ, ((cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
    (star (circularPolynomialEvaluation p θ) * circularPolynomialEvaluation p θ)).re
      ∂torusMeasure N) =
        (∫ θ, (cbetaDensity (2 * δ) (by positivity) θ : ℂ) *
          (star (circularPolynomialEvaluation p θ) * circularPolynomialEvaluation p θ)
          ∂torusMeasure N).re at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with θ
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rfl

private theorem jackInnerForm_nonneg {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : MvPolynomial (Fin N) ℝ) : 0 ≤ jackInnerForm hδ p p := by
  rw [jackInnerForm_diag]
  exact integral_nonneg fun θ => mul_nonneg (cbetaDensity_nonneg (by positivity) θ) (sq_nonneg _)

private def jackEulerLinear {N : ℕ} (i : Fin N) :
    MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ where
  toFun := jackEuler i
  map_add' p q := by simp [jackEuler, map_add, mul_add]
  map_smul' c p := by simpa only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
    using jackEuler_C_mul i c p

private def jackDirichletForm {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ :=
  ∑ i : Fin N, (jackInnerForm hδ).compl₁₂ (jackEulerLinear i) (jackEulerLinear i)

private theorem jackDirichletForm_apply {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p q : MvPolynomial (Fin N) ℝ) :
    jackDirichletForm hδ p q = ∑ i : Fin N, jackInnerForm hδ (jackEuler i p) (jackEuler i q) := by
  simp only [jackDirichletForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  rfl

private theorem jackDirichletForm_symm {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p q : MvPolynomial (Fin N) ℝ) : jackDirichletForm hδ p q = jackDirichletForm hδ q p := by
  rw [jackDirichletForm_apply, jackDirichletForm_apply]
  exact sum_congr rfl (fun _ _ => jackInnerForm_symm hδ _ _)

private theorem jackDirichletForm_eigen {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (p : MvPolynomial (Fin N) ℝ) (top : Signature N) :
    jackDirichletForm hδ p (jackPolynomial δ hδ top) =
      jackCircularEigenvalue δ top * jackInnerForm hδ p (jackPolynomial δ hδ top) := by
  have h := congrArg Complex.re (jackPairing_operator hδ p (symmetricJackPolynomial δ hδ top))
  rw [circularJackOperator_jackPolynomial hδ] at h
  simp only [Complex.re_sum] at h
  rw [jackDirichletForm_apply]
  change (jackPairing hδ p (MvPolynomial.C (jackCircularEigenvalue δ top) * jackPolynomial δ hδ top)).re
    = ∑ i, (jackPairing hδ (jackEuler i p) (jackEuler i (jackPolynomial δ hδ top))).re at h
  rw [← MvPolynomial.smul_eq_C_mul] at h
  change jackInnerForm hδ p (jackCircularEigenvalue δ top • jackPolynomial δ hδ top) = _ at h
  rw [map_smul, smul_eq_mul] at h
  exact h.symm

private theorem jackEuler_psum {N k : ℕ} (hk : 0 < k) (i : Fin N) :
    jackEuler i (MvPolynomial.psum (Fin N) ℝ k) =
      MvPolynomial.C (k : ℝ) * (MvPolynomial.X i ^ k) := by
  unfold MvPolynomial.psum jackEuler
  rw [map_sum]
  rw [sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, map_natCast]
    calc
      _ = (k : MvPolynomial (Fin N) ℝ) * MvPolynomial.X i ^ (k - 1 + 1) := by
        rw [pow_succ']
        ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · intro j _ hji
    simp [MvPolynomial.pderiv_X_of_ne hji]
  · simp

private theorem jackDirichletForm_psum {N k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    jackDirichletForm hδ (MvPolynomial.psum (Fin N) ℝ k) (MvPolynomial.psum (Fin N) ℝ k) =
      (N : ℝ) * (k : ℝ) ^ 2 := by
  rw [jackDirichletForm_apply]
  simp_rw [jackInnerForm_diag, jackEuler_psum hk, circularPolynomialEvaluation,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    ofRealHom_apply, norm_mul, Complex.norm_real, Real.norm_natCast, norm_pow,
    norm_unitPoint, one_pow, mul_one, integral_mul_const]
  rw [integral_cbetaDensity N (beta := 2 * δ) (by positivity)]
  simp

private theorem jackInnerForm_psum {N k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    jackInnerForm hδ (MvPolynomial.psum (Fin N) ℝ k) (MvPolynomial.psum (Fin N) ℝ k) =
      ∫ θ, cbetaDensity (2 * δ) (by positivity) θ *
        ‖∑ i : Fin N, unitPoint (θ i) ^ k‖ ^ 2 ∂torusMeasure N := by
  rw [jackInnerForm_diag]
  simp only [circularPolynomialEvaluation, MvPolynomial.psum, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

private theorem finite_rayleigh_bound {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (B D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (hD : ∀ x y, D x y = D y x) (hPos : ∀ x, 0 ≤ B x x)
    (v : I → V) (spectrum : I → ℝ) (c : I → ℝ) (s : Finset I) (m : ℝ)
    (hSpectrum : ∀ i ∈ s, m ≤ spectrum i)
    (he : ∀ i ∈ s, ∀ j ∈ s, D (v i) (v j) = spectrum j * B (v i) (v j)) :
    let u := ∑ i ∈ s, c i • v i
    m * B u u ≤ D u u := by
  let w := fun i => Real.sqrt (spectrum i - m) * c i
  let u := ∑ i ∈ s, c i • v i
  let z := ∑ i ∈ s, w i • v i
  have horth (i j : I) (hi : i ∈ s) (hj : j ∈ s) (hne : spectrum i ≠ spectrum j) :
      B (v i) (v j) = 0 := by
    have h := (he i hi j hj).symm.trans ((hD _ _).trans (he j hj i hi))
    rw [← hB (v i) (v j)] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left hne.symm
  have hexpand (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : I → ℝ) :
      A (∑ i ∈ s, a i • v i) (∑ j ∈ s, a j • v j) =
        ∑ i ∈ s, ∑ j ∈ s, a i * (a j * A (v i) (v j)) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hsplit : B z z = D u u - m * B u u := by
    dsimp only [z, u]
    rw [hexpand B w, hexpand D c, hexpand B c]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [he i hi j hj]
    by_cases hij : spectrum i = spectrum j
    · dsimp only [w]
      rw [hij]
      have hsq := Real.sq_sqrt (sub_nonneg.mpr (hSpectrum j hj))
      calc
        _ = Real.sqrt (spectrum j - m) ^ 2 * (c i * (c j * B (v i) (v j))) := by ring
        _ = _ := by rw [hsq]; ring
    · rw [horth i j hi hj hij]
      ring
  simpa only [u] using sub_nonneg.mp (hsplit ▸ hPos z)

/-- The complex power sum under the actual finite CβE density has second
moment at most `4k/β` for `1 ≤ k ≤ N/2`. -/
theorem cbeta_powerSum_secondMoment_le {N k : ℕ} {β : ℝ} (hβ : 0 < β)
    (hk : 0 < k) (hNk : 2 * k ≤ N) :
    (∫ θ, cbetaDensity β hβ θ * ‖∑ i : Fin N, unitPoint (θ i) ^ k‖ ^ 2
      ∂torusMeasure N) ≤ 4 * (k : ℝ) / β := by
  let δ := β / 2
  have hδ : 0 < δ := by positivity
  let P := MvPolynomial.psum (Fin N) ℝ k
  let v (top : {top : Signature N // rowSum top.val = k}) := jackPolynomial δ hδ top.val
  have hp : P ∈ Submodule.span ℝ (Set.range v) := psum_mem_jackDegreeSpan hδ hk
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  change (∑ i ∈ c.support, c i • v i) = P at hc
  have hg := finite_rayleigh_bound (jackInnerForm hδ) (jackDirichletForm hδ)
    (jackInnerForm_symm hδ) (jackDirichletForm_symm hδ) (jackInnerForm_nonneg hδ)
    v (fun top => jackCircularEigenvalue δ top.val) c c.support (δ * N * k / 2)
    (fun top _ => jackCircularEigenvalue_lowDegree hδ.le hk hNk top.val top.property)
    (fun i _ j _ => jackDirichletForm_eigen hδ (v i) j.val)
  change (δ * N * k / 2) * jackInnerForm hδ (∑ i ∈ c.support, c i • v i)
    (∑ i ∈ c.support, c i • v i) ≤ jackDirichletForm hδ
    (∑ i ∈ c.support, c i • v i) (∑ i ∈ c.support, c i • v i) at hg
  rw [hc] at hg
  dsimp only [P] at hg
  rw [jackInnerForm_psum, jackDirichletForm_psum hδ hk] at hg
  have hβ' : 2 * δ = β := by dsimp [δ]; ring
  simp only [hβ'] at hg
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoef : 0 < δ * (N : ℝ) * k / 2 := by positivity
  calc
    _ ≤ (N : ℝ) * (k : ℝ) ^ 2 / (δ * (N : ℝ) * k / 2) := by
      apply (le_div_iff₀ hcoef).mpr
      rw [mul_comm _ (δ * (N : ℝ) * k / 2)]
      exact hg
    _ = _ := by dsimp only [δ]; field_simp; norm_num

/-- The finite labelled exponential sum on the circle in radians. -/
def circularMode {N : ℕ} (m : ℤ) (θ : Fin N → CircularAngle) : ℂ :=
  ∑ i, fourier m (θ i)

theorem continuous_circularMode {N : ℕ} (m : ℤ) :
    Continuous (circularMode (N := N) m) :=
  continuous_finsetSum _ (fun _ _ => (fourier m).continuous.comp (continuous_apply _))

theorem circularMode_rotate {N : ℕ} (m : ℤ) (t : CircularAngle)
    (θ : Fin N → CircularAngle) :
    circularMode m (rotateCircularAngles t θ) = fourier m t * circularMode m θ := by
  simp only [circularMode, rotateCircularAngles, fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul, mul_sum]

theorem circularMode_neg {N : ℕ} (m : ℤ) (θ : Fin N → CircularAngle) :
    circularMode (-m) θ = star (circularMode m θ) := by
  simp only [circularMode, fourier_neg, star_sum, Complex.star_def]

theorem integral_circularMode_inner_eq_zero {N : ℕ} (β : ℝ) {m l : ℤ}
    (hml : m ≠ l) :
    (∫ θ, star (circularMode m θ) * circularMode l θ ∂circularAngleLaw β N) = 0 := by
  let T : ℝ := 2 * Real.pi
  let t : CircularAngle := ((T / 2 / ((l - m : ℤ) : ℝ)) : ℝ)
  have hneg : fourier (l - m) t = -1 := by
    simpa only [t, T, zero_add, fourier_eval_zero] using
      (fourier_add_half_inv_index (sub_ne_zero.mpr hml.symm) Real.two_pi_pos (0 : CircularAngle))
  let f (θ : Fin N → CircularAngle) := star (circularMode m θ) * circularMode l θ
  have hf : Continuous f := (continuous_circularMode m).star.mul (continuous_circularMode l)
  have hrot : Continuous (rotateCircularAngles (N := N) t) :=
    by
      unfold rotateCircularAngles
      exact continuous_pi (fun i => (continuous_const : Continuous (fun _ : Fin N → CircularAngle => t)).add (continuous_apply i))
  have hrotate : ∫ θ, f (rotateCircularAngles t θ) ∂circularAngleLaw β N =
      ∫ θ, f θ ∂circularAngleLaw β N := by
    rw [← integral_map hrot.measurable.aemeasurable hf.aestronglyMeasurable,
      circularAngleLaw_rotation_invariant]
  have hfun (θ : Fin N → CircularAngle) :
      f (rotateCircularAngles t θ) = (-1 : ℂ) * f θ := by
    have hphase : star (fourier m t) * fourier l t = -1 := by
      rw [Complex.star_def, ← fourier_neg, ← fourier_add, neg_add_eq_sub, hneg]
    simp only [f, circularMode_rotate, star_mul]
    calc
      _ = (star (fourier m t) * fourier l t) *
          (star (circularMode m θ) * circularMode l θ) := by ring
      _ = _ := by rw [hphase]
  simp_rw [hfun, integral_const_mul] at hrotate
  change ∫ θ, f θ ∂circularAngleLaw β N = 0
  linear_combination -(1 / 2 : ℂ) * hrotate

/-- Exact diagonalization of the finite spectral statistic by common-rotation
invariance, without assumptions on distinct Fourier eigenvalues or on `β`. -/
theorem integral_sq_circularModes {N : ℕ} {β : ℝ} (hβ : 0 < β) (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ θ, ‖∑ m ∈ s, a m * circularMode m θ‖ ^ 2 ∂circularAngleLaw β N) =
      ∑ m ∈ s, ‖a m‖ ^ 2 * ∫ θ, ‖circularMode m θ‖ ^ 2 ∂circularAngleLaw β N := by
  let z (m : ℤ) (θ : Fin N → CircularAngle) := a m * circularMode m θ
  let μ := circularAngleLaw β N
  let : IsProbabilityMeasure μ := circularAngleLaw_probability hβ N
  have hcont (m : ℤ) : Continuous (z m) := (continuous_circularMode m).const_mul _
  have hint (m l : ℤ) :
      Integrable (fun θ => star (z m θ) * z l θ) μ :=
    ((hcont m).star.mul (hcont l)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero {m l : ℤ} (hml : m ≠ l) :
      (∫ θ, star (z m θ) * z l θ ∂μ) = 0 := by
    have heq (θ : Fin N → CircularAngle) :
        star (z m θ) * z l θ = (star (a m) * a l) * (star (circularMode m θ) * circularMode l θ) := by
      simp only [z, star_mul]
      ring
    simp_rw [heq, integral_const_mul]
    rw [integral_circularMode_inner_eq_zero β hml, mul_zero]
  have hstar (θ : Fin N → CircularAngle) :
      ((‖∑ m ∈ s, z m θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ l ∈ s, star (z m θ) * z l θ := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, sum_mul]
    simp_rw [mul_sum]
  have heq :
      (∫ θ, ((‖∑ m ∈ s, z m θ‖ ^ 2 : ℝ) : ℂ) ∂μ) =
        ∑ m ∈ s, (∫ θ, ((‖z m θ‖ ^ 2 : ℝ) : ℂ) ∂μ) := by
    simp_rw [hstar]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun l _ => hint m l))]
    apply sum_congr rfl
    intro m hm
    rw [integral_finsetSum _ (fun l _ => hint m l), sum_eq_single_of_mem m hm (fun l hl hne => hzero hne.symm)]
    apply integral_congr_ae
    exact Eventually.of_forall fun θ => by
      simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' (z m θ)
  simp only [integral_complex_ofReal, ← Complex.ofReal_sum] at heq
  apply Complex.ofReal_injective at heq
  simpa only [z, norm_mul, mul_pow, integral_const_mul] using heq

private theorem unitPoint_pow_eq_fourier (k : ℕ) (t : Angle) :
    unitPoint t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add, unitPoint]

/-- The low-mode bound on the existing labelled CβE law in radians. -/
theorem circularMode_nat_secondMoment_le {N k : ℕ} {β : ℝ} (hβ : 0 < β)
    (hk : 0 < k) (hNk : 2 * k ≤ N) :
    (∫ θ, ‖circularMode (k : ℤ) θ‖ ^ 2 ∂circularAngleLaw β N) ≤ 4 * (k : ℝ) / β := by
  let f (θ : Fin N → Angle) := ‖∑ i, unitPoint (θ i) ^ k‖ ^ 2
  have hF : Continuous f := (continuous_finsetSum Finset.univ (fun (i : Fin N) _ =>
    (continuous_unitPoint.comp (continuous_apply i)).pow k)).norm.pow 2
  have hE (θ : Fin N → CircularAngle) : ‖circularMode (k : ℤ) θ‖ ^ 2 = f (tupleToTurns θ) := by
    simp only [circularMode, f, tupleToTurns, unitPoint_pow_eq_fourier, fourier_angleToTurns]
  have hD : Measurable (fun θ : Fin N → Angle => ENNReal.ofReal (cbetaDensity β hβ θ)) :=
    (continuous_cbetaDensity hβ).measurable.ennreal_ofReal
  simp_rw [hE]
  rw [← integral_map (measurePreserving_tupleToTurns N).measurable.aemeasurable hF.aestronglyMeasurable,
    circularAngleLaw_map_tupleToTurns hβ,
    integral_withDensity_eq_integral_toReal_smul hD (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (cbetaDensity_nonneg hβ _), smul_eq_mul]
  exact cbeta_powerSum_secondMoment_le hβ hk hNk

/-- The same low-mode bound for either sign of the Fourier frequency. -/
theorem circularMode_secondMoment_le {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : ℤ) (hm : m ≠ 0) (hNm : 2 * m.natAbs ≤ N) :
    (∫ θ, ‖circularMode m θ‖ ^ 2 ∂circularAngleLaw β N) ≤ 4 * (m.natAbs : ℝ) / β := by
  cases m with
  | ofNat k =>
    exact circularMode_nat_secondMoment_le hβ (Nat.pos_of_ne_zero fun hk => hm (by simp [hk])) hNm
  | negSucc k =>
    have h : Int.negSucc k = -(k + 1 : ℕ) := rfl
    have hN : 2 * (k + 1) ≤ N := hNm
    simp only [h, circularMode_neg, norm_star, Int.natAbs_neg, Int.natAbs_natCast]
    exact circularMode_nat_secondMoment_le hβ (Nat.succ_pos k) hN

end

end SineBetaDLR

end
