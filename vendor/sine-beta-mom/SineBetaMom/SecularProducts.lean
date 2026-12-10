module

public import SineBetaMom.SecularCartwright
public import SineBetaMom.SpatialLimit
import SineBetaMom.MomentIdentity
import Mathlib.Topology.MetricSpace.Algebra

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The symmetric real-zero truncation of the genus-zero product. -/
noncomputable def symmetricRealZeroProduct (points : Set ℝ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ x ∈ symmetricTruncation points R, (1 - z / (x : ℂ))

/-- The canonical factors with a real exponential normalization. -/
noncomputable def normalizedGenusOneProduct (points : Set ℝ) (γ R : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z) *
    ∏ x ∈ symmetricTruncation points R, (1 - z / (x : ℂ)) * Complex.exp (z / (x : ℂ))

/-- The real-zero, simple-zero instance of Levin §V.4.4, Theorem 11.
This states the pointwise symmetric factorization used in Proposition 2.8. -/
def RealZeroCartwrightFactorization : Prop :=
  ∀ (f : ℂ → ℂ) (points : Set ℝ), IsCartwright f → f 0 ≠ 0 →
    (∀ x : ℝ, (f (x : ℂ)).im = 0) →
    (∀ R : ℝ, (points ∩ Icc (-R) R).Finite) →
    f ⁻¹' {0} = Complex.ofReal '' points →
    (∀ x ∈ points, deriv f (x : ℂ) ≠ 0) →
    ∃ (a b : ℝ) (p : ℂ → ℂ),
      (∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (p z))) ∧
      ∀ z, f z = (a : ℂ) * Complex.exp (Complex.I * (b : ℂ) * z) * p z

/-- The locally uniform canonical representation used after the Cartwright
factorization in the proof of Proposition 2.8. -/
def HasNormalizedGenusOneProduct (f : ℂ → ℂ) (points : Set ℝ) : Prop :=
  ∃ γ : ℝ, TendstoLocallyUniformly (normalizedGenusOneProduct points γ) f atTop

private theorem symmetricRealZeroProduct_real (points : Set ℝ) (R x : ℝ) :
    symmetricRealZeroProduct points R (x : ℂ) =
      ((∏ y ∈ symmetricTruncation points R, (1 - x / y) : ℝ) : ℂ) := by
  unfold symmetricRealZeroProduct
  push_cast
  rfl

private theorem symmetricRealZeroProduct_at_zero (points : Set ℝ) (R : ℝ) :
    symmetricRealZeroProduct points R 0 = 1 := by
  simp [symmetricRealZeroProduct]

private theorem nonzero_near_zero {f : ℂ → ℂ} (hf : Continuous f) (h₀ : f 0 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ ball (0 : ℂ) ε, f z ≠ 0 := by
  have hOpen : IsOpen (f ⁻¹' {w : ℂ | w ≠ 0}) := isOpen_ne.preimage hf
  exact Metric.mem_nhds_iff.mp (hOpen.mem_nhds (by simp [h₀]))

private theorem real_in_ball_of_lt {t ε : ℝ} (ht : 0 < t) (h : t < ε) :
    (t : ℂ) ∈ ball (0 : ℂ) ε := by
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact h

private theorem exp_pureImag_im (b t : ℝ) :
    (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))).im = Real.sin (b * t) := by
  rw [show Complex.I * (b : ℂ) * (t : ℂ) = ((b * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    Complex.ofReal_re]

/-- The constant and phase in the real Cartwright factorization are fixed
by the value at zero and reality on a zero-free real neighbourhood. -/
theorem pointwise_symmetricRealZeroProduct_of_factorization (hLevin : RealZeroCartwrightFactorization)
    {f : ℂ → ℂ} {points : Set ℝ} (hf : IsCartwright f) (h₀ : f 0 = 1)
    (hReal : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : f ⁻¹' {0} = Complex.ofReal '' points) (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) :
    ∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (f z)) := by
  obtain ⟨a, b, p, hProd, hFact⟩ := hLevin f points hf (by simp [h₀]) hReal hLocal hZeros hSimple
  have hP0 : p 0 = 1 := by
    refine tendsto_nhds_unique (hProd 0) ?_
    simpa only [symmetricRealZeroProduct_at_zero] using (tendsto_const_nhds (f := atTop) (x := (1 : ℂ)))
  have ha : (a : ℂ) = 1 := by simpa [hP0, h₀] using (hFact 0).symm
  have hF (z : ℂ) : f z = Complex.exp (Complex.I * (b : ℂ) * z) * p z := by
    simpa only [ha, one_mul] using hFact z
  have hPReal (x : ℝ) : (p (x : ℂ)).im = 0 := by
    have hconv := (Complex.continuous_im.tendsto (p (x : ℂ))).comp (hProd (x : ℂ))
    refine tendsto_nhds_unique hconv (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun R => by
      change 0 = (symmetricRealZeroProduct points R (x : ℂ)).im
      rw [symmetricRealZeroProduct_real, Complex.ofReal_im]
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨ε, hε, he⟩ := nonzero_near_zero hf.1.continuous h₀
    let t := min (ε / 2) (Real.pi / (2 * |b|))
    have ht : 0 < t := lt_min (half_pos hε) (div_pos Real.pi_pos (by positivity))
    have hte : t < ε := (min_le_left ..).trans_lt (half_lt_self hε)
    have hfn : f (t : ℂ) ≠ 0 := he _ (real_in_ball_of_lt ht hte)
    have hp : (p (t : ℂ)).re ≠ 0 := by
      intro hpre
      have hp₀ : p (t : ℂ) = 0 := Complex.ext (by simpa using hpre) (by simpa using hPReal t)
      apply hfn
      rw [hF, hp₀, mul_zero]
    have hIm := congrArg Complex.im (hF (t : ℂ))
    rw [hReal, Complex.mul_im, hPReal, mul_zero, zero_add, exp_pureImag_im] at hIm
    have hSin : Real.sin (b * t) = 0 := (mul_eq_zero.mp hIm.symm).resolve_right hp
    have hSinAbs : Real.sin |b * t| = 0 := by
      rcases le_or_gt 0 (b * t) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, hSin, neg_zero]
    have hBound : |b * t| < Real.pi := by
      rw [abs_mul, abs_of_pos ht]
      have h := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) (Real.pi / (2 * |b|))) (abs_nonneg b)
      have heq : |b| * (Real.pi / (2 * |b|)) = Real.pi / 2 := by
        field_simp [abs_ne_zero.mpr hb]
      rw [heq] at h
      exact h.trans_lt (half_lt_self Real.pi_pos)
    exact (Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (mul_ne_zero hb ht.ne')) hBound).ne' hSinAbs
  intro z
  have hp_eq : f z = p z := by simpa [hb] using hF z
  rw [hp_eq]
  exact hProd z

private theorem normalizedGenusOneProduct_eq_exp_mul
    (points : Set ℝ) (γ R : ℝ) (z : ℂ) :
    normalizedGenusOneProduct points γ R z =
      Complex.exp (z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ)) *
        symmetricRealZeroProduct points R z := by
  have hSum : (∑ x ∈ symmetricTruncation points R, z / (x : ℂ)) =
      z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [normalizedGenusOneProduct, Finset.prod_mul_distrib, ← Complex.exp_sum, hSum,
    symmetricRealZeroProduct, mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

private theorem reciprocalSum_tendsto_of_products {f : ℂ → ℂ} {points : Set ℝ} {γ : ℝ}
    (hf : Continuous f) (h₀ : f 0 = 1)
    (hSymmetric : ∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (f z)))
    (hCanonical : TendstoLocallyUniformly (normalizedGenusOneProduct points γ) f atTop) :
    Tendsto (fun R : ℝ => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop (𝓝 γ) := by
  obtain ⟨ε, hε, he⟩ := nonzero_near_zero hf h₀
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hfn : f (t : ℂ) ≠ 0 := he _ (real_in_ball_of_lt ht (half_lt_self hε))
  have hDiv : Tendsto (fun R : ℝ => normalizedGenusOneProduct points γ R (t : ℂ) /
      symmetricRealZeroProduct points R (t : ℂ)) atTop (𝓝 1) := by
    rw [← div_self hfn]
    exact (hCanonical.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ (t : ℂ))).div
      (hSymmetric (t : ℂ)) hfn
  have hExp : Tendsto (fun R : ℝ => Complex.exp ((t : ℂ) *
      ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ))) atTop (𝓝 1) := by
    apply hDiv.congr'
    filter_upwards [(hSymmetric (t : ℂ)).eventually (isOpen_ne.mem_nhds hfn)] with R hR
    exact (congrArg (fun w => w / symmetricRealZeroProduct points R (t : ℂ))
      (normalizedGenusOneProduct_eq_exp_mul points γ R (t : ℂ))).trans (mul_div_cancel_right₀ _ hR)
  have hRe := (Complex.continuous_re.tendsto (1 : ℂ)).comp hExp
  have hExpReal : Tendsto (fun R : ℝ => Real.exp (t *
      ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ))) atTop (𝓝 1) := by
    rw [show (fun R : ℝ => Real.exp (t * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ))) =
        Complex.re ∘ (fun R : ℝ => Complex.exp ((t : ℂ) *
          ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ))) by
      funext R
      simp only [Function.comp_apply, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]]
    exact hRe
  have hLog := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hExpReal
  have hLinear : Tendsto (fun R : ℝ => t * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ))
      atTop (𝓝 0) := by
    rw [show (fun R : ℝ => t * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ)) =
        Real.log ∘ (fun R : ℝ => Real.exp (t * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ))) by
      funext R
      simp only [Function.comp_apply, Real.log_exp]]
    simpa only [Real.log_one] using hLog
  have hSub : Tendsto (fun R : ℝ => (∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ)
      atTop (𝓝 0) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, mul_zero] using hLinear.const_mul t⁻¹
  simpa only [sub_add_cancel, zero_add] using hSub.add_const γ

private theorem tendstoLocallyUniformly_exp_linear {c : ℝ → ℂ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun R : ℝ => fun z : ℂ => Complex.exp (z * c R))
      (fun _ : ℂ => (1 : ℂ)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hε' : {w : ℂ | dist (Complex.exp w) (Complex.exp 0) < ε} ∈ 𝓝 (0 : ℂ) :=
    Metric.tendsto_nhds.mp (Complex.continuous_exp.tendsto (0 : ℂ)) ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hε'
  filter_upwards [Metric.tendsto_nhds.mp hc (δ / L) (div_pos hδ hL)] with R hR z hz
  have hball : z * c R ∈ ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right, norm_mul]
    rw [dist_zero_right] at hR
    exact (mul_le_mul_of_nonneg_right ((hM z hz).trans (le_max_right _ _)) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hR hL).trans_eq (by field_simp))
  have hz' : dist (Complex.exp (z * c R)) (Complex.exp 0) < ε := hδ' hball
  simpa only [Complex.exp_zero, dist_comm] using hz'

/-- Comparing the genus-zero and genus-one representations gives convergence of
the symmetric reciprocal sum and compact-uniform convergence of the raw product. -/
theorem symmetricRealZeroProduct_locallyUniform_of_factorizations
    (hLevin : RealZeroCartwrightFactorization) {f : ℂ → ℂ} {points : Set ℝ}
    (hf : IsCartwright f) (h₀ : f 0 = 1) (hReal : ∀ x : ℝ, (f (x : ℂ)).im = 0)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0) (hGenus : HasNormalizedGenusOneProduct f points) :
    ∃ γ : ℝ, Tendsto (fun R : ℝ => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop (𝓝 γ) ∧
      TendstoLocallyUniformly (symmetricRealZeroProduct points) f atTop := by
  obtain ⟨γ, hCanonical⟩ := hGenus
  have hPointwise := pointwise_symmetricRealZeroProduct_of_factorization hLevin hf h₀ hReal hLocal
    hZeros hSimple
  have hSum := reciprocalSum_tendsto_of_products hf.1.continuous h₀ hPointwise hCanonical
  refine ⟨γ, hSum, ?_⟩
  let c := fun R : ℝ => ((γ - (∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) : ℝ) : ℂ)
  have hc : Tendsto c atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
      (show Tendsto (fun R : ℝ => γ - (∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ)) atTop (𝓝 0) by
        simpa only [sub_self] using (tendsto_const_nhds (x := γ)).sub hSum)
    rw [show c = Complex.ofReal ∘
      (fun R : ℝ => γ - (∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ)) by rfl]
    simpa only [Complex.ofReal_zero] using h
  have h := (tendstoLocallyUniformly_exp_linear hc).mul₀ hCanonical continuous_const hf.1.continuous
  have hFamilies :
      (fun R : ℝ => fun z : ℂ => Complex.exp (z * c R)) * normalizedGenusOneProduct points γ =
        symmetricRealZeroProduct points := by
    funext R z
    change Complex.exp (z * c R) * normalizedGenusOneProduct points γ R z = _
    rw [normalizedGenusOneProduct_eq_exp_mul, ← mul_assoc, ← Complex.exp_add]
    have heq : z * c R + z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ) = 0 := by
      simp only [c, Complex.ofReal_sub]
      ring
    rw [heq, Complex.exp_zero, one_mul]
  have hLimit : (fun _ : ℂ => (1 : ℂ)) * f = f := by
    funext z
    exact one_mul (f z)
  simpa only [hFamilies, hLimit] using h

private theorem conj_q_unitPoint_factor (u a : ℝ) :
    starRingEnd ℂ ((unitPoint u - unitPoint a) / (1 - unitPoint a)) =
      (unitPoint u)⁻¹ * ((unitPoint u - unitPoint a) / (1 - unitPoint a)) := by
  by_cases ha : unitPoint a = 1
  · simp [ha]
  have hu₀ : unitPoint u ≠ 0 := Complex.exp_ne_zero _
  have ha₀ : unitPoint a ≠ 0 := Complex.exp_ne_zero _
  have hd : 1 - unitPoint a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hd' : 1 - (unitPoint a)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    exact fun h => ha (inv_eq_one.mp h)
  rw [map_div₀, map_sub, map_sub, map_one, ← Complex.inv_eq_conj (norm_unitPoint u),
    ← Complex.inv_eq_conj (norm_unitPoint a)]
  field_simp
  ring

private theorem conj_q_unitPoint {N : ℕ} (θ : Angles N) (u : ℝ) :
    starRingEnd ℂ (q θ (unitPoint u)) = ((unitPoint u)⁻¹) ^ N * q θ (unitPoint u) := by
  rw [q, map_prod]
  simp_rw [conj_q_unitPoint_factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The centring exponent makes the finite secular polynomial real on the real axis. -/
theorem centredQ_im_ofReal {N : ℕ} (hN : 0 < N) (θ : Angles N) (x : ℝ) :
    (centredQ θ (x : ℂ)).im = 0 := by
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hw : Complex.exp (Complex.I * (x : ℂ) / (N : ℂ)) = unitPoint (x / N) := by
    rw [unitPoint, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc]
  have hPower : ((unitPoint (x / N))⁻¹) ^ N = Complex.exp (-Complex.I * (x : ℂ)) := by
    rw [← hw, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    field_simp
  have hConj : starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ) / 2)) =
      Complex.exp (Complex.I * (x : ℂ) / 2) := by
    rw [← Complex.exp_conj, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    simp only [neg_neg, map_ofNat]
  apply Complex.conj_eq_iff_im.mp
  rw [centredQ, scaledQ, hw, map_mul, conj_q_unitPoint, hPower, hConj, mul_right_comm,
    ← Complex.exp_add, mul_comm _ (q θ _)]
  congr 2
  ring

/-- Exact normalization at zero follows from the finite Jacobi laws and compact-uniform convergence. -/
theorem secular_at_zero_ae {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) : ∀ᵐ ω ∂P.law, ξ ω 0 = 1 := by
  have hA (n : ℕ) : ∀ᵐ ω ∂P.law, characteristic (C.angles (n + 1) ω) 1 ≠ 0 :=
    (C.finiteLaw (n + 1) (Nat.succ_pos _)).quasiMeasurePreserving.ae
      ((jacobiLaw_ac β δ (n + 1)).ae_le (characteristic_one_ne_zero_ae (n + 1)))
  filter_upwards [C.locallyUniform, ae_all_iff.mpr hA] with ω hlim hgood
  have h := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (0 : ℂ))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : characteristic (C.angles n ω) 1 ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hgood m
  change (1 : ℂ) = centredQ (C.angles n ω) 0
  simp [centredQ, scaledQ, q_eq_characteristic_div hn', hn']

/-- The finite centring reality passes to the compact-uniform secular limit simultaneously in x. -/
theorem secular_real_ae {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) : ∀ᵐ ω ∂P.law, ∀ x : ℝ, (ξ ω (x : ℂ)).im = 0 := by
  filter_upwards [C.locallyUniform] with ω hlim x
  have h := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (centredQ_im_ofReal hn (C.angles n ω) x).symm

/-- Proposition 2.8 on the Li–Valkó reference space. The two extra secular
properties are the simplicity and canonical product supplied by the operator limit. -/
theorem isZeta_of_secularCoupling {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hP : IsPhaseModel P β δ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hLevin : RealZeroCartwrightFactorization)
    (hSimple : ∀ᵐ ω ∂P.law, ∀ x ∈ phasePoints P ω, deriv (ξ ω) (x : ℂ) ≠ 0)
    (hGenus : ∀ᵐ ω ∂P.law, HasNormalizedGenusOneProduct (ξ ω) (phasePoints P ω)) : IsZeta P ξ := by
  refine ⟨C.jointlyMeasurable, ?_⟩
  have hCart := proposition2_10_of_coupling C hP hsharp hβ hδ
  rcases hP with ⟨_, _, _, _, _, _, _, hLocal⟩
  filter_upwards [hCart, C.zeros, secular_at_zero_ae C, secular_real_ae C, hLocal, hSimple, hGenus]
    with ω hCartω hzω h₀ω hrω hLω hSω hGω
  have hNoZero : 0 ∉ phasePoints P ω := by
    intro h
    have hm : (0 : ℂ) ∈ Complex.ofReal '' phasePoints P ω := ⟨0, h, Complex.ofReal_zero⟩
    rw [← hzω] at hm
    exact one_ne_zero (h₀ω.symm.trans hm)
  obtain ⟨γ, hReciprocal, hUniform⟩ := symmetricRealZeroProduct_locallyUniform_of_factorizations
    hLevin hCartω h₀ω hrω hLω.2 hzω hSω hGω
  exact ⟨hNoZero, hCartω.1, hUniform⟩

/-- The reference-space coupling of Proposition 2.7 upgrades after
identifying its limiting secular function as the symmetric zeta product. -/
theorem referenceIsZeta_and_coupling_of_secularCoupling
    {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (C : JacobiSecularCoupling β δ P ξ) (hP : IsPhaseModel P β δ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hδ : 0 < δ) (hLevin : RealZeroCartwrightFactorization)
    (hSimple : ∀ᵐ ω ∂P.law, ∀ x ∈ phasePoints P ω, deriv (ξ ω) (x : ℂ) ≠ 0)
    (hGenus : ∀ᵐ ω ∂P.law, HasNormalizedGenusOneProduct (ξ ω) (phasePoints P ω)) :
    IsZeta P ξ ∧ Nonempty (JacobiZetaCoupling β δ P ξ) := by
  refine ⟨isZeta_of_secularCoupling C hP hsharp hβ hδ hLevin hSimple hGenus, ?_⟩
  exact ⟨{
    Sample := P.Sample
    space := P.space
    law := P.law
    phaseSample := id
    phaseLaw := MeasurePreserving.id P.law
    angles := C.angles
    finiteLaw := C.finiteLaw
    locallyUniform := C.locallyUniform }⟩

end SineBetaMom

end
