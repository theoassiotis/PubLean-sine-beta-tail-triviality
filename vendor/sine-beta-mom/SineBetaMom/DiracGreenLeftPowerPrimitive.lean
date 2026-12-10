module

public import SineBetaMom.DiracGreenLeftPower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem abs_diracGreenVector_right_le_leftPower {P : DiracPath} {C a η t : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (ht : t ∈ Ioc (0 : ℝ) 1) (hLow : C⁻¹*t^(-a+η) ≤ P.y t)
    (hHigh : P.y t ≤ C*t^(-a-η)) (hX : |P.x t| ≤ C*t^(-a-η)) (i : Fin 2) :
    |diracGreenVector P true t i| ≤ Real.sqrt (((C+|P.endpoint|)^2+1)*(C/2)) * t^(-(a+3*η)/2) := by
  let M := ((C+|P.endpoint|)^2+1)*(C/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.1.le _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hM, ← Real.rpow_mul_natCast ht.1.le]
  norm_num only [Nat.cast_ofNat]
  rw [show -(a+3*η)/2*2 = -a-3*η by ring]
  exact diracGreenVector_right_sq_le_leftPower hC ha hη ht hLow hHigh hX i

private theorem abs_setIntegral_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} {f g : Ω → ℝ} (hf : IntegrableOn f S μ) (hg : Integrable g μ)
    (h : ∀ᵐ ω ∂μ.restrict S, |f ω| ≤ g ω) (hgn : ∀ ω, 0 ≤ g ω) :
    |∫ ω in S, f ω ∂μ| ≤ ∫ ω, g ω ∂μ := by
  calc
    _ ≤ ∫ ω in S, |f ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ.restrict S) f
    _ ≤ ∫ ω in S, g ω ∂μ := integral_mono_ae hf.abs hg.integrableOn h
    _ ≤ _ := setIntegral_le_integral hg (Eventually.of_forall hgn)

/-- The first Green primitive coordinate satisfies a power bound for every
vector in the unweighted Hilbert space. -/
theorem exists_diracGreenPrimitive_first_leftPower_bound {P : DiracPath} {C a η : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hPow : -1 < a-η) (hx : Measurable P.x) (hy : Measurable P.y)
    (hLow : ∀ t ∈ Ioo (0 : ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hHigh : ∀ t ∈ Ioo (0 : ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, |P.x t| ≤ C*t^(-a-η)) (f : DiracHilbertSpace) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      |diracGreenPrimitive P f t 0| ≤ D*t^(-(a+3*η)/2) := by
  let b := -(a+3*η)/2
  let K := Real.sqrt (((C+|P.endpoint|)^2+1)*(C/2))
  let S := ∫ p, |f p| ∂diracHilbertVolume
  let L := ∫ p, |diracGreenPairingFlat P false f p| ∂diracHilbertVolume
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hS : 0 ≤ S := integral_nonneg fun _ => abs_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hb : b ≤ 0 := by dsimp [b]; linarith
  have hf : Integrable (fun p => f p) diracHilbertVolume := (Lp.memLp f).integrable (by norm_num)
  have hLF : Integrable (diracGreenPairingFlat P false f) diracHilbertVolume :=
    integrable_realL2_product (memLp_diracGreenVector_left_of_leftPower hC hPow hx hy hLow) (Lp.memLp f)
  refine ⟨1+K*S+|P.endpoint| * L, by positivity, ?_⟩
  intro t ht
  have hPow₁ : 1 ≤ t^b := by
    rw [← Real.one_rpow b]
    exact Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le hb
  have hRF : IntegrableOn (diracGreenPairingFlat P true f) (Ioi t ×ˢ univ) diracHilbertVolume :=
    integrable_realL2_product (memLp_diracGreenVector_right_on_of_leftPower hC ha hη ht hx hy hLow hHigh hX)
      ((Lp.memLp f).mono_measure Measure.restrict_le_self)
  have hTime : ∀ᵐ p ∂diracHilbertVolume, p.1 ∈ Ioo (0 : ℝ) 1 := by
    have he : Ioo (0 : ℝ) 1 =ᵐ[diracTimeVolume] Ico (0 : ℝ) 1 :=
      (Ioo_ae_eq_Ico (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)
    exact (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae
      ((he.and ae_diracTimeVolume_mem).mono fun _ h => h.1.mpr h.2)
  have hCompare : ∀ᵐ p ∂diracHilbertVolume.restrict (Ioi t ×ˢ univ),
      |diracGreenPairingFlat P true f p| ≤ (K*t^b)*|f p| := by
    filter_upwards [hTime.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := diracHilbertVolume) (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hp'
    have hOne := abs_diracGreenVector_right_le_leftPower hC ha hη ⟨hp.1,hp.2.le⟩
      (hLow _ hp) (hHigh _ hp) (hX _ hp) p.2
    have hTwo : K*p.1^b ≤ K*t^b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht.1 hp'.1.le hb) hK
    rw [diracGreenPairingFlat, abs_mul]
    exact mul_le_mul_of_nonneg_right (hOne.trans hTwo) (abs_nonneg _)
  have hRBound : |∫ s in Ioi t, diracGreenPairing P true f s ∂diracTimeVolume| ≤ K*t^b*S := by
    rw [← integral_diracGreenPairing_of_flat P true f (Ioi t) hRF, ← integral_const_mul]
    exact abs_setIntegral_le_of_bound hRF (hf.abs.const_mul _) hCompare (fun _ => by positivity)
  have hLBound : |∫ s in Iic t, diracGreenPairing P false f s ∂diracTimeVolume| ≤ L := by
    rw [← integral_diracGreenPairing_of_flat P false f (Iic t) hLF.integrableOn]
    exact abs_setIntegral_le_of_bound hLF.integrableOn hLF.abs (Eventually.of_forall fun _ => le_rfl)
      (fun _ => abs_nonneg _)
  change |diracGreenPrimitive P f t 0| ≤ (1+K*S+|P.endpoint| * L)*t^b
  simp only [diracGreenPrimitive, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diracLeftBoundary,
    diracRightBoundary, Matrix.cons_val_zero, mul_one]
  calc
    _ ≤ |∫ s in Ioi t, diracGreenPairing P true f s ∂diracTimeVolume| +
        |P.endpoint| * |∫ s in Iic t, diracGreenPairing P false f s ∂diracTimeVolume| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_neg, mul_comm |P.endpoint|]
    _ ≤ K*t^b*S + |P.endpoint| * L := add_le_add hRBound (mul_le_mul_of_nonneg_left hLBound (abs_nonneg _))
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hPow₁ (mul_nonneg (abs_nonneg P.endpoint) hL)
      nlinarith [Real.rpow_nonneg ht.1.le b]

/-- The two endpoint power bounds force the mixed Wronskian term to vanish. -/
theorem tendsto_diracGreenPrimitive_mixed_of_leftPower {P : DiracPath} {C a η : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₄ : 4*η < 1) (hx : Measurable P.x) (hy : Measurable P.y)
    (hLow : ∀ t ∈ Ioo (0 : ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hHigh : ∀ t ∈ Ioo (0 : ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    {H : ℝ → Fin 2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ t ∈ Ioo (0 : ℝ) 1, |H t 1| ≤ M*t^(a+1-2*η)) (f : DiracHilbertSpace) :
    Tendsto (fun t => H t 1 * diracGreenPrimitive P f t 0) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  obtain ⟨D,hD,hF⟩ := exists_diracGreenPrimitive_first_leftPower_bound hC ha hη (by linarith) hx hy hLow hHigh hX f
  let e := (a+1-2*η) + (-(a+3*η)/2)
  have he : 0 < e := by dsimp [e]; linarith
  have hLim : Tendsto (fun t : ℝ => M*D*t^e) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hR : ContinuousWithinAt (fun t : ℝ => t^e) (Ioo 0 1) 0 :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).continuousWithinAt
    have h := hR.tendsto.const_mul (M*D)
    simpa only [Real.zero_rpow he.ne', mul_zero] using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hLim
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_mul]
  calc
    _ ≤ (M*t^(a+1-2*η))*(D*t^(-(a+3*η)/2)) := mul_le_mul (hH t ht) (hF t ht) (abs_nonneg _)
      (mul_nonneg hM (Real.rpow_nonneg ht.1.le _))
    _ = M*D*t^e := by rw [show e = _ from rfl, Real.rpow_add ht.1]; ring

end SineBetaMom

end
