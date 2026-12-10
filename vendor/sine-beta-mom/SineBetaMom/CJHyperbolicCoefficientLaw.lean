module

public import SineBetaMom.CJHyperbolicCoefficientJacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

theorem measurable_cjHyperbolicCoordinates : Measurable cjHyperbolicCoordinates := by
  unfold cjHyperbolicCoordinates cjAffineIncrement
  fun_prop

theorem measurable_cjHyperbolicInverse :
    Measurable (fun p : ℝ × ℝ => cjHyperbolicInverse p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm
    (1 - 2 / ((1 + p.1) * (1 + p.2 ^ 2)), -2 * p.2 / ((1 + p.1) * (1 + p.2 ^ 2))))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop)

theorem cjHyperbolicCoordinates_eq {z : ℂ} (hz : z.re < 1) :
    cjHyperbolicCoordinates z =
      ((1 - Complex.normSq z) / Complex.normSq (1 - z), -z.im / (1 - z.re)) := by
  have hx : 1 - z.re ≠ 0 := (sub_pos.mpr hz).ne'
  have hD : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [sq_pos_of_ne_zero hx]
  have hy : 1 + (cjAffineIncrement z).re =
      (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    simp [cjAffineIncrement, Complex.div_re, Complex.normSq_apply]
    field_simp
    ring
  have hd : 2 + (cjAffineIncrement z).re =
      2 * (1 - z.re) / Complex.normSq (1 - z) := by
    simp [cjAffineIncrement, Complex.div_re, Complex.normSq_apply]
    field_simp
    ring
  have hi : (cjAffineIncrement z).im = 2 * z.im / Complex.normSq (1 - z) := by
    simp [cjAffineIncrement, Complex.div_im, Complex.normSq_apply]
    field_simp
    ring
  rw [cjHyperbolicCoordinates, hy, hd, hi]
  congr 1
  field_simp [hx, hD.ne']

theorem cjHyperbolicCoordinates_pos {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (cjHyperbolicCoordinates z).1 := by
  have hx : z.re < 1 := Complex.re_le_norm z |>.trans_lt hz
  rw [cjHyperbolicCoordinates_eq hx]
  have hD : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx)]
  apply div_pos _ hD
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem cjHyperbolicInverse_coordinates {z : ℂ} (hz : ‖z‖ < 1) :
    cjHyperbolicInverse (cjHyperbolicCoordinates z).1 (cjHyperbolicCoordinates z).2 = z := by
  have hx : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  have hA : 1 - z.re ≠ 0 := (sub_pos.mpr hx).ne'
  have h2 : 2 - 2 * z.re ≠ 0 := by linarith
  rw [cjHyperbolicCoordinates_eq hx]
  apply Complex.ext <;> simp [cjHyperbolicInverse, Complex.normSq_apply]
  all_goals field_simp
  all_goals ring_nf
  all_goals field_simp
  all_goals ring

theorem image_cjHyperbolicInverse :
    (fun p : ℂ => cjHyperbolicInverse p.re p.im) '' {p : ℂ | 0 < p.re} =
      Metric.ball (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact cjHyperbolicInverse_mem_disk hp p.im
  · intro hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    refine ⟨Complex.measurableEquivRealProd.symm (cjHyperbolicCoordinates z),
      cjHyperbolicCoordinates_pos hz, ?_⟩
    exact cjHyperbolicInverse_coordinates hz

theorem injOn_cjHyperbolicInverse :
    InjOn (fun p : ℂ => cjHyperbolicInverse p.re p.im) {p : ℂ | 0 < p.re} := by
  intro p hp q hq he
  change 0 < p.re at hp
  change 0 < q.re at hq
  have h := congrArg cjHyperbolicCoordinates he
  rw [cjHyperbolicCoordinates_inverse p.re p.im (by positivity),
    cjHyperbolicCoordinates_inverse q.re q.im (by positivity)] at h
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Planar change of variables in the disk chart used in Fact 30. -/
theorem lintegral_disk_cjHyperbolicInverse (f : ℂ → ℝ≥0∞) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1, f z) =
      ∫⁻ p : ℂ in {p : ℂ | 0 < p.re},
        ENNReal.ofReal (cjHyperbolicJacobian p.re p.im) * f (cjHyperbolicInverse p.re p.im) := by
  rw [← image_cjHyperbolicInverse,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_lt continuous_const Complex.continuous_re).measurableSet
      (fun p hp => (hasFDerivAt_cjHyperbolicInverse (by
        have hp' : 0 < p.re := hp
        positivity)).hasFDerivWithinAt)
      injOn_cjHyperbolicInverse]
  apply setLIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  intro p hp
  dsimp only
  rw [abs_cjHyperbolicInverseDeriv_det hp p.im]

/-- Fact 30 in integral form: the two transformed coordinates have the literal
product of the beta-prime and Pearson-IV densities. -/
theorem lintegral_cjThetaLaw {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂cjThetaLaw a δ) =
      ∫⁻ p : ℝ × ℝ, f (cjHyperbolicInverse p.1 p.2)
        ∂(cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)).prod
          (cjPearsonLaw (a / 2 + δ + 1)) := by
  have hw : Measurable (fun z => ENNReal.ofReal (cjThetaDensity a δ z)) := by
    unfold cjThetaDensity
    fun_prop
  have hb : Measurable (fun y => ENNReal.ofReal
      (cjBetaPrimeDensity (a / 2) (a / 2 + 2 * δ + 1) y)) := by
    unfold cjBetaPrimeDensity
    fun_prop
  have hp : Measurable (fun t => ENNReal.ofReal (cjPearsonDensity (a / 2 + δ + 1) t)) := by
    unfold cjPearsonDensity
    fun_prop
  rw [cjThetaLaw, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_disk_cjHyperbolicInverse]
  have hpoint (z : ℂ) (hz : 0 < z.re) :
      ENNReal.ofReal (cjHyperbolicJacobian z.re z.im) *
        (ENNReal.ofReal (cjThetaDensity a δ (cjHyperbolicInverse z.re z.im)) *
          f (cjHyperbolicInverse z.re z.im)) =
      (ENNReal.ofReal (cjBetaPrimeDensity (a / 2) (a / 2 + 2 * δ + 1) z.re) *
        ENNReal.ofReal (cjPearsonDensity (a / 2 + δ + 1) z.im)) *
          f (cjHyperbolicInverse z.re z.im) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by unfold cjHyperbolicJacobian; positivity),
      mul_comm (cjHyperbolicJacobian z.re z.im),
      cjThetaDensity_inverse_mul_jacobian ha hδ hz]
    rw [ENNReal.ofReal_mul (by unfold cjBetaPrimeDensity; positivity)]
  simp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_re).measurableSet hpoint]
  let G (z : ℂ) :=
    (ENNReal.ofReal (cjBetaPrimeDensity (a / 2) (a / 2 + 2 * δ + 1) z.re) *
      ENNReal.ofReal (cjPearsonDensity (a / 2 + δ + 1) z.im)) *
        f (cjHyperbolicInverse z.re z.im)
  have hG : Measurable G := by
    apply Measurable.mul
    · exact (hb.comp Complex.measurable_re).mul (hp.comp Complex.measurable_im)
    · exact hf.comp (measurable_cjHyperbolicInverse.comp
        (Complex.measurable_re.prodMk Complex.measurable_im))
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | 0 < z.re} =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
  have h := (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage
    (s := {z : ℂ | 0 < z.re})
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet hG
  rw [hpre] at h
  change (∫⁻ z in {z : ℂ | 0 < z.re}, G z) = _
  rw [← h]
  rw [cjBetaPrimeLaw, cjPearsonLaw, prod_withDensity hb hp,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (cjBetaPrimeDensity (a / 2) (a / 2 + 2 * δ + 1) p.1) *
          ENNReal.ofReal (cjPearsonDensity (a / 2 + δ + 1) p.2)) from
        (hb.comp measurable_fst).mul (hp.comp measurable_snd))
      (show Measurable (fun p : ℝ × ℝ => f (cjHyperbolicInverse p.1 p.2)) from
        hf.comp measurable_cjHyperbolicInverse)]
  have hr : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hr]
  rfl

/-- The inverse chart pushes the independent source laws to Θ(a+1,δ). -/
theorem map_cjHyperbolicInverse {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    ((cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)).prod
      (cjPearsonLaw (a / 2 + δ + 1))).map (fun p => cjHyperbolicInverse p.1 p.2) =
        cjThetaLaw a δ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_cjHyperbolicInverse, lintegral_cjThetaLaw ha hδ hf]

/-- Fact 30's full joint-law identity in the open disk, at real δ≥0. -/
theorem map_cjHyperbolicCoordinates {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (cjThetaLaw a δ).map cjHyperbolicCoordinates =
      (cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)).prod
        (cjPearsonLaw (a / 2 + δ + 1)) := by
  let μ := cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)
  let ν := cjPearsonLaw (a / 2 + δ + 1)
  let : SFinite ν := by dsimp [ν, cjPearsonLaw]; infer_instance
  have hAc : μ ≪ volume.restrict (Ioi (0 : ℝ)) := withDensity_absolutelyContinuous _ _
  have hy : ∀ᵐ y ∂μ, 0 < y := hAc.ae_le (ae_restrict_mem measurableSet_Ioi)
  have hprod : ∀ᵐ p ∂μ.prod ν, 0 < p.1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).2
      (hy.mono fun y hy => Filter.Eventually.of_forall fun _ => hy)
  rw [← map_cjHyperbolicInverse ha hδ,
    Measure.map_map measurable_cjHyperbolicCoordinates measurable_cjHyperbolicInverse]
  have he : cjHyperbolicCoordinates ∘ (fun p : ℝ × ℝ => cjHyperbolicInverse p.1 p.2)
      =ᵐ[μ.prod ν] id := by
    filter_upwards [hprod] with p hp
    exact cjHyperbolicCoordinates_inverse p.1 p.2 (by positivity)
  rw [Measure.map_congr he, Measure.map_id]

end SineBetaMom

end
