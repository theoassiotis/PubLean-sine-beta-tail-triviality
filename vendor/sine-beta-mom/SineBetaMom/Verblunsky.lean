module

public import SineBetaMom.Szego
public import SineBetaMom.CircleRotation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- Uniform probability in the radian chart. -/
noncomputable def uniformAngle : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • angleVolume

instance : IsProbabilityMeasure uniformAngle where
  measure_univ := by
    have hMass : angleVolume univ = ENNReal.ofReal (2 * Real.pi) := by
      rw [angleVolume, Measure.restrict_apply_univ, angleInterval, Real.volume_Ico]
      ring_nf
    rw [uniformAngle, Measure.smul_apply, smul_eq_mul, hMass,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

private theorem measurePreserving_rotateUniformAngle (a : ℝ) :
    MeasurePreserving (rotateAngle a) uniformAngle uniformAngle :=
  (measurePreserving_rotateAngle a).smul_measure _

/-- Haar probability on the unit circle, represented as a complex-valued law. -/
noncomputable def uniformUnitPoint : Measure ℂ := uniformAngle.map unitPoint

instance : IsProbabilityMeasure uniformUnitPoint :=
  (Measure.isProbabilityMeasure_map_iff continuous_unitPoint.measurable.aemeasurable).2 inferInstance

/-- The terminal law is invariant under deterministic rotations on the unit circle. -/
theorem measurePreserving_uniformUnitPoint_mul {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun w => w*u) uniformUnitPoint uniformUnitPoint := by
  have hU : unitPoint u.arg = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hM : Measurable (fun w : ℂ => w*u) := measurable_id.mul_const _
  refine ⟨hM, ?_⟩
  unfold uniformUnitPoint
  rw [Measure.map_map hM continuous_unitPoint.measurable]
  have h : ((fun w : ℂ => w*u) ∘ unitPoint) = unitPoint ∘ rotateAngle u.arg := by
    funext t
    simp only [Function.comp_apply, unitPoint_rotateAngle, unitPoint_add, hU]
  rw [h, ← Measure.map_map continuous_unitPoint.measurable (measurePreserving_rotateAngle _).measurable,
    (measurePreserving_rotateUniformAngle _).map_eq]

/-- The isotropic coefficient law in Section 3. Its squared radius has the
beta distribution of parameters `1` and `β(j+1)/2`. -/
noncomputable def verblunskyLaw (β : ℝ) (j : ℕ) : Measure ℂ :=
  ((betaMeasure 1 (β * ((j : ℝ) + 1) / 2)).prod uniformAngle).map
    (fun p : ℝ × ℝ => (Real.sqrt p.1 : ℂ) * unitPoint p.2)

private theorem measurable_radialUnitPoint :
    Measurable (fun p : ℝ × ℝ => (Real.sqrt p.1 : ℂ) * unitPoint p.2) :=
  ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp measurable_fst).mul
    (continuous_unitPoint.measurable.comp measurable_snd)

theorem verblunskyLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    IsProbabilityMeasure (verblunskyLaw β j) := by
  let := isProbabilityMeasureBeta (α := 1) (β := β * ((j : ℝ) + 1) / 2)
    zero_lt_one (by positivity)
  unfold verblunskyLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_radialUnitPoint.aemeasurable).2 inferInstance

theorem ae_betaMeasure_mem_Ioo (a b : ℝ) :
    ∀ᵐ x ∂betaMeasure a b, 0 < x ∧ x < 1 := by
  rw [betaMeasure, ae_withDensity_iff (show Measurable (betaPDF a b) from
    (measurable_betaPDFReal a b).ennreal_ofReal)]
  exact ae_of_all _ (fun x hx => by
    by_contra hh
    exact hx (by simp [betaPDF, betaPDFReal, hh]))

theorem ae_verblunskyLaw_norm_lt_one (β : ℝ) (j : ℕ) :
    ∀ᵐ z ∂verblunskyLaw β j, ‖z‖ < 1 := by
  rw [verblunskyLaw, ae_map_iff measurable_radialUnitPoint.aemeasurable
    (measurableSet_lt continuous_norm.measurable measurable_const)]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt
    (continuous_norm.measurable.comp measurable_radialUnitPoint) measurable_const)).2 ?_
  filter_upwards [ae_betaMeasure_mem_Ioo 1 (β * ((j : ℝ) + 1) / 2)] with x hx
  exact ae_of_all _ fun y => by
    change ‖(Real.sqrt x : ℂ) * unitPoint y‖ < 1
    rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx.1.le hx.2

theorem verblunskyLaw_hasLaw_norm_sq (β : ℝ) (j : ℕ) :
    HasLaw (fun z : ℂ => ‖z‖^2) (betaMeasure 1 (β * ((j : ℝ) + 1) / 2))
      (verblunskyLaw β j) where
  aemeasurable := (continuous_norm.pow 2).measurable.aemeasurable
  map_eq := by
    let a := β * ((j : ℝ) + 1) / 2
    let μ := (betaMeasure 1 a).prod uniformAngle
    let f (p : ℝ × ℝ) := (Real.sqrt p.1 : ℂ) * unitPoint p.2
    have hm : Measurable (fun z : ℂ => ‖z‖^2) := (continuous_norm.pow 2).measurable
    change (μ.map f).map (fun z => ‖z‖^2) = betaMeasure 1 a
    rw [Measure.map_map hm measurable_radialUnitPoint]
    have hEq : ((fun z : ℂ => ‖z‖^2) ∘ f) =ᵐ[μ] Prod.fst := by
      have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} :=
        measurable_fst measurableSet_Ioo
      have hSupp : ∀ᵐ p ∂μ, 0 < p.1 ∧ p.1 < 1 :=
        (Measure.ae_prod_iff_ae_ae hs).2 ((ae_betaMeasure_mem_Ioo 1 a).mono
          (fun _ h => ae_of_all _ fun _ => h))
      filter_upwards [hSupp] with p hp
      change ‖(Real.sqrt p.1 : ℂ) * unitPoint p.2‖ ^ 2 = p.1
      rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp.1.le]
    rw [Measure.map_congr hEq]
    exact (measurePreserving_fst (μ := betaMeasure 1 a) (ν := uniformAngle)).map_eq

/-- The coefficient law is invariant under deterministic rotation. -/
theorem verblunskyLaw_map_mul_unitPoint (β : ℝ) (hβ : 0 < β) (j : ℕ) (θ : ℝ) :
    (verblunskyLaw β j).map (fun z => z * unitPoint θ) = verblunskyLaw β j := by
  let μ := (betaMeasure 1 (β * ((j : ℝ) + 1) / 2)).prod uniformAngle
  let f (p : ℝ × ℝ) := (Real.sqrt p.1 : ℂ) * unitPoint p.2
  let g (p : ℝ × ℝ) := (p.1, rotateAngle θ p.2)
  let := isProbabilityMeasureBeta (α := 1) (β := β * ((j : ℝ) + 1) / 2)
    zero_lt_one (by positivity)
  have hg : MeasurePreserving g μ μ :=
    (MeasurePreserving.id _).prod (measurePreserving_rotateUniformAngle θ)
  have hf : Measurable f := measurable_radialUnitPoint
  have hm : Measurable (fun z : ℂ => z * unitPoint θ) := measurable_id.mul_const _
  change (μ.map f).map (fun z => z * unitPoint θ) = μ.map f
  calc
    _ = μ.map ((fun z => z * unitPoint θ) ∘ f) := Measure.map_map hm hf
    _ = μ.map (f ∘ g) := by
      congr 1
      funext p
      simp [f, g, unitPoint_rotateAngle, unitPoint_add, mul_assoc]
    _ = (μ.map g).map f := (Measure.map_map hf hg.measurable).symm
    _ = μ.map f := congrArg (Measure.map f) hg.map_eq

/-- Canonical probability law of the independent Verblunsky coefficients. -/
noncomputable def verblunskySequence (β : ℝ) (hβ : 0 < β) : Measure (ℕ → ℂ) :=
  letI (j : ℕ) := verblunskyLaw_isProbabilityMeasure hβ j
  Measure.infinitePi (verblunskyLaw β)

instance (β : ℝ) (hβ : 0 < β) : IsProbabilityMeasure (verblunskySequence β hβ) := by
  let (j : ℕ) := verblunskyLaw_isProbabilityMeasure hβ j
  unfold verblunskySequence
  infer_instance

theorem verblunskySequence_hasLaw_eval (β : ℝ) (hβ : 0 < β) (j : ℕ) :
    HasLaw (fun α : ℕ → ℂ => α j) (verblunskyLaw β j) (verblunskySequence β hβ) := by
  let (k : ℕ) := verblunskyLaw_isProbabilityMeasure hβ k
  exact (measurePreserving_eval_infinitePi _ j).hasLaw

theorem verblunskySequence_iIndepFun (β : ℝ) (hβ : 0 < β) :
    iIndepFun (fun j (α : ℕ → ℂ) => α j) (verblunskySequence β hβ) := by
  let (j : ℕ) := verblunskyLaw_isProbabilityMeasure hβ j
  exact iIndepFun_infinitePi (fun _ => measurable_id)

theorem ae_verblunskySequence_norm_lt_one (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ α ∂verblunskySequence β hβ, ∀ j, ‖α j‖ < 1 := by
  refine ae_all_iff.mpr fun j => ?_
  exact ((verblunskySequence_hasLaw_eval β hβ j).ae_iff
    (measurableSet_setOfPred.mp (measurableSet_lt continuous_norm.measurable measurable_const))).2
      (ae_verblunskyLaw_norm_lt_one β j)

/-- The terminal coefficient has independent uniform angle and modulus one. -/
noncomputable def szegoLaw (β : ℝ) (hβ : 0 < β) : Measure ((ℕ → ℂ) × ℂ) :=
  (verblunskySequence β hβ).prod uniformUnitPoint

instance (β : ℝ) (hβ : 0 < β) : IsProbabilityMeasure (szegoLaw β hβ) := by
  unfold szegoLaw
  infer_instance

theorem ae_szegoLaw_terminal_norm (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ s ∂szegoLaw β hβ, ‖s.2‖ = 1 := by
  have he : MeasurableSet {z : ℂ | ‖z‖ = 1} :=
    measurableSet_eq_fun continuous_norm.measurable measurable_const
  have hu : ∀ᵐ z ∂uniformUnitPoint, ‖z‖ = 1 :=
    (ae_map_iff continuous_unitPoint.measurable.aemeasurable he).2
      (ae_of_all _ norm_unitPoint)
  exact (Measure.ae_prod_iff_ae_ae (measurable_snd he)).2 (ae_of_all _ fun _ => hu)

end SineBetaMom

end
