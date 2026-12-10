module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.RadonNikodym

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The entropy identity in (60) for an exponential tilt of a probability. -/
theorem klDiv_tilted_eq (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → ℝ)
    (hExp : Integrable (fun x => Real.exp (φ x)) ν)
    (hK : Integrable φ (ν.tilted φ)) :
    klDiv (ν.tilted φ) ν =
      ENNReal.ofReal ((∫ x, φ x ∂(ν.tilted φ)) - Real.log (∫ x, Real.exp (φ x) ∂ν)) := by
  let _ := isProbabilityMeasure_tilted hExp
  have hAC := tilted_absolutelyContinuous ν φ
  have hLLR : llr (ν.tilted φ) ν =ᵐ[ν.tilted φ] fun x =>
      φ x - Real.log (∫ y, Real.exp (φ y) ∂ν) :=
    hAC.ae_le (log_rnDeriv_tilted_left_self hExp)
  have hC : Integrable (fun _ : α => Real.log (∫ x, Real.exp (φ x) ∂ν)) (ν.tilted φ) :=
    integrable_const _
  have hInt : Integrable (llr (ν.tilted φ) ν) (ν.tilted φ) :=
    (hK.sub hC).congr hLLR.symm
  rw [klDiv_of_ac_of_integrable hAC hInt, integral_congr_ae hLLR, integral_sub hK hC]
  simp

/-- Taking the expectation of the supporting line to the exponential
at the mean proves the needed Jensen inequality. -/
theorem exp_integral_le_of_integrable (ν : Measure α) [IsProbabilityMeasure ν]
    (φ : α → ℝ) (hφ : Integrable φ ν)
    (hExp : Integrable (fun x => Real.exp (φ x)) ν) :
    Real.exp (∫ x, φ x ∂ν) ≤ ∫ x, Real.exp (φ x) ∂ν := by
  let m := ∫ x, φ x ∂ν
  have hLin : Integrable (fun x => Real.exp m * (1 + (φ x - m))) ν :=
    ((integrable_const (1 : ℝ)).add (hφ.sub (integrable_const m))).const_mul _
  have hLine (x : α) : Real.exp m * (1 + (φ x - m)) ≤ Real.exp (φ x) := by
    calc
      _ ≤ Real.exp m * Real.exp (φ x - m) := mul_le_mul_of_nonneg_left
        (by simpa [add_comm] using Real.add_one_le_exp (φ x - m)) (Real.exp_nonneg m)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hMean : (∫ x, Real.exp m * (1 + (φ x - m)) ∂ν) = Real.exp m := by
    have hSub : Integrable (fun x : α => φ x - m) ν := hφ.sub (integrable_const m)
    have hAdd := integral_add (integrable_const (1 : ℝ)) hSub
    have hMinus := integral_sub hφ (integrable_const (μ := ν) m)
    rw [integral_const_mul]
    change Real.exp m * (∫ x, (fun _ : α => (1 : ℝ)) x + (fun x => φ x - m) x ∂ν) = _
    rw [hAdd, hMinus]
    simp [m]
  exact hMean ▸ integral_mono hLin hExp hLine

/-- The partition-function-free entropy bound in (60). -/
theorem klDiv_tilted_le_sub_integral (ν : Measure α) [IsProbabilityMeasure ν] (φ : α → ℝ)
    (hExp : Integrable (fun x => Real.exp (φ x)) ν)
    (hν : Integrable φ ν) (hK : Integrable φ (ν.tilted φ)) :
    klDiv (ν.tilted φ) ν ≤
      ENNReal.ofReal ((∫ x, φ x ∂(ν.tilted φ)) - (∫ x, φ x ∂ν)) := by
  rw [klDiv_tilted_eq ν φ hExp hK]
  have hlog := Real.log_le_log (Real.exp_pos _) (exp_integral_le_of_integrable ν φ hν hExp)
  rw [Real.log_exp] at hlog
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hlog _)

/-- The literal real-valued entropy bound, before the nonnegative-real coercion. -/
theorem toReal_klDiv_tilted_le_sub_integral (ν : Measure α) [IsProbabilityMeasure ν]
    (φ : α → ℝ) (hExp : Integrable (fun x => Real.exp (φ x)) ν)
    (hν : Integrable φ ν) (hK : Integrable φ (ν.tilted φ)) :
    (klDiv (ν.tilted φ) ν).toReal ≤
      (∫ x, φ x ∂(ν.tilted φ)) - (∫ x, φ x ∂ν) := by
  let _ := isProbabilityMeasure_tilted hExp
  have hAC := tilted_absolutelyContinuous ν φ
  have hLLR : llr (ν.tilted φ) ν =ᵐ[ν.tilted φ] fun x =>
      φ x - Real.log (∫ y, Real.exp (φ y) ∂ν) :=
    hAC.ae_le (log_rnDeriv_tilted_left_self hExp)
  have hC : Integrable (fun _ : α => Real.log (∫ x, Real.exp (φ x) ∂ν)) (ν.tilted φ) :=
    integrable_const _
  rw [toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hLLR, integral_sub hK hC]
  simp only [integral_const, probReal_univ, one_smul]
  have hlog := Real.log_le_log (Real.exp_pos _) (exp_integral_le_of_integrable ν φ hν hExp)
  rw [Real.log_exp] at hlog
  exact sub_le_sub_left hlog _

theorem normalized_withDensity_exp_eq_tilted (μ : Measure α) [NeZero μ]
    (f : α → ℝ) (hF : Integrable (fun x => Real.exp (f x)) μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)⁻¹ •
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) = μ.tilted f := by
  let z := ∫ x, Real.exp (f x) ∂μ
  have hz : 0 < z := integral_exp_pos hF
  have hzL : ENNReal.ofReal z = ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun _ => Real.exp_nonneg _)
  rw [← hzL, ← ENNReal.ofReal_inv_of_pos hz, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  unfold Measure.tilted
  congr 1
  funext x
  change ENNReal.ofReal z⁻¹ * ENNReal.ofReal (Real.exp (f x)) =
    ENNReal.ofReal (Real.exp (f x) / z)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le), div_eq_inv_mul]

/-- Relate two normalized Gibbs laws with a common reference by tilting with
the difference of their exponents. -/
theorem tilted_of_common_reference (μ : Measure α) (f g : α → ℝ)
    (hF : Integrable (fun x => Real.exp (f x)) μ)
    (hG : Integrable (fun x => Real.exp (g x)) μ) :
    (μ.tilted g).tilted (f - g) = μ.tilted f ∧
      Integrable (fun x => Real.exp ((f - g) x)) (μ.tilted g) := by
  constructor
  · rw [tilted_tilted hG]
    congr 1
    abel
  · apply (integrable_tilted_iff hG _).mpr
    convert hF using 1
    ext x
    simp only [smul_eq_mul, Pi.sub_apply, ← Real.exp_add]
    congr 1
    ring

/-- Exponential tilting commutes with a measurable change of coordinates. -/
theorem map_tilted_measurableEquiv {δ : Type*} [MeasurableSpace δ]
    (μ : Measure α) (e : α ≃ᵐ δ) {f : α → ℝ} (hf : Measurable f) :
    (μ.tilted f).map e = (μ.map e).tilted (f ∘ e.symm) := by
  have hg := hf.comp e.symm.measurable
  let z := ∫ x, Real.exp (f x) ∂μ
  have hz : (∫ y, Real.exp ((f ∘ e.symm) y) ∂μ.map e) = z := by
    rw [integral_map_of_stronglyMeasurable e.measurable hg.exp.stronglyMeasurable]
    simp [z]
  let w := fun y : δ => ENNReal.ofReal (Real.exp (f (e.symm y)) / z)
  have hw : Measurable w := hg.exp.div_const z |>.ennreal_ofReal
  have hPres : MeasurePreserving e μ (μ.map e) := ⟨e.measurable, rfl⟩
  ext S hS
  rw [Measure.map_apply e.measurable hS, tilted_apply' _ _ (e.measurable hS),
    tilted_apply' _ _ hS, hz, ← lintegral_indicator hS,
    ← lintegral_indicator (e.measurable hS)]
  change (∫⁻ x, (e ⁻¹' S).indicator (fun x => ENNReal.ofReal (Real.exp (f x) / z)) x ∂μ) =
    ∫⁻ y, S.indicator w y ∂μ.map e
  rw [← hPres.lintegral_comp (hw.indicator hS)]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ S <;> simp [w, hx, show x ∈ e ⁻¹' S ↔ e x ∈ S from Iff.rfl]

/-- The entropy of two Markov kernels with the same domain is Borel.
The finite kernel Radon–Nikodym derivative gives the common measurable
version for the fibrewise integrals. -/
theorem measurable_klDiv_kernel {θ : Type*} [MeasurableSpace θ]
    [MeasurableSpace.CountableOrCountablyGenerated α θ]
    (K R : Kernel α θ) [IsMarkovKernel K] [IsMarkovKernel R] :
    Measurable (fun ξ => klDiv (K ξ) (R ξ)) := by
  have hAc := Kernel.measurableSet_absolutelyContinuous K R
  let f : α × θ → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun (K.rnDeriv R p.1 p.2).toReal)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_klFun.comp (Kernel.measurable_rnDeriv K R).ennreal_toReal)
  have hIntegral := Measurable.lintegral_kernel_prod_right' (κ := R) hf
  have hEq (ξ : α) : klDiv (K ξ) (R ξ) =
      if ξ ∈ {a | K a ≪ R a} then ∫⁻ η, f (ξ, η) ∂R ξ else ⊤ := by
    by_cases h : ξ ∈ {a | K a ≪ R a}
    · rw [klDiv_eq_lintegral_klFun_of_ac (show K ξ ≪ R ξ from h), ite_eq_left h]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := ξ)] with x hx
      simp [f, hx]
    · rw [klDiv_of_not_ac (show ¬ K ξ ≪ R ξ from h), ite_eq_right h]
  simp_rw [hEq]
  exact Measurable.ite hAc hIntegral measurable_const

end

end SineBetaDLR

end
