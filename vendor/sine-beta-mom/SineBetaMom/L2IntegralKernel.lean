module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SineBetaMom

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
theorem realL2_norm_sq (f : Lp ℝ 2 μ) :
    ‖f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

theorem ae_L2Kernel_section_memLp (K : Lp ℝ 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x,y)) 2 μ := by
  filter_upwards [(Lp.aestronglyMeasurable K).prodMk_left, (Lp.memLp K).integrable_sq.prod_right_ae] with x hM hInt
  exact (memLp_two_iff_integrable_sq hM).mpr hInt

omit [SFinite μ] in
theorem integrable_realL2_product {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => u x * v x) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
    (by filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hu' hv'
        simp only [Real.inner_apply, hu', hv'])

/-- Pointwise integral action of a real square-integrable kernel. -/
noncomputable def realL2KernelIntegral (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) (x : X) : ℝ :=
  ∫ y, K (x,y) * f y ∂μ

private theorem realL2KernelIntegral_aestronglyMeasurable
    (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable (realL2KernelIntegral K f) μ := by
  have hQ : QuasiMeasurePreserving (Prod.snd : X × X → X) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_snd
  have hF := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hQ
  exact ((Lp.aestronglyMeasurable K).mul hF).integral_prod_right'

private theorem realL2KernelIntegral_sq_le (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, |realL2KernelIntegral K f x|^2 ≤ (∫ y, K (x,y)^2 ∂μ) * ‖f‖^2 := by
  filter_upwards [ae_L2Kernel_section_memLp K] with x hx
  let k := hx.toLp (fun y => K (x,y))
  have hk : k =ᵐ[μ] fun y => K (x,y) := hx.coeFn_toLp
  have hInner : realL2KernelIntegral K f x = ⟪k,f⟫_ℝ := by
    rw [realL2KernelIntegral, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk] with y hy
    simp [hy, mul_comm]
  have hKN : ‖k‖^2 = ∫ y, K (x,y)^2 ∂μ := by
    rw [realL2_norm_sq]
    exact integral_congr_ae (hk.mono fun _ hy => congrArg (fun r : ℝ => r^2) hy)
  rw [hInner, ← Real.norm_eq_abs, ← hKN, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm k f) _

theorem realL2KernelIntegral_memLp (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    MemLp (realL2KernelIntegral K f) 2 μ := by
  have hM := realL2KernelIntegral_aestronglyMeasurable K f
  have hR := (Lp.memLp K).integrable_sq.integral_prod_left.mul_const (‖f‖^2)
  apply (memLp_two_iff_integrable_sq hM).mpr
  refine hR.mono' (hM.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards [realL2KernelIntegral_sq_le K f] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact hx

/-- Integral action on the L² class, rather than on its chosen representative. -/
noncomputable def realL2KernelAction (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (realL2KernelIntegral_memLp K f).toLp (realL2KernelIntegral K f)

theorem realL2KernelAction_ae_formula (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    realL2KernelAction K f =ᵐ[μ] realL2KernelIntegral K f :=
  (realL2KernelIntegral_memLp K f).coeFn_toLp

theorem norm_realL2KernelAction_le (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ‖realL2KernelAction K f‖ ≤ ‖K‖ * ‖f‖ := by
  have hInt := (realL2KernelIntegral_memLp K f).integrable_sq
  have hKInt := (Lp.memLp K).integrable_sq
  have hM := (hKInt.integral_prod_left).mul_const (‖f‖^2)
  have hSq := integral_mono_ae hInt hM ((realL2KernelIntegral_sq_le K f).mono fun x hx => by
    rw [sq_abs] at hx
    exact hx)
  rw [integral_mul_const, ← integral_prod _ hKInt, ← realL2_norm_sq] at hSq
  have hEq : ‖realL2KernelAction K f‖^2 = ∫ x, realL2KernelIntegral K f x ^ 2 ∂μ := by
    rw [realL2_norm_sq]
    exact integral_congr_ae ((realL2KernelAction_ae_formula K f).mono fun _ hx => congrArg (fun r : ℝ => r^2) hx)
  rw [← hEq, ← mul_pow] at hSq
  nlinarith [norm_nonneg (realL2KernelAction K f), mul_nonneg (norm_nonneg K) (norm_nonneg f)]

theorem realL2KernelAction_add (K : Lp ℝ 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    realL2KernelAction K (f+g) = realL2KernelAction K f + realL2KernelAction K g := by
  apply Lp.ext
  filter_upwards [realL2KernelAction_ae_formula K (f+g), realL2KernelAction_ae_formula K f,
    realL2KernelAction_ae_formula K g, Lp.coeFn_add (realL2KernelAction K f) (realL2KernelAction K g),
    ae_L2Kernel_section_memLp K] with x hsum hf hg hAdd hx
  rw [hsum, hAdd]
  change realL2KernelIntegral K (f+g) x = realL2KernelAction K f x + realL2KernelAction K g x
  rw [hf, hg]
  unfold realL2KernelIntegral
  rw [← integral_add (integrable_realL2_product hx (Lp.memLp f)) (integrable_realL2_product hx (Lp.memLp g))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, mul_add]

theorem realL2KernelAction_smul (K : Lp ℝ 2 (μ.prod μ)) (c : ℝ) (f : Lp ℝ 2 μ) :
    realL2KernelAction K (c • f) = c • realL2KernelAction K f := by
  apply Lp.ext
  filter_upwards [realL2KernelAction_ae_formula K (c • f), realL2KernelAction_ae_formula K f,
    Lp.coeFn_smul c (realL2KernelAction K f)] with x hcf hf hS
  rw [hcf, hS]
  change realL2KernelIntegral K (c • f) x = c * realL2KernelAction K f x
  rw [hf, realL2KernelIntegral, realL2KernelIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A real square-integrable kernel as a bounded operator on L². -/
noncomputable def realL2KernelOperator (K : Lp ℝ 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ({ toFun := realL2KernelAction K
     map_add' := realL2KernelAction_add K
     map_smul' := realL2KernelAction_smul K } : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).mkContinuous
     ‖K‖ (norm_realL2KernelAction_le K)

theorem norm_realL2KernelOperator_le (K : Lp ℝ 2 (μ.prod μ)) :
    ‖realL2KernelOperator K‖ ≤ ‖K‖ :=
  (realL2KernelOperator K).opNorm_le_bound (norm_nonneg _) (norm_realL2KernelAction_le K)

theorem realL2KernelOperator_ae_formula (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    realL2KernelOperator K f =ᵐ[μ] realL2KernelIntegral K f :=
  realL2KernelAction_ae_formula K f

theorem realL2KernelOperator_add (K L : Lp ℝ 2 (μ.prod μ)) :
    realL2KernelOperator (K+L) = realL2KernelOperator K + realL2KernelOperator L := by
  ext1 f
  apply Lp.ext
  filter_upwards [realL2KernelOperator_ae_formula (K+L) f, realL2KernelOperator_ae_formula K f,
    realL2KernelOperator_ae_formula L f, Lp.coeFn_add (realL2KernelOperator K f) (realL2KernelOperator L f),
    ae_L2Kernel_section_memLp K, ae_L2Kernel_section_memLp L,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add K L)] with x hSum hK hL hAdd hSectionK hSectionL hEq
  change realL2KernelOperator (K+L) f x =
    (realL2KernelOperator K f + realL2KernelOperator L f) x
  rw [hSum, hAdd]
  change realL2KernelIntegral (K+L) f x =
    realL2KernelOperator K f x + realL2KernelOperator L f x
  rw [hK, hL, realL2KernelIntegral, realL2KernelIntegral, realL2KernelIntegral,
    ← integral_add (integrable_realL2_product hSectionK (Lp.memLp f))
      (integrable_realL2_product hSectionL (Lp.memLp f))]
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  simpa only [Pi.add_apply, add_mul] using congrArg (fun v : ℝ => v * f y) hy

theorem realL2KernelOperator_smul (c : ℝ) (K : Lp ℝ 2 (μ.prod μ)) :
    realL2KernelOperator (c • K) = c • realL2KernelOperator K := by
  ext1 f
  apply Lp.ext
  filter_upwards [realL2KernelOperator_ae_formula (c • K) f, realL2KernelOperator_ae_formula K f,
    Lp.coeFn_smul c (realL2KernelOperator K f), Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c K)] with x hCK hK hS hEq
  change realL2KernelOperator (c • K) f x = (c • realL2KernelOperator K f) x
  rw [hCK, hS]
  change realL2KernelIntegral (c • K) f x = c * realL2KernelOperator K f x
  rw [hK, realL2KernelIntegral, realL2KernelIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hEq] with y hy
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using congrArg (fun v : ℝ => v * f y) hy

/-- The integral-kernel construction is continuous in the L² norm. -/
noncomputable def realL2KernelOperatorMap :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  ({ toFun := realL2KernelOperator
     map_add' := realL2KernelOperator_add
     map_smul' := realL2KernelOperator_smul } :
    Lp ℝ 2 (μ.prod μ) →ₗ[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).mkContinuous 1
      (fun K => by simpa using norm_realL2KernelOperator_le K)

theorem norm_realL2KernelOperator_sub_le (K L : Lp ℝ 2 (μ.prod μ)) :
    ‖realL2KernelOperator K - realL2KernelOperator L‖ ≤ ‖K - L‖ := by
  have h : realL2KernelOperator (K-L) = realL2KernelOperator K - realL2KernelOperator L :=
    map_sub (realL2KernelOperatorMap (μ := μ)) K L
  rw [← h]
  exact norm_realL2KernelOperator_le _

end SineBetaMom

end
