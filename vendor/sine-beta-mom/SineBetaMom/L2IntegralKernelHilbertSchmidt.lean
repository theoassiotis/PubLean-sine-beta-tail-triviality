module

public import SineBetaMom.L2IntegralKernel
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SineBetaMom

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] [Countable ι]

private theorem ae_realL2Kernel_basis_row_hasSum
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (K : Lp ℝ 2 (μ.prod μ)) :
    ∀ᵐ s ∂μ, HasSum
      (fun i => (realL2KernelOperator K (b i) s)^2) (∫ t, (K (s,t))^2 ∂μ) := by
  have hCol (i : ι) := realL2KernelOperator_ae_formula K (b i)
  filter_upwards [ae_L2Kernel_section_memLp K, ae_all_iff.mpr hCol] with s hs hb
  let k := hs.toLp (fun t => K (s,t))
  have hk : k =ᵐ[μ] fun t => K (s,t) := hs.coeFn_toLp
  have hB (i : ι) : realL2KernelOperator K (b i) s = ⟪k,b i⟫_ℝ := by
    rw [hb i, realL2KernelIntegral, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk] with t ht
    simp [ht, mul_comm]
  have hS : (∫ t, (K (s,t))^2 ∂μ) = ‖k‖^2 := by
    rw [realL2_norm_sq]
    exact integral_congr_ae (hk.symm.mono fun _ e => congrArg (fun r : ℝ => r^2) e)
  have hF : (fun i => (realL2KernelOperator K (b i) s)^2) =
      fun i => ⟪k,b i⟫_ℝ * ⟪b i,k⟫_ℝ := by
    funext i
    rw [hB i, pow_two, real_inner_comm k (b i)]
  rw [hS, hF, ← real_inner_self_eq_norm_sq]
  exact b.hasSum_inner_mul_inner k k

/-- The exact Hilbert–Schmidt square of a real kernel, computed from any
countable Hilbert basis of the underlying real L² space. -/
theorem hasSum_realL2KernelOperator_basis_sq
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (K : Lp ℝ 2 (μ.prod μ)) :
    HasSum (fun i => ‖realL2KernelOperator K (b i)‖^2) (‖K‖^2) := by
  let g (i : ι) (s : X) := (realL2KernelOperator K (b i) s)^2
  have hg (i : ι) : Integrable (g i) μ := (Lp.memLp (realL2KernelOperator K (b i))).integrable_sq
  have hNN (i : ι) : 0 ≤ᵐ[μ] g i := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hCol (i : ι) : ENNReal.ofReal (‖realL2KernelOperator K (b i)‖^2) =
      ∫⁻ s, ENNReal.ofReal (g i s) ∂μ := by
    rw [realL2_norm_sq, ← ofReal_integral_eq_lintegral_ofReal (hg i) (hNN i)]
  have hK := (Lp.memLp K).integrable_sq
  have hSq : ∑' i, ENNReal.ofReal (‖realL2KernelOperator K (b i)‖^2) =
      ENNReal.ofReal (‖K‖^2) := by
    simp_rw [hCol]
    rw [← lintegral_tsum (fun i => (hg i).aemeasurable.ennreal_ofReal)]
    have hRows : (fun s => ∑' i, ENNReal.ofReal (g i s)) =ᵐ[μ] fun s => ENNReal.ofReal (∫ t, (K (s,t))^2 ∂μ) :=
      (ae_realL2Kernel_basis_row_hasSum μ b K).mono fun s hs =>
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable).symm.trans
          (congrArg ENNReal.ofReal hs.tsum_eq)
    rw [lintegral_congr_ae hRows, ← ofReal_integral_eq_lintegral_ofReal hK.integral_prod_left
      (Filter.Eventually.of_forall fun s => integral_nonneg (fun t => sq_nonneg _)),
      ← integral_prod _ hK, ← realL2_norm_sq]
  have hTop : (∑' i, ENNReal.ofReal (‖realL2KernelOperator K (b i)‖^2)) ≠ ⊤ :=
    hSq ▸ ENNReal.ofReal_ne_top
  have hSum := ENNReal.hasSum_toReal hTop
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hSq,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hSum
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hSum

end SineBetaMom

end
