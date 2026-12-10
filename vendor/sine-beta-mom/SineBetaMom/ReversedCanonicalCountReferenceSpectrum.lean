module

public import SineBetaMom.DiracReflectRotateSpectrum
public import SineBetaMom.JacobiGreenReferenceAE
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem ae_diracResolventKernel_eq_of_eqOn_Ioo {P Q : DiracPath}
    (hX : EqOn P.x Q.x (Ioo (0 : ℝ) 1)) (hY : EqOn P.y Q.y (Ioo (0 : ℝ) 1))
    (hEnd : P.endpoint = Q.endpoint) :
    diracResolventKernel P =ᵐ[diracTimeVolume.prod diracTimeVolume] diracResolventKernel Q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem_Ioo,
    Measure.quasiMeasurePreserving_snd.ae ae_diracTimeVolume_mem_Ioo] with p h₀ h₁
  simp only [diracResolventKernel, diracKernelBefore, hX h₀, hX h₁, hY h₀, hY h₁, hEnd]

/-- The real reciprocal spectrum depends only on the physical interior
coordinates and terminal boundary. Changes at the entrance or beyond the
physical interval have no effect on it. -/
theorem diracReciprocalSpectrumValueOrZero_eq_of_eqOn_Ioo {P Q : DiracPath}
    (hxP : Measurable P.x) (hyP : Measurable P.y) (hxQ : Measurable Q.x) (hyQ : Measurable Q.y)
    (hX : EqOn P.x Q.x (Ioo (0 : ℝ) 1)) (hY : EqOn P.y Q.y (Ioo (0 : ℝ) 1))
    (hEnd : P.endpoint = Q.endpoint) :
    diracReciprocalSpectrumValueOrZero P hxP hyP = diracReciprocalSpectrumValueOrZero Q hxQ hyQ := by
  classical
  have hK := ae_diracResolventKernel_eq_of_eqOn_Ioo hX hY hEnd
  have hIeq : (fun p => ‖diracResolventKernel P p‖^2) =ᵐ[diracTimeVolume.prod diracTimeVolume]
      (fun p => ‖diracResolventKernel Q p‖^2) :=
    hK.mono fun _ hp => congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ‖M‖^2) hp
  by_cases hIP : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)
  · have hIQ : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume) :=
      hIP.congr hIeq
    simp only [diracReciprocalSpectrumValueOrZero, dite_eq_left hIP, dite_eq_left hIQ]
    have hInt : (∫ p, ‖diracResolventKernel P p - diracResolventKernel Q p‖^2
        ∂diracTimeVolume.prod diracTimeVolume) = 0 := by
      rw [← integral_zero (μ := diracTimeVolume.prod diracTimeVolume) (G := ℝ)]
      exact integral_congr_ae (hK.mono fun p hp => by simp only [hp, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have hNorm := norm_diracResolventOperator_sub_sq_le hxP hyP hxQ hyQ hIP hIQ
    rw [hInt] at hNorm
    have hOp : ‖diracResolventOperator P hxP hyP hIP - diracResolventOperator Q hxQ hyQ hIQ‖ = 0 := by
      nlinarith [norm_nonneg (diracResolventOperator P hxP hyP hIP - diracResolventOperator Q hxQ hyQ hIQ)]
    funext k
    have h := (diracResolventSpectrum P hxP hyP hIP).abs_sub_le_operatorNorm
      (diracResolventSpectrum Q hxQ hyQ hIQ)
      (diracResolventOperator_isSymmetric P hxP hyP hIP) (diracResolventOperator_isSymmetric Q hxQ hyQ hIQ)
      (Equiv.intEquivNatSumNat k)
    change |(diracResolventSpectrum P hxP hyP hIP).intValue k -
      (diracResolventSpectrum Q hxQ hyQ hIQ).intValue k| ≤ _ at h
    rw [hOp] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · have hIQ : ¬Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume) :=
      fun h => hIP (h.congr hIeq.symm)
    simp only [diracReciprocalSpectrumValueOrZero, dite_eq_right hIP, dite_eq_right hIQ]

private theorem measurable_joint_diracResolventKernel_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hQ : Measurable (fun ω => (P ω).endpoint)) :
    Measurable (fun w : Ω × (ℝ × ℝ) => ‖diracResolventKernel (P w.1) w.2‖^2) := by
  let f (w : Ω × (ℝ × ℝ)) := diracKernelBefore (P w.1) w.2.1 w.2.2
  have hs : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have ht : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.2)) := measurable_fst.prodMk measurable_snd.snd
  have hd : Measurable (fun w : Ω × (ℝ × ℝ) => 2 * √((P w.1).y w.2.1 * (P w.1).y w.2.2)) :=
    (Real.continuous_sqrt.measurable.comp ((hY.comp hs).mul (hY.comp ht))).const_mul 2
  have hf : Measurable f := by
    apply Measurable.of_eval_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact ((hX.comp ht).sub (hQ.comp measurable_fst)).div hd
    · exact (hY.comp ht).neg.div hd
    · exact measurable_const
    · exact measurable_const
  have hK : Measurable (fun w : Ω × (ℝ × ℝ) => diracResolventKernel (P w.1) w.2) := by
    unfold diracResolventKernel
    apply Measurable.ite (measurableSet_lt measurable_snd.fst measurable_snd.snd) hf
    apply Measurable.of_eval_matrix
    intro i j
    exact (hf.eval_matrix (i := j) (j := i)).comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))
  simp_rw [diracMatrix_frobenius_norm_sq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)

/-- A jointly measurable family has globally measurable reciprocal spectral
slots after using the defined zero list on non-square-integrable kernels. -/
theorem measurable_diracReciprocalSpectrumValueOrZero_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hQ : Measurable (fun ω => (P ω).endpoint))
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y) (k : ℤ) :
    Measurable (fun ω => diracReciprocalSpectrumValueOrZero (P ω) (hx ω) (hy ω) k) := by
  classical
  let S := {ω | Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2) (diracTimeVolume.prod diracTimeVolume)}
  have hS : MeasurableSet S :=
    measurableSet_integrable (measurable_joint_diracResolventKernel_norm_sq hX hY hQ).stronglyMeasurable
  let PS (ω : S) := P ω.1
  let hXS (ω : S) := hx ω.1
  let hYS (ω : S) := hy ω.1
  let hIS (ω : S) := ω.2
  have hLift : Measurable (fun w : S × ℝ => (w.1.1, w.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hK := measurable_diracResolventKernelClass_of_jointlyMeasurable (P := PS)
    (hX.comp hLift) (hY.comp hLift) (hQ.comp measurable_subtype_coe) hXS hYS hIS
  have h := (measurable_diracResolventSpectrum_intValue hXS hYS hIS hK k).dite
    (measurable_const (a := (0 : ℝ))) hS
  convert h using 1
  funext ω
  by_cases hω : ω ∈ S
  · simp only [S, mem_ofPred_eq] at hω
    simp only [S, mem_ofPred_eq, diracReciprocalSpectrumValueOrZero, dite_eq_left hω]
  · simp only [S, mem_ofPred_eq] at hω
    simp only [S, mem_ofPred_eq, diracReciprocalSpectrumValueOrZero, dite_eq_right hω, Pi.zero_apply]

end SineBetaMom

end
