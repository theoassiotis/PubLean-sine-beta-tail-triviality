module

public import SineBetaMom.CompactSpectrumStability
public import SineBetaMom.DiracResolventOperator
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

namespace SignedDiagonalSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →L[ℝ] E} (S : SignedDiagonalSpectrum T)

/-- Li–Valkó index convention: the positive branch begins at 0 and the
negative branch at −1. The within-branch order is decreasing in magnitude. -/
def intValue (k : ℤ) : ℝ := S.value (Equiv.intEquivNatSumNat k)

@[simp] theorem intValue_ofNat (k : ℕ) :
    S.intValue (Int.ofNat k) = S.positive.value k := rfl

@[simp] theorem intValue_negSucc (k : ℕ) :
    S.intValue (Int.negSucc k) = -S.negative.value k := rfl

end SignedDiagonalSpectrum

/-- Real spectral data for the conjugated inverse of the Dirac operator. -/
noncomputable def diracResolventSpectrum (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    SignedDiagonalSpectrum (diracResolventOperator P hx hy hI) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology DiracHilbertSpace := MeasureTheory.Lp.SecondCountableTopology
  exact realL2KernelSpectrum _ (diracResolventOperator_isSymmetric P hx hy hI)

theorem hasSum_diracResolventSpectrum_intValue_sq (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    HasSum (fun k : ℤ => ((diracResolventSpectrum P hx hy hI).intValue k)^2)
      (∫ p, ‖diracResolventKernel P p‖^2 ∂diracTimeVolume.prod diracTimeVolume) := by
  let K := diracKernelAsL2 (diracResolventKernel P) (measurable_diracResolventKernel P hx hy) hI
  have h := hasSum_realL2KernelSpectrum_value_sq K (diracResolventSpectrum P hx hy hI)
  have hr := (Equiv.intEquivNatSumNat.hasSum_iff
    (f := fun i => ((diracResolventSpectrum P hx hy hI).value i)^2)).mpr h
  have hNorm : ‖K‖^2 =
      ∫ p, ‖diracResolventKernel P p‖^2 ∂diracTimeVolume.prod diracTimeVolume := by
    rw [realL2_norm_sq]
    calc
      _ = ∫ p, (diracFlattenKernel (diracResolventKernel P) p)^2
          ∂diracHilbertVolume.prod diracHilbertVolume := by
        apply integral_congr_ae
        exact (diracKernelAsL2_ae_eq (measurable_diracResolventKernel P hx hy) hI).mono fun _ hEq =>
          congrArg (· ^ 2) hEq
      _ = _ := integral_diracFlattenKernel_sq_eq (measurable_diracResolventKernel P hx hy)
  rwa [hNorm] at hr

/-- Qualitative signed spectral stability for the concrete conjugated Dirac
resolvent kernels. The indices are ℤ as in Li–Valkó v1, Corollary 15 (32). -/
theorem tendsto_diracResolventSpectrum_intValue_sq_sub
    {α : Type*} {l : Filter α} {P : α → DiracPath} {Q : DiracPath}
    (hPX : ∀ a, Measurable (P a).x) (hPY : ∀ a, Measurable (P a).y)
    (hQX : Measurable Q.x) (hQY : Measurable Q.y)
    (hPI : ∀ a, Integrable (fun p => ‖diracResolventKernel (P a) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hQI : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hL2 : Tendsto (fun a => ∫ p, ‖diracResolventKernel (P a) p - diracResolventKernel Q p‖^2
      ∂diracTimeVolume.prod diracTimeVolume) l (𝓝 0)) :
    Tendsto (fun a => ∑' k : ℤ, ((diracResolventSpectrum (P a) (hPX a) (hPY a) (hPI a)).intValue k -
      (diracResolventSpectrum Q hQX hQY hQI).intValue k)^2) l (𝓝 0) := by
  let KP (a : α) := diracKernelAsL2 (diracResolventKernel (P a))
    (measurable_diracResolventKernel (P a) (hPX a) (hPY a)) (hPI a)
  let KQ := diracKernelAsL2 (diracResolventKernel Q)
    (measurable_diracResolventKernel Q hQX hQY) hQI
  have hK : Tendsto KP l (𝓝 KQ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hL2 (gt_mem_nhds (sq_pos_of_pos hε))] with a ha
    rw [dist_eq_norm]
    have hSq : ‖KP a - KQ‖^2 < ε^2 := by
      rw [norm_diracKernelAsL2_sub_sq
        (measurable_diracResolventKernel (P a) (hPX a) (hPY a))
        (measurable_diracResolventKernel Q hQX hQY)]
      exact ha
    nlinarith [norm_nonneg (KP a - KQ)]
  have h := tendsto_signedKernelSpectrum_sq_sub hK
    (fun a => diracResolventOperator_isSymmetric (P a) (hPX a) (hPY a) (hPI a))
    (diracResolventOperator_isSymmetric Q hQX hQY hQI)
    (fun a => diracResolventSpectrum (P a) (hPX a) (hPY a) (hPI a))
    (diracResolventSpectrum Q hQX hQY hQI)
  convert h using 1
  funext a
  exact Equiv.intEquivNatSumNat.tsum_eq (fun i =>
    ((diracResolventSpectrum (P a) (hPX a) (hPY a) (hPI a)).value i -
      (diracResolventSpectrum Q hQX hQY hQI).value i)^2)

/-- The trace-normalized genus-one product of the Dirac resolvent spectrum. -/
noncomputable def diracResolventSecular (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    ℂ → ℂ :=
  normalizedReciprocalSecular (diracResolventSpectrum P hx hy hI).intValue
    (∫ t, diracTraceIntegrand P t ∂diracTimeVolume)

/-- The qualitative compact-open conclusion of Li–Valkó v1, Proposition 2,
for the concrete Dirac kernel and integral trace. -/
theorem tendstoLocallyUniformly_diracResolventSecular
    {α : Type*} {l : Filter α} {P : α → DiracPath} {Q : DiracPath}
    (hPX : ∀ a, Measurable (P a).x) (hPY : ∀ a, Measurable (P a).y)
    (hQX : Measurable Q.x) (hQY : Measurable Q.y)
    (hPI : ∀ a, Integrable (fun p => ‖diracResolventKernel (P a) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hQI : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hL2 : Tendsto (fun a => ∫ p, ‖diracResolventKernel (P a) p - diracResolventKernel Q p‖^2
      ∂diracTimeVolume.prod diracTimeVolume) l (𝓝 0))
    (hTrace : Tendsto (fun a => ∫ t, diracTraceIntegrand (P a) t ∂diracTimeVolume) l
      (𝓝 (∫ t, diracTraceIntegrand Q t ∂diracTimeVolume))) :
    TendstoLocallyUniformly (fun a => diracResolventSecular (P a) (hPX a) (hPY a) (hPI a))
      (diracResolventSecular Q hQX hQY hQI) l :=
  normalizedReciprocalSecular_tendstoLocallyUniformly
    (fun a => (hasSum_diracResolventSpectrum_intValue_sq (P a) (hPX a) (hPY a) (hPI a)).summable)
    (hasSum_diracResolventSpectrum_intValue_sq Q hQX hQY hQI).summable
    (tendsto_diracResolventSpectrum_intValue_sq_sub hPX hPY hQX hQY hPI hQI hL2) hTrace

end SineBetaMom

end
