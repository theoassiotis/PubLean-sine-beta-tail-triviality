module

public import SineBetaMom.ProbabilityRecoupling
public import SineBetaMom.DiracSpectralMeasurableKernel
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private noncomputable abbrev DiracRecouplingL2 :=
  Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume)

private theorem norm_diracResolventKernelClass_sub_sq
    {P Q : DiracPath}
    (hPX : Measurable P.x) (hPY : Measurable P.y)
    (hQX : Measurable Q.x) (hQY : Measurable Q.y)
    (hPI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hQI : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    ‖diracResolventKernelClass P hPX hPY hPI - diracResolventKernelClass Q hQX hQY hQI‖^2 =
      ∫ p, ‖diracResolventKernel P p - diracResolventKernel Q p‖^2
        ∂diracTimeVolume.prod diracTimeVolume :=
  norm_diracKernelAsL2_sub_sq (measurable_diracResolventKernel P hPX hPY)
    (measurable_diracResolventKernel Q hQX hQY) hPI hQI

/-- Given convergence in probability of the squared Dirac kernel distance and
the integral trace, recouple the original samples to obtain almost-sure
convergence of both quantities along the full sequence. -/
theorem exists_diracKernelTraceRecoupling_of_tendstoInMeasure
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ℕ → Ω → DiracPath) (Q : Ω → DiracPath)
    (hPX : ∀ n, Measurable (fun w : Ω × ℝ => (P n w.1).x w.2))
    (hPY : ∀ n, Measurable (fun w : Ω × ℝ => (P n w.1).y w.2))
    (hPE : ∀ n, Measurable (fun ω => (P n ω).endpoint))
    (hQX : Measurable (fun w : Ω × ℝ => (Q w.1).x w.2))
    (hQY : Measurable (fun w : Ω × ℝ => (Q w.1).y w.2))
    (hQE : Measurable (fun ω => (Q ω).endpoint))
    (hPI : ∀ n ω, Integrable (fun p => ‖diracResolventKernel (P n ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hQI : ∀ᵐ ω ∂μ, Integrable (fun p => ‖diracResolventKernel (Q ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hKernel : TendstoInMeasure μ (fun n ω => ∫ p,
      ‖diracResolventKernel (P n ω) p - diracResolventKernel (Q ω) p‖^2
        ∂diracTimeVolume.prod diracTimeVolume) atTop (fun _ => 0))
    (hTrace : TendstoInMeasure μ (fun n ω => ∫ t, diracTraceIntegrand (P n ω) t ∂diracTimeVolume)
      atTop (fun ω => ∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume)) :
    ∃ ν : Measure (ℝ × (Option ℕ → Ω)), IsProbabilityMeasure ν ∧
      (∀ i : Option ℕ, MeasurePreserving (fun z => z.2 i) ν μ) ∧
      ∀ᵐ z ∂ν,
        Tendsto (fun n => ∫ p, ‖diracResolventKernel (P n (z.2 (some n))) p -
          diracResolventKernel (Q (z.2 none)) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t, diracTraceIntegrand (P n (z.2 (some n))) t ∂diracTimeVolume)
          atTop (𝓝 (∫ t, diracTraceIntegrand (Q (z.2 none)) t ∂diracTimeVolume)) := by
  classical
  let : MeasurableSpace DiracRecouplingL2 := borel _
  let : BorelSpace DiracRecouplingL2 := ⟨rfl⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology DiracRecouplingL2 := MeasureTheory.Lp.SecondCountableTopology
  have hxP (n : ℕ) (ω : Ω) : Measurable (P n ω).x :=
    (hPX n).comp (measurable_const.prodMk measurable_id)
  have hyP (n : ℕ) (ω : Ω) : Measurable (P n ω).y :=
    (hPY n).comp (measurable_const.prodMk measurable_id)
  have hxQ (ω : Ω) : Measurable (Q ω).x := hQX.comp (measurable_const.prodMk measurable_id)
  have hyQ (ω : Ω) : Measurable (Q ω).y := hQY.comp (measurable_const.prodMk measurable_id)
  let K (n : ℕ) (ω : Ω) : DiracRecouplingL2 :=
    diracResolventKernelClass (P n ω) (hxP n ω) (hyP n ω) (hPI n ω)
  have hK (n : ℕ) : Measurable (K n) :=
    measurable_diracResolventKernelClass_of_jointlyMeasurable (hPX n) (hPY n) (hPE n)
      (hxP n) (hyP n) (hPI n)
  obtain ⟨S,hFull,hS,hSub⟩ := hQI.exists_measurable_mem
  let QS (ω : S) := Q ω.val
  let Gs (ω : S) : DiracRecouplingL2 :=
    diracResolventKernelClass (QS ω) (hxQ ω.val) (hyQ ω.val) (hSub _ ω.property)
  have hLift : Measurable (fun a : S × ℝ => (a.1.val,a.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hGs : Measurable Gs :=
    measurable_diracResolventKernelClass_of_jointlyMeasurable (P := QS)
      (hQX.comp hLift) (hQY.comp hLift) (hQE.comp measurable_subtype_coe)
      (fun ω => hxQ ω.val) (fun ω => hyQ ω.val) (fun ω => hSub _ ω.property)
  let L (ω : Ω) : DiracRecouplingL2 := if h : ω ∈ S then Gs ⟨ω,h⟩ else 0
  have hL : Measurable L := hGs.dite measurable_const hS
  have hNorm (n : ℕ) (x y : Ω) (hy : y ∈ S) :
      ‖K n x - L y‖^2 = ∫ p, ‖diracResolventKernel (P n x) p - diracResolventKernel (Q y) p‖^2
        ∂diracTimeVolume.prod diracTimeVolume := by
    rw [show L y = Gs ⟨y,hy⟩ from dite_eq_left hy]
    exact norm_diracResolventKernelClass_sub_sq (hxP n x) (hyP n x) (hxQ y) (hyQ y)
      (hPI n x) (hSub _ hy)
  let F (n : ℕ) (ω : Ω) : DiracRecouplingL2 × ℝ :=
    (K n ω, ∫ t, diracTraceIntegrand (P n ω) t ∂diracTimeVolume)
  let G (ω : Ω) : DiracRecouplingL2 × ℝ := (L ω, ∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume)
  have hF (n : ℕ) : Measurable (F n) :=
    (hK n).prodMk (measurable_diracIntegralTrace (hPX n) (hPY n) (hPE n))
  have hG : Measurable G := hL.prodMk (measurable_diracIntegralTrace hQX hQY hQE)
  have hJoint : TendstoInMeasure μ F atTop G := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hF n).aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨ms,hms,hKω⟩ := (hKernel.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ls,hls,hTω⟩ := (hTrace.comp (hns.comp hms).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms ∘ ls,hms.comp hls,?_⟩
    filter_upwards [hKω,hTω,hFull] with ω hKlim hTlim hω
    have hFirst : Tendsto (fun n => K (ns (ms (ls n))) ω) atTop (𝓝 (L ω)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have h := (hKlim.comp hls.tendsto_atTop).sqrt
      have hSq (n : ℕ) : dist (K (ns (ms (ls n))) ω) (L ω) =
          Real.sqrt (∫ p, ‖diracResolventKernel (P (ns (ms (ls n))) ω) p -
            diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) := by
        rw [← hNorm _ _ _ hω, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
      simpa only [hSq,Real.sqrt_zero,Function.comp_def] using h
    exact hFirst.prodMk_nhds hTlim
  obtain ⟨ν,hProb,hRows,hLim⟩ := exists_coupled_samples_of_tendstoInMeasure hF hG hJoint
  refine ⟨ν,hProb,hRows,?_⟩
  filter_upwards [hLim,(hRows none).quasiMeasurePreserving.ae hFull] with z hz hGood
  have hFst := (continuous_fst.tendsto (G (z.2 none))).comp hz
  have hSnd := (continuous_snd.tendsto (G (z.2 none))).comp hz
  have hN : Tendsto (fun n => ‖K n (z.2 (some n)) - L (z.2 none)‖^2) atTop (𝓝 0) := by
    change Tendsto (fun n => K n (z.2 (some n))) atTop (𝓝 (L (z.2 none))) at hFst
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hFst.sub_const (L (z.2 none))).norm.pow 2)
  simp_rw [hNorm _ _ _ hGood] at hN
  exact ⟨hN,hSnd⟩

end SineBetaMom

end
