module

public import SineBetaDLR.DLRFiniteCircularResampling
public import SineBetaDLR.DLRWindowDescent
public import SineBetaDLR.DLRFiniteCircularExteriorLimit
public import SineBetaDLR.DLRUniformMove
public import SineBetaDLR.VagueIntervalCount
public import SineBetaDLR.CircularLimitUniqueness

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SineBetaDLR

noncomputable section

local instance instVagueDLRCoupledKernelLimit : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- The finite anchored circular exterior seen by a same-count resampling. -/
def finiteCircularAnchoredRow (N : ℕ) (Λ : Window) (γ : Configuration) (x : ℝ) : ℝ :=
  finiteCircularExteriorRow N Λ (exteriorCountDatum Λ γ).1 x -
    finiteCircularExteriorRow N Λ (exteriorCountDatum Λ γ).1 0

private theorem measurable_glueInterior (Λ : Window) (γ : Configuration) :
    Measurable (fun η : Configuration => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :=
  Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)

private theorem integral_kernel_measure_comp_of_integrable {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {κ : Kernel α δ} [IsMarkovKernel κ]
    {μ : Measure α} [IsProbabilityMeasure μ] {F : δ → ℝ}
    (hF : Integrable F (κ ∘ₘ μ)) :
    (∫ y, F y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, F y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hF ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hF

/-- Under a common vague coupling, the finite DLR invariance passes to a
closed interval if every subsequence admits further almost-sure uniform row
convergence. The same limiting row gives the exact symmetric move limit. -/
theorem canonicalDLRAt_of_coupled_row_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P) (hI : UnitIntensity P) (hLinear : LinearCountDiscrepancy P)
    {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hmX : ∀ n, Measurable (X n)) (hmY : Measurable Y)
    (hXLaw : ∀ n, μ.map (X n) = circularConfigurationLaw β n)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hVague : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (Λ : Window) {a b : ℝ} (hΛ : Λ.carrier = Icc a b)
    (hInCell : ∀ᶠ n : ℕ in atTop, 0 < n ∧ Λ.carrier ⊆ circularCell n)
    (G : Ω → ℝ → ℝ)
    (hMoveRow : ∀ᵐ ω ∂μ, TendstoUniformlyOn (dlrAnchoredCutoffRow Λ (Y ω)) (G ω) atTop Λ.carrier)
    (hRows : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
        ∀ᵐ ω ∂μ, TendstoUniformlyOn
          (fun n => finiteCircularAnchoredRow (ns (ms n)) Λ (X (ns (ms n)) ω))
          (G ω) atTop Λ.carrier) :
    CanonicalDLRAt β P Λ := by
  obtain ⟨r, hr0⟩ := exists_simple_fibre_reference Λ
  have hr j := (hr0 j).1
  let K := windowDescentFullKernel β Λ r
  let KN := fun n => finiteCircularFullKernel β n Λ r
  let : IsMarkovKernel K := windowDescentFullKernel_markov β Λ r
  have hKN n : IsMarkovKernel (KN n) := isMarkovKernel_finiteCircularFullKernel hβ n Λ r
  apply canonicalDLRAt_of_move_and_invariance hβ hr (hLinear.ae_exists_isMoveLimit hI Λ)
  change K ∘ₘ (P : Measure Configuration) = _
  apply Configuration.measure_eq_of_integral_vague_continuous
  intro F hF hFm hFb
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hFb
  have hB x := hL (F x) ⟨x, rfl⟩
  let fN := fun n ω => ∫ γ, F γ ∂KN n (X n ω)
  let f := fun ω => ∫ γ, F γ ∂K (Y ω)
  have hfN n : Measurable (fN n) :=
    hFm.stronglyMeasurable.integral_kernel.measurable.comp (hmX n)
  have hf : Measurable f := hFm.stronglyMeasurable.integral_kernel.measurable.comp hmY
  have hfTest {ν : Measure Configuration} [IsProbabilityMeasure ν] : Integrable F ν :=
    (integrable_const L).mono' hFm.aestronglyMeasurable (ae_of_all _ hB)
  have hBound n ω : ‖fN n ω‖ ≤ L := by
    have hh := norm_integral_le_of_norm_le_const (μ := KN n (X n ω)) (ae_of_all _ hB)
    simpa only [fN, probReal_univ, mul_one] using hh
  have hEnds (x : ℝ) : ∀ᵐ ω ∂μ, (Y ω).measure {x} = 0 := by
    have h := ae_measure_singleton_eq_zero hI x
    rw [← hYLaw] at h
    exact ae_of_ae_map hmY.aemeasurable h
  have hGlue (n : ℕ) (γ : Configuration) :
      (∫ ζ, F ζ ∂KN n γ) =
        ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
          ∂finiteCircularInteriorKernel β n Λ r γ := by
    change (∫ ζ, F ζ ∂finiteCircularFullKernel β n Λ r γ) = _
    rw [finiteCircularFullKernel_apply hβ, integral_map_of_stronglyMeasurable
      (measurable_glueInterior Λ γ) hFm.stronglyMeasurable]
  have hGlueLim (γ : Configuration) :
      (∫ ζ, F ζ ∂K γ) =
        ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
          ∂windowDescentInteriorKernel β Λ r γ := by
    change (∫ ζ, F ζ ∂windowDescentFullKernel β Λ r γ) = _
    rw [windowDescentFullKernel_apply, integral_map_of_stronglyMeasurable
      (measurable_glueInterior Λ γ) hFm.stronglyMeasurable]
  have hIntegral : Tendsto (fun n => ∫ ω, fN n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hRow⟩ := hRows ns hns
    let size := ns ∘ ms
    have hSize : Tendsto size atTop atTop := hns.comp hms
    refine ⟨ms, ?_⟩
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => L)
    · exact Eventually.of_forall fun n => (hfN (size n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ (hBound (size n))
    · exact integrable_const _
    · filter_upwards [hVague, hEnds a, hEnds b, hRow, hMoveRow] with ω hω h₁ h₂ hR hM
      let V := G ω
      let M := fun η : Configuration =>
        (∫ x in Λ.carrier, V x ∂η.measure) - ∫ x in Λ.carrier, V x ∂(Y ω).measure
      have hML : IsMoveLimit Λ (Y ω) M := isMoveLimit_of_dlrAnchoredCutoffRow Λ (Y ω) hM
      have hCount : ∀ᶠ n in atTop, (X (size n) ω).count Λ.carrier = (Y ω).count Λ.carrier := by
        rw [hΛ]
        exact Configuration.eventually_count_Icc_eq (hω.comp hSize) h₁ h₂
      have hExt : Tendsto (fun n => (X (size n) ω).restrict Λ.carrierᶜ Λ.measurable.compl) atTop
          (𝓝 ((Y ω).restrict Λ.carrierᶜ Λ.measurable.compl)) := by
        simpa only [hΛ, Function.comp_apply] using Configuration.tendsto_restrict_compl_Icc (hω.comp hSize) h₁ h₂
      have hR' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ Λ.carrier,
          |finiteCircularExteriorRow (size n) Λ (exteriorCountDatum Λ (X (size n) ω)).1 x -
            finiteCircularExteriorRow (size n) Λ (exteriorCountDatum Λ (X (size n) ω)).1 0 -
            V x| < ε := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hR ε hε] with n hn x hx
        have h := hn x hx
        rw [dist_comm, Real.dist_eq] at h
        exact h
      have hRep (η : Configuration) (_hη : η ∈ Configuration.fibre Λ.carrier ((Y ω).count Λ.carrier)) :
          finiteCircularReferenceMove Λ (r ((Y ω).count Λ.carrier)) V η =
            M η - M (r ((Y ω).count Λ.carrier)) := by
        unfold finiteCircularReferenceMove M
        ring
      have hh := tendsto_finiteCircular_resampling_of_canonical_rows hβ Λ hr hSize hML
        hCount hExt hR' hRep hFm hF hFb
      simpa only [fN, f, hGlue, hGlueLim, size, Function.comp_apply] using hh
  have hEq : (fun n => ∫ ω, fN n ω ∂μ) =ᶠ[atTop]
      (fun n => ∫ ζ, F ζ ∂circularConfigurationLaw β n) := by
    filter_upwards [hInCell] with n hn
    obtain ⟨hnP, hnCell⟩ := hn
    let : IsProbabilityMeasure (circularConfigurationLaw β n) := circularConfigurationLaw_probability hβ n
    have hMeas : Measurable (fun γ => ∫ ζ, F ζ ∂KN n γ) :=
      hFm.stronglyMeasurable.integral_kernel.measurable
    calc
      _ = ∫ γ, ∫ ζ, F ζ ∂KN n γ ∂circularConfigurationLaw β n := by
        rw [← hXLaw n, integral_map_of_stronglyMeasurable (hmX n) hMeas.stronglyMeasurable]
      _ = ∫ ζ, F ζ ∂(KN n ∘ₘ circularConfigurationLaw β n) :=
        (integral_kernel_measure_comp_of_integrable (κ := KN n)
          (μ := circularConfigurationLaw β n) hfTest).symm
      _ = _ := by
        rw [finiteCircularFullKernel_invariant hβ n hnP hnCell r]
  have hPTest : Tendsto (fun n => ∫ ζ, F ζ ∂circularConfigurationLaw β n) atTop
      (𝓝 (∫ ζ, F ζ ∂(P : Measure Configuration))) := hP F hF hFm hFb
  have hEqLimit : (∫ ω, f ω ∂μ) = ∫ ζ, F ζ ∂(P : Measure Configuration) :=
    tendsto_nhds_unique (hIntegral.congr' hEq) hPTest
  rw [integral_kernel_measure_comp_of_integrable (κ := K) (μ := (P : Measure Configuration)) hfTest, ← hYLaw,
    integral_map_of_stronglyMeasurable hmY hFm.stronglyMeasurable.integral_kernel, hYLaw]
  exact hEqLimit

end

end SineBetaDLR

end
