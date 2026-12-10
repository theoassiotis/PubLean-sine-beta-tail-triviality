module

public import SineBetaTailTriviality.Extremality
public import SineBetaTailTriviality.SemigroupErgodicity
public import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The finite-sector part of v1 Corollary 1.3. A zero-energy element is constant
under almost every conditional law for every positive integer box. -/
def ConditionalSectorZeroEnergy {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) : Prop :=
  ∀ f : L2 P, ClosedEnergyGraph P f 0 → ∀ n : ℕ,
    ∀ᵐ γ ∂(P : Measure Configuration), ∃ c : ℝ,
      ∀ᵐ ζ ∂Γ.window (extremalityBox (n + 1)) γ, f ζ = c

/-- A representative constant on conditional sectors has a raw exterior version. -/
theorem PaperGibbsSpecification.exists_exterior_version_of_ae_constant {β : ℝ}
    {P : PointProcess} (Γ : PaperGibbsSpecification β P) (hFixed : IsFixedKernelGibbs Γ P)
    (W : BoundedRegion) {F : Configuration → ℝ≥0∞} (hF : Measurable F)
    (hCond : ∀ᵐ γ ∂(P : Measure Configuration), ∃ c : ℝ≥0∞, ∀ᵐ ζ ∂Γ.window W γ, F ζ = c) :
    ∃ g : Configuration → ℝ≥0∞, @Measurable Configuration ℝ≥0∞ (exteriorSigma W.carrier) _ g ∧
      g =ᵐ[(P : Measure Configuration)] F := by
  let κ := Γ.exteriorKernel W
  let K := Γ.window W
  let : IsMarkovKernel (Γ.exteriorKernel W) := (Γ.isExteriorGibbsKernel W).1
  have hK : IsMarkovKernel K := by
    unfold K PaperGibbsSpecification.window
    exact Kernel.IsMarkovKernel.comap _ _
  let g := fun γ => ∫⁻ ζ, F ζ ∂κ (W.exterior γ)
  have hExt : @Measurable Configuration Configuration (exteriorSigma W.carrier)
      Configuration.instMeasurableSpace W.exterior := by
    rw [exteriorSigma_eq_comap_restrict W.measurable]
    exact comap_measurable _
  have hgm : @Measurable Configuration ℝ≥0∞ (exteriorSigma W.carrier) _ g :=
    (hF.lintegral_kernel (κ := κ)).comp hExt
  have hga : Measurable g := hgm.mono (exteriorSigma_le W.carrier) le_rfl
  refine ⟨g, hgm, ?_⟩
  have hAe : ∀ᵐ γ ∂(P : Measure Configuration).bind K, g γ = F γ := by
    apply Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hga hF)
    filter_upwards [hCond] with γ hγ
    obtain ⟨c, hc⟩ := hγ
    have hInt : g γ = c := by
      have hEq : K γ = κ (W.exterior γ) := Kernel.comap_apply _ _ _
      change (∫⁻ ζ, F ζ ∂κ (W.exterior γ)) = c
      rw [← hEq, lintegral_congr_ae hc]
      simp
    filter_upwards [Γ.ae_window_exterior_function W g hgm γ, hc] with ζ hζg hζF
    exact hζg.trans (hInt.trans hζF.symm)
  rwa [hFixed W] at hAe

/-- From zero-energy constancy on the sectors to v1 irreducibility. This is the
raw-tail step, with conditional-level Sobolev estimates isolated in `hSector`. -/
theorem formIrreducible_of_conditionalSectorZeroEnergy {β : ℝ} {P : PointProcess}
    (Γ : PaperGibbsSpecification β P) (hFixed : IsFixedKernelGibbs Γ P)
    (hTail : TailTrivial P) (hSector : ConditionalSectorZeroEnergy Γ) : FormIrreducible P := by
  classical
  intro f hf
  let encode : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp x)
  have hInjective : Function.Injective encode := by
    intro x y h
    apply Real.exp_injective
    simpa only [encode, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using congrArg ENNReal.toReal h
  let F : Configuration → ℝ≥0∞ := fun γ => encode (f γ)
  have hm : Measurable F := (Lp.stronglyMeasurable f).measurable.exp.ennreal_ofReal
  have hVersion (n : ℕ) : ∃ g : Configuration → ℝ≥0∞,
      @Measurable Configuration ℝ≥0∞ (exteriorSigma (extremalityBox n).carrier) _ g ∧
        g =ᵐ[(P : Measure Configuration)] F := by
    have hCond : ∀ᵐ γ ∂(P : Measure Configuration), ∃ c : ℝ≥0∞,
        ∀ᵐ ζ ∂Γ.window (extremalityBox (n + 1)) γ, F ζ = c := by
      filter_upwards [hSector f hf n] with γ hγ
      obtain ⟨c, hc⟩ := hγ
      exact ⟨encode c, hc.mono fun _ hx => congrArg encode hx⟩
    obtain ⟨g, hgm, hge⟩ := Γ.exists_exterior_version_of_ae_constant hFixed _ hm hCond
    refine ⟨g, hgm.mono (exteriorSigma_antitone ?_) le_rfl, hge⟩
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact Icc_subset_Icc (neg_le_neg hn) hn
  choose g hg heq using hVersion
  obtain ⟨u, hu, hEq⟩ := exists_tail_version_of_exterior_versions P F g hg heq
  obtain ⟨c, hc⟩ := hTail.ae_eq_const hu
  have hFConst := hEq.symm.trans hc
  obtain ⟨γ₀, hγ₀⟩ := hFConst.exists
  refine ⟨f γ₀, Lp.ext ?_⟩
  filter_upwards [hFConst, Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := (P : Measure Configuration))
    (c := f γ₀)] with γ hγ hLp
  exact (hInjective (hγ.trans hγ₀.symm)).trans hLp.symm

end SineBetaTailTriviality

end
