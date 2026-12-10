module

public import SineBetaTailTriviality.CoreLinearity
public import SineBetaTailTriviality.SmoothCoreDensity
public import SineBetaDLR.MainTheoremFiniteEnergy

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaTailTriviality
open SineBetaDLR

/-- The exact smooth finite-energy core already contains its linear span. -/
theorem coreL2_span_eq (P : PointProcess) :
    Submodule.span ℝ (coreL2Set P) = coreL2Submodule P := by
  change Submodule.span ℝ (coreL2Submodule P : Set (L2 P)) = coreL2Submodule P
  exact Submodule.span_eq _

                                                                                    
theorem smoothCore_dense {P : PointProcess} (hP : UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) : Dense (coreL2Set P) := by
  have hd := smoothCore_span_dense hP hSimple
  rw [coreL2_span_eq] at hd
  exact hd

/-- Every L² class admits a sequence of exact finite-energy smooth core functions.
This asserts L² approximation only; energy Cauchy convergence is a separate obligation. -/
theorem exists_core_L2_approximation {P : PointProcess} (hP : UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) (f : L2 P) :
    ∃ F : ℕ → CoreFunction P,
      Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (smoothCore_dense hP hSimple f)
  choose F hF using hu
  refine ⟨F, ?_⟩
  convert ht using 1
  funext n
  exact hF n

/-- The form core is dense for the exact sine-beta reference law, for every β>0. -/
theorem sineBeta_smoothCore_dense (β : ℝ) (hβ : 0 < β) :
    Dense (coreL2Set (sineBetaLaw β hβ)) :=
  smoothCore_dense ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)
    (canonicalDLR_nativeHuaPickrell β hβ).ae_simple

/-- Sequential L² approximation by the exact sine-beta form core. -/
theorem sineBeta_exists_core_L2_approximation (β : ℝ) (hβ : 0 < β)
    (f : L2 (sineBetaLaw β hβ)) :
    ∃ F : ℕ → CoreFunction (sineBetaLaw β hβ),
      Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f) :=
  exists_core_L2_approximation ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)
    (canonicalDLR_nativeHuaPickrell β hβ).ae_simple f

end SineBetaTailTriviality
end
