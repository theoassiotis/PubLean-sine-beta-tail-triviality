module

public import SineBetaMom.SecularCartwright
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem measurable_uncurry_centredQ {N : ℕ} :
    Measurable (fun p : Angles N × ℂ => centredQ p.1 p.2) := by
  unfold centredQ scaledQ q unitPoint
  fun_prop

private theorem differentiable_centredQ {N : ℕ} (θ : Angles N) : Differentiable ℂ (centredQ θ) := by
  unfold centredQ scaledQ q
  fun_prop

/-- Compact-uniform convergence of the finite centred polynomials gives a
jointly measurable version with entire sample functions almost surely. -/
theorem exists_measurable_entire_centredQLimit_version {A : Type} [MeasurableSpace A]
    {μ : Measure A} (θ : (N : ℕ) → A → Angles N) (hθ : ∀ N, Measurable (θ N))
    {ξ : A → ℂ → ℂ}
    (hlim : ∀ᵐ ω ∂μ, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (ξ ω) atTop) :
    ∃ η : A → ℂ → ℂ, Measurable (Function.uncurry η) ∧
      (∀ᵐ ω ∂μ, Differentiable ℂ (η ω)) ∧ η =ᵐ[μ] ξ ∧
      (∀ᵐ ω ∂μ, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (η ω) atTop) := by
  let η (ω : A) (z : ℂ) := limUnder atTop (fun N : ℕ => centredQ (θ N ω) z)
  have hMeas : Measurable (Function.uncurry η) := by
    change Measurable (fun p : A × ℂ =>
      limUnder atTop (fun N : ℕ => centredQ (θ N p.1) p.2))
    have hFinite (N : ℕ) : Measurable (fun p : A × ℂ => centredQ (θ N p.1) p.2) := by
      let G (p : A × ℂ) : Angles N × ℂ := (θ N p.1, p.2)
      have hFirst : Measurable (fun p : A × ℂ => θ N p.1) := (hθ N).comp measurable_fst
      have hG : Measurable G := hFirst.prodMk measurable_snd
      change Measurable ((fun p : Angles N × ℂ => centredQ p.1 p.2) ∘ G)
      exact (measurable_uncurry_centredQ (N := N)).comp hG
    exact (StronglyMeasurable.limUnder (l := atTop) fun N : ℕ => (hFinite N).stronglyMeasurable).measurable
  have hEq : η =ᵐ[μ] ξ := by
    filter_upwards [hlim] with ω hω
    funext z
    exact (hω.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ z)).limUnder_eq
  have hlim' : ∀ᵐ ω ∂μ, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (η ω) atTop := by
    filter_upwards [hlim, hEq] with ω hω he
    rwa [he]
  refine ⟨η, hMeas, ?_, hEq, hlim'⟩
  filter_upwards [hlim'] with ω hω
  apply differentiableOn_univ.mp
  exact (hω.tendstoLocallyUniformlyOn (s := univ)).differentiableOn
    (Eventually.of_forall fun N => (differentiable_centredQ (θ N ω)).differentiableOn) isOpen_univ

/-- The version construction for the pre-product Jacobi coupling. The
identification of the secular zero set with the phase points remains a premise. -/
theorem exists_jacobiSecularCoupling_version {β δ : ℝ} {P : PhaseModel} {ξ : P.Sample → ℂ → ℂ}
    (θ : (N : ℕ) → P.Sample → Angles N)
    (hLaw : ∀ N, 0 < N → MeasurePreserving (θ N) P.law (jacobiLaw β δ N))
    (hlim : ∀ᵐ ω ∂P.law, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (ξ ω) atTop)
    (hZeros : ∀ᵐ ω ∂P.law, ξ ω ⁻¹' {0} = Complex.ofReal '' phasePoints P ω) :
    ∃ η : P.Sample → ℂ → ℂ, Nonempty (JacobiSecularCoupling β δ P η) ∧ η =ᵐ[P.law] ξ := by
  have hθ (N : ℕ) : Measurable (θ N) := by
    cases N with
    | zero => exact measurable_of_subsingleton_codomain _
    | succ N => exact (hLaw (N + 1) (Nat.succ_pos _)).measurable
  obtain ⟨η, hMeas, hEntire, hEq, hLim⟩ := exists_measurable_entire_centredQLimit_version θ hθ hlim
  refine ⟨η, ⟨⟨θ, hLaw, hMeas, hEntire, hLim, ?_⟩⟩, hEq⟩
  filter_upwards [hZeros, hEq] with ω hω he
  rwa [he]

end SineBetaMom

end
