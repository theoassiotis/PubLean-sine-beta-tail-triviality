module

public import SineBetaMom.ReversedCanonicalObservedPrefix
public import SineBetaMom.ReversedCanonicalMeasurabilitySolution
public import SineBetaMom.ReversedCanonicalMeasurabilityPhase

@[expose] public section

open Filter MeasureTheory Set
open unitInterval

namespace SineBetaMom

/-- A measurable normalized path yields a measurable frame on the entire
observed prefix. The frame agrees with that of the full path on one event,
simultaneously at all positive times in the prefix. -/
theorem exists_measurable_reversedCanonicalFrame_of_normalized_prefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Ω → DiracPath} {p S T : ℝ}
    (hp : 0 ≤ p) (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (hXM : Measurable (fun x : Ω × ℝ => (Q x.1).x x.2))
    (hYM : Measurable (fun x : Ω × ℝ => (Q x.1).y x.2))
    (hCM : Measurable (fun x : Ω × ℝ => reversedDiracWeightedCoefficient (Q x.1) p x.2))
    (hQ : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (Q ω) p) volume 0 S)
    (hP : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (P ω) p) volume 0 T)
    (hAgree : ∀ᵐ ω ∂μ, (∀ t ∈ Ioc (0:ℝ) T, 0 < (P ω).y t) ∧ 0 < (P ω).y S ∧
      (∀ t ∈ Ioc (0:ℝ) S, (Q ω).x t = ((P ω).x t - (P ω).x S)/(P ω).y S) ∧
      (∀ t ∈ Ioc (0:ℝ) S, (Q ω).y t = (P ω).y t/(P ω).y S)) (z : ℝ) :
    ∃ F : Ω × ℝ → ℝ × ℝ, Measurable F ∧ ∀ᵐ ω ∂μ, ∀ t ∈ Ioc (0:ℝ) S,
      F (ω,t) = reversedCanonicalFrameVector (P ω)
        (reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT (hP ω) z)) t := by
  let H (x : Ω × ℝ) := reversedDiracUnscale p hS (reversedDiracWeightedGlobalSolution hp hS (hQ x.1) z) x.2
  have hH : Measurable H := measurable_reversedDiracGlobalSolution_family hp hS Q hCM hQ
    (z := fun _ => z) measurable_const
  let F (x : Ω × ℝ) := (H x 0 - (Q x.1).x x.2 * H x 1, (Q x.1).y x.2 * H x 1)
  have h₀ : Measurable (fun x : Ω × ℝ => H x 0) := (measurable_pi_apply 0).comp hH
  have h₁ : Measurable (fun x : Ω × ℝ => H x 1) := (measurable_pi_apply 1).comp hH
  refine ⟨F, (h₀.sub (hXM.mul h₁)).prodMk (hYM.mul h₁), ?_⟩
  filter_upwards [hAgree] with ω hω t ht
  exact (reversedCanonicalFrameVector_from_normalized_prefix (P := P ω) (Q := Q ω) hp hS hT hST hω.1 hω.2.1
    (hP ω) (hQ ω) hω.2.2.1 hω.2.2.2 z ht).symm

/-- An almost surely nonzero observed frame with the normalized entrance
admits a measurable continuous phase version on the whole sample space. -/
theorem exists_measurable_reversedCanonicalPhasePath_of_ae_frame
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → C(I, ℝ × ℝ)} (hP : Measurable P)
    (hReg : ∀ᵐ ω ∂μ, (∀ t, P ω t ≠ 0) ∧ P ω 0 = (1,0)) :
    ∃ F : Ω → C(I, ℝ), Measurable F ∧ (∀ ω, F ω 0 = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t, ∃ k : ℤ,
        F ω t = canonicalPhasePrincipalAngle (P ω t) + 4*Real.pi*(k : ℝ) := by
  classical
  obtain ⟨s, hs, hm, hgood⟩ := hReg.exists_measurable_mem
  let Q := s.piecewise P (fun _ => (ContinuousMap.const I ((1,0) : ℝ × ℝ)))
  have hQ : Measurable Q := hP.piecewise hm measurable_const
  have hAll (ω : Ω) : (∀ t, Q ω t ≠ 0) ∧ Q ω 0 = (1,0) := by
    by_cases hω : ω ∈ s
    · simpa only [Q, piecewise_eq_of_mem _ _ _ hω] using hgood ω hω
    · simp [Q, piecewise_eq_of_notMem _ _ _ hω]
  obtain ⟨F, hF, hz, hEq⟩ := exists_measurable_reversedCanonicalPhasePath Q hQ
    (fun ω => (hAll ω).1) (fun ω => by rw [(hAll ω).2]; norm_num)
    (fun ω => by rw [(hAll ω).2])
  refine ⟨F,hF,hz,?_⟩
  filter_upwards [hs] with ω hω t
  simpa only [Q, piecewise_eq_of_mem _ _ _ hω] using hEq ω t

end SineBetaMom

end
