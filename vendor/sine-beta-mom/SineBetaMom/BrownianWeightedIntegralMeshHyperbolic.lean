module

public import SineBetaMom.BrownianWeightedIntegralMeshConvergence
public import SineBetaMom.BrownianWeightedIntegralContinuousExistence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

private theorem measurable_hyperbolicMeshHeight (δ : ℝ) :
    Measurable (fun p : OneSidedRealPath × ℝ =>
      hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) p.2) := by
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
    continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
  exact (Real.continuous_exp.comp (hEval.sub (continuous_const.mul continuous_snd))).measurable

/-- The Li–Valkó horizontal integral in equation (28) is approximated in
probability uniformly over the endpoints of a varying deterministic Brownian-time grid. -/
theorem tendstoInMeasure_hyperbolicHorizontalMeshError {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    (δ : ℝ) {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath}
    (hX : Measurable X) (hX0 : ∀ᵐ p ∂μ.prod ν, X p 0 = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod ν)
      (fun m (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) m p.2)
      atTop (fun p => X p b - X p a))
    {N : ℕ → ℕ} (t : ∀ n, Fin (N n+1) → ℝ≥0) (ht : ∀ n, Monotone (t n))
    (ht0 : ∀ n, t n 0 = 0) {T : ℝ≥0} (hT : ∀ n, t n (Fin.last (N n)) ≤ T)
    {mesh : ℕ → ℝ} (hWidth : ∀ n (i : Fin (N n)),
      (t n i.succ : ℝ) - (t n i.castSucc : ℝ) ≤ mesh n)
    (hMesh : Tendsto mesh atTop (𝓝 0)) :
    TendstoInMeasure (μ.prod ν) (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
      (Finset.univ : Finset (Fin (N n+1))).sup' Finset.univ_nonempty (fun j =>
        |brownianWeightedMeshSum (t n) (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1))
          p.2 j - X p (t n j)|)) atTop 0 := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  exact tendstoInMeasure_brownianWeightedMeshError_of_zero (η := μ) hν
    (measurable_hyperbolicMeshHeight δ) (Eventually.of_forall fun p =>
      continuous_hyperbolicHeight (continuous_extendOneSidedPath p) (δ+1/2))
    hX hX0 hI t ht ht0 hT hWidth hMesh

/-- One continuous Li–Valkó horizontal integral works for every such
varying deterministic grid on the original independent Brownian product space. -/
theorem exists_hyperbolicHorizontalMeshApproximation {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν) (δ : ℝ) :
    ∃ X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath,
      Measurable X ∧ (∀ᵐ p ∂μ.prod ν, X p 0 = 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod ν)
        (fun m (p : OneSidedRealPath × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
            (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) m p.2)
        atTop (fun p => X p b - X p a)) ∧
      ((μ.prod ν).map (fun p => (p.1,X p)) = (μ.prod ν).map
        (fun p => (p.1,hyperbolicHorizontalClockPath δ p.1 p.2))) ∧
      ∀ (N : ℕ → ℕ) (t : ∀ n, Fin (N n+1) → ℝ≥0),
        (∀ n, Monotone (t n)) → (∀ n, t n 0 = 0) →
        ∀ (T : ℝ≥0), (∀ n, t n (Fin.last (N n)) ≤ T) →
        ∀ mesh : ℕ → ℝ,
          (∀ n (i : Fin (N n)), (t n i.succ : ℝ) - (t n i.castSucc : ℝ) ≤ mesh n) →
          Tendsto mesh atTop (𝓝 0) →
          TendstoInMeasure (μ.prod ν) (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
            (Finset.univ : Finset (Fin (N n+1))).sup' Finset.univ_nonempty (fun j =>
              |brownianWeightedMeshSum (t n) (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1))
                p.2 j - X p (t n j)|)) atTop 0 := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X,hX,hX0,hI,hLaw⟩ := exists_brownianUniformWeightedContinuousProcess (η := μ) hν hν
    (measurable_hyperbolicMeshHeight δ) (fun p =>
      continuous_hyperbolicHeight (continuous_extendOneSidedPath p) (δ+1/2))
  exact ⟨X,hX,hX0,hI,hLaw, fun _ t ht ht0 _ hT _ hWidth hMesh =>
    tendstoInMeasure_hyperbolicHorizontalMeshError hμ hν δ hX hX0 hI t ht ht0 hT hWidth hMesh⟩

end SineBetaMom

end
