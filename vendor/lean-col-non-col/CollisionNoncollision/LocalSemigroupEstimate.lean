module

public import CollisionNoncollision.ClosedLocality
public import CollisionNoncollision.FormSemigroupGraphDomain

/-! Small-time transition mass across separated neighborhoods vanishes to
first order for the actual strongly local closed form. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem formSemigroup_off_diagonal_tendsto {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hgLp : MemLp g 2 (μ : Measure Configuration))
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) {U : Set Configuration} (hU : IsOpen U)
    (hfzero : ∀ θ ∈ U, f θ = 0) (hgSupp : tsupport g ⊆ U) :
    Tendsto (fun t : ℝ =>
      ⟪hfLp.toLp f, formSemigroup μ t.toNNReal (hgLp.toLp g)⟫ / t)
      (𝓝[>] 0) (𝓝 0) := by
  have horth : ⟪hfLp.toLp f, hgLp.toLp g⟫ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hfLp.coeFn_toLp, hgLp.coeFn_toLp] with θ h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
    by_cases hθ : θ ∈ U
    · simp [hfzero θ hθ]
    · have hgzero : g θ = 0 := Function.notMem_support.mp fun h => hθ (hgSupp (subset_tsupport _ h))
      simp [hgzero]
  have hzero : energyBilinear μ f g = 0 :=
    energyBilinear_eq_zero_of_closed_constant_on_open hcl hf hg hU hgSupp (c := 0) hfzero
  have hT := formSemigroup_weak_quotient_tendsto_energyBilinear hcl hfLp hgLp hf hg
  rw [hzero] at hT
  have hneg := hT.neg
  simpa only [neg_zero, inner_sub_right, horth, zero_sub, neg_div, neg_neg, Function.comp_apply] using hneg

end

end CollisionNoncollision

end
