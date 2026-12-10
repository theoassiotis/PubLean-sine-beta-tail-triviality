module

/- Closed forms and associated semigroups
   between the Sineβ and collision/noncollision interfaces. -/

public import CollisionNoncollision.SemigroupQuadraticDomain
public import SineBetaTailTriviality.Companion.TailCoreCapacityBridge

@[expose] public section

/-! The checked semigroup of the collision form supplies the tail project's
full quadratic association interface on exactly the same closed form. -/

namespace CollisionNoncollision

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem tail_closedEnergyGraph_iff_closedEnergyHilbertGraph
    {μ : Law} (f : ConfigurationL2 μ) (e : ℝ) :
    SineBetaTailTriviality.ClosedEnergyGraph μ f e ↔
      ∃ d, (f, d) ∈ closedEnergyHilbertGraph μ ∧ ‖d‖ ^ 2 = e := by
  have hf : MemLp (f : Configuration → ℝ) 2 (μ : Measure Configuration) := Lp.memLp f
  have h₁ := tail_closedEnergyGraph_iff_hasClosedEnergy hf (e := e)
  rw [Lp.toLp_coeFn] at h₁
  rw [h₁, hasClosedEnergy_iff_closedEnergyHilbertGraph hf, Lp.toLp_coeFn]
  constructor
  · rintro ⟨he, d, hd, hNorm⟩
    refine ⟨d, hd, ?_⟩
    have hReal := congrArg ENNReal.toReal hNorm.symm
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal he] at hReal
  · rintro ⟨d, hd, hNorm⟩
    exact ⟨hNorm ▸ sq_nonneg _, d, hd, congrArg ENNReal.ofReal hNorm.symm⟩

/-- The actual closed-form semigroup, expressed in the tail project's
original operator and finite small-time energy interface. -/
def receivingPaperSemigroup (μ : Law) (hcl : Closable μ) : SineBetaTailTriviality.PaperSemigroup μ where
  apply := formSemigroup μ
  atZero f := by rw [formSemigroup_zero]; rfl
  add s t f := by rw [formSemigroup_add]; rfl
  stronglyContinuous := continuous_formSemigroup_apply μ
  contraction := norm_formSemigroup_apply_le μ
  symmetric := formSemigroup_isSymmetric μ
  realizesForm f e := (tail_closedEnergyGraph_iff_closedEnergyHilbertGraph f e).trans
    (semigroupQuadraticLimit_iff_closedEnergyHilbertGraph hcl f e).symm

end

end CollisionNoncollision

end
