module

public import SineBetaTailTriviality.ClosedParticleGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The form resolvent variational equation, with the same factor one half
as the paper's pre-energy. Its solution is the Hilbert projection onto the
closed gradient graph with the marked coordinate scaled by `sqrt (τ / 2)`. -/
theorem exists_closedForm_resolvent (P : PointProcess)
    {τ : ℝ} (hτ : 0 < τ) (g : L2 P) :
    ∃ (f : L2 P) (v : Lp ℝ 2 (markedCountingMeasure P)),
      (f, v) ∈ closedParticleGradientGraph P ∧
      ∀ (u : L2 P) (w : Lp ℝ 2 (markedCountingMeasure P)),
        (u, w) ∈ closedParticleGradientGraph P →
        inner ℝ f u + (τ / 2) * inner ℝ v w = inner ℝ g u := by
  let H := L2 P
  let V := Lp ℝ 2 (markedCountingMeasure P)
  let E := WithLp 2 (H × V)
  let U := (coreParticleGradientSubmodule P).topologicalClosure
  let a := Real.sqrt (τ / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hSq : a ^ 2 = τ / 2 := Real.sq_sqrt (by positivity)
  let L : E →ₗ[ℝ] H × V :=
    ((LinearMap.fst ℝ H V).prod (a⁻¹ • LinearMap.snd ℝ H V)).comp
      (WithLp.linearEquiv 2 ℝ (H × V)).toLinearMap
  have hLApply (x : E) : L x = ((WithLp.ofLp x).1, a⁻¹ • (WithLp.ofLp x).2) := rfl
  have hL : Continuous L := by
    have he : (L : E → H × V) = fun x : E => ((WithLp.ofLp x).1, a⁻¹ • (WithLp.ofLp x).2) :=
      funext hLApply
    rw [he]
    have hScale : Continuous (fun x : H × V => a⁻¹ • x.2) :=
      continuous_snd.const_smul a⁻¹
    exact (continuous_fst.prodMk hScale).comp (WithLp.homeomorphProd 2 H V).continuous
  let K := U.comap L
  have hClosed : IsClosed (K : Set E) :=
    (coreParticleGradientSubmodule P).isClosed_topologicalClosure.preimage hL
  let : CompleteSpace K := hClosed.completeSpace_coe
  let p := K.orthogonalProjectionOnto (WithLp.toLp 2 (g, (0 : V)))
  let f : H := (WithLp.ofLp (p : E)).1
  let v : V := a⁻¹ • (WithLp.ofLp (p : E)).2
  have hp : (f, v) ∈ U := by
    change ((WithLp.ofLp (p : E)).1, a⁻¹ • (WithLp.ofLp (p : E)).2) ∈ U
    rw [← hLApply]
    exact p.property
  refine ⟨f, v, ?_, ?_⟩
  · rw [closedParticleGradientGraph_eq_submodule_closure]
    exact hp
  · intro u w hGraph
    rw [closedParticleGradientGraph_eq_submodule_closure] at hGraph
    let q : E := WithLp.toLp 2 (u, a • w)
    have hq : q ∈ K := by
      change L q ∈ U
      rw [hLApply]
      change (u, a⁻¹ • (a • w)) ∈ U
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      exact hGraph
    have hOrtho := K.inner_orthogonalProjectionOnto_eq_of_mem_right
      (⟨q, hq⟩ : K) (WithLp.toLp 2 (g, (0 : V)))
    rw [Submodule.coe_inner] at hOrtho
    change inner ℝ f u + inner ℝ (WithLp.ofLp (p : E)).2 (a • w) =
      inner ℝ g u + inner ℝ (0 : V) (a • w) at hOrtho
    have hV : (WithLp.ofLp (p : E)).2 = a • v := by
      simp only [v, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hV, real_inner_smul_left, real_inner_smul_right, inner_zero_left, add_zero] at hOrtho
    simpa only [← mul_assoc, ← pow_two, hSq] using hOrtho

/-- The variational resolvent is a contraction in the configuration L² norm. -/
theorem closedForm_resolvent_norm_le {P : PointProcess} {τ : ℝ} (hτ : 0 < τ)
    {g f : L2 P} {v : Lp ℝ 2 (markedCountingMeasure P)}
    (hGraph : (f, v) ∈ closedParticleGradientGraph P)
    (hEquation : ∀ (u : L2 P) (w : Lp ℝ 2 (markedCountingMeasure P)),
      (u, w) ∈ closedParticleGradientGraph P →
      inner ℝ f u + (τ / 2) * inner ℝ v w = inner ℝ g u) :
    ‖f‖ ≤ ‖g‖ := by
  have hTest := hEquation f v hGraph
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hTest
  have hNonneg : 0 ≤ (τ / 2) * ‖v‖ ^ 2 := by positivity
  have hNorm : ‖f‖ * ‖f‖ ≤ ‖g‖ * ‖f‖ := by
    rw [← pow_two]
    exact (le_add_of_nonneg_right hNonneg).trans (hTest.trans_le (real_inner_le_norm _ _))
  rcases eq_or_lt_of_le (norm_nonneg f) with hf | hf
  · rw [← hf]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right hNorm hf

/-- The variational equation determines the whole closed graph element. -/
theorem closedForm_resolvent_unique {P : PointProcess} {τ : ℝ} (hτ : 0 < τ)
    {g f₁ f₂ : L2 P} {v₁ v₂ : Lp ℝ 2 (markedCountingMeasure P)}
    (h₁ : (f₁, v₁) ∈ closedParticleGradientGraph P)
    (h₂ : (f₂, v₂) ∈ closedParticleGradientGraph P)
    (hEquation₁ : ∀ (u : L2 P) (w : Lp ℝ 2 (markedCountingMeasure P)),
      (u, w) ∈ closedParticleGradientGraph P →
      inner ℝ f₁ u + (τ / 2) * inner ℝ v₁ w = inner ℝ g u)
    (hEquation₂ : ∀ (u : L2 P) (w : Lp ℝ 2 (markedCountingMeasure P)),
      (u, w) ∈ closedParticleGradientGraph P →
      inner ℝ f₂ u + (τ / 2) * inner ℝ v₂ w = inner ℝ g u) :
    (f₁, v₁) = (f₂, v₂) := by
  have hDiff : (f₁ - f₂, v₁ - v₂) ∈ closedParticleGradientGraph P := by
    simp only [closedParticleGradientGraph_eq_submodule_closure] at h₁ h₂ ⊢
    exact Submodule.sub_mem _ h₁ h₂
  let u := f₁ - f₂
  let w := v₁ - v₂
  have hEq₁ := hEquation₁ u w hDiff
  have hEq₂ := hEquation₂ u w hDiff
  have hZero : inner ℝ u u + (τ / 2) * inner ℝ w w = 0 := by
    change inner ℝ (f₁ - f₂) u + (τ / 2) * inner ℝ (v₁ - v₂) w = 0
    rw [inner_sub_left, inner_sub_left]
    linarith only [hEq₁, hEq₂]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hZero
  have hNu : ‖u‖ ^ 2 = 0 := by nlinarith only [hZero, sq_nonneg ‖u‖,
    show 0 ≤ (τ / 2) * ‖w‖ ^ 2 by positivity]
  have hNw : ‖w‖ ^ 2 = 0 := by
    rw [hNu, zero_add, mul_eq_zero] at hZero
    exact hZero.resolve_left (by positivity : 0 < τ / 2).ne'
  rw [pow_two, mul_eq_zero, or_self] at hNu hNw
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hNu))
    (sub_eq_zero.mp (norm_eq_zero.mp hNw))

end SineBetaTailTriviality

end
