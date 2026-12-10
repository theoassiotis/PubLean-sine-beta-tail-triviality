module

public import CollisionNoncollision.ClosedEnergyAlgebra
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Hilbert projection for the variational resolvent.

The projection argument also underlies
`SineBetaTailTriviality.ClosedFormResolvent.exists_closedForm_resolvent`.
Here the Hilbert projection theorem is applied to an arbitrary
closed linear graph, with both coefficients explicit.
Identification of an exact Hilbert gradient graph with
`HasClosedEnergy` is not established by this module.
No such identification is assumed for an existing configuration-form claim. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

section Hilbert

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Orthogonal projection onto an arbitrary closed linear graph gives the
variational equation with two strictly positive coefficients. -/
theorem exists_closedGraph_variational (U : Submodule ℝ (H × V))
    (hClosed : IsClosed (U : Set (H × V))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : H) :
    ∃ (f : H) (v : V), (f, v) ∈ U ∧
      ∀ (u : H) (w : V), (u, w) ∈ U →
        a * inner ℝ f u + b * inner ℝ v w = inner ℝ g u := by
  let E := WithLp 2 (H × V)
  let s := Real.sqrt a
  let t := Real.sqrt b
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have ht : 0 < t := Real.sqrt_pos.2 hb
  have hsSq : s ^ 2 = a := Real.sq_sqrt ha.le
  have htSq : t ^ 2 = b := Real.sq_sqrt hb.le
  let L : E →ₗ[ℝ] H × V :=
    ((s⁻¹ • LinearMap.fst ℝ H V).prod (t⁻¹ • LinearMap.snd ℝ H V)).comp
      (WithLp.linearEquiv 2 ℝ (H × V)).toLinearMap
  have hLApply (x : E) : L x = (s⁻¹ • (WithLp.ofLp x).1, t⁻¹ • (WithLp.ofLp x).2) := rfl
  have hL : Continuous L := by
    have he : (L : E → H × V) = fun x : E =>
        (s⁻¹ • (WithLp.ofLp x).1, t⁻¹ • (WithLp.ofLp x).2) := funext hLApply
    rw [he]
    exact ((continuous_fst.const_smul s⁻¹).prodMk (continuous_snd.const_smul t⁻¹)).comp
      (WithLp.homeomorphProd 2 H V).continuous
  let K := U.comap L
  have hKClosed : IsClosed (K : Set E) := hClosed.preimage hL
  let : CompleteSpace K := hKClosed.completeSpace_coe
  let p := K.orthogonalProjectionOnto (WithLp.toLp 2 (s⁻¹ • g, (0 : V)))
  let f : H := s⁻¹ • (WithLp.ofLp (p : E)).1
  let v : V := t⁻¹ • (WithLp.ofLp (p : E)).2
  have hp : (f, v) ∈ U := p.property
  refine ⟨f, v, hp, ?_⟩
  intro u w hGraph
  let q : E := WithLp.toLp 2 (s • u, t • w)
  have hq : q ∈ K := by
    change L q ∈ U
    rw [hLApply]
    change (s⁻¹ • (s • u), t⁻¹ • (t • w)) ∈ U
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', inv_mul_cancel₀ ht.ne', one_smul, one_smul]
    exact hGraph
  have hOrtho := K.inner_orthogonalProjectionOnto_eq_of_mem_right
    (⟨q, hq⟩ : K) (WithLp.toLp 2 (s⁻¹ • g, (0 : V)))
  rw [Submodule.coe_inner] at hOrtho
  change inner ℝ (WithLp.ofLp (p : E)).1 (s • u) +
      inner ℝ (WithLp.ofLp (p : E)).2 (t • w) =
      inner ℝ (s⁻¹ • g) (s • u) + inner ℝ (0 : V) (t • w) at hOrtho
  have haInv : a * s⁻¹ = s := by
    rw [← hsSq, pow_two, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have hbInv : b * t⁻¹ = t := by
    rw [← htSq, pow_two, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_zero_left, add_zero] at hOrtho
  simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hOrtho
  simpa only [f, v, real_inner_smul_left, ← mul_assoc, haInv, hbInv] using hOrtho

/-- The graph resolvent equation with exactly the energy and mass coefficients
of `RealizesForm`: energy has coefficient `1/2` and mass has coefficient `a`. -/
theorem exists_closedGraph_resolvent (U : Submodule ℝ (H × V))
    (hClosed : IsClosed (U : Set (H × V))) {a : ℝ} (ha : 0 < a) (g : H) :
    ∃ (f : H) (v : V), (f, v) ∈ U ∧
      ∀ (u : H) (w : V), (u, w) ∈ U →
        inner ℝ v w / 2 + a * inner ℝ f u = inner ℝ g u := by
  obtain ⟨f, v, hmem, heq⟩ := exists_closedGraph_variational U hClosed ha
    (by norm_num : (0 : ℝ) < 1 / 2) g
  refine ⟨f, v, hmem, fun u w huw => ?_⟩
  linarith only [heq u w huw]

omit [CompleteSpace H] [CompleteSpace V] in
/-- The full graph element solving the positive variational equation is unique. -/
theorem closedGraph_variational_unique (U : Submodule ℝ (H × V))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g f₁ f₂ : H} {v₁ v₂ : V}
    (h₁ : (f₁, v₁) ∈ U) (h₂ : (f₂, v₂) ∈ U)
    (heq₁ : ∀ (u : H) (w : V), (u, w) ∈ U →
      a * inner ℝ f₁ u + b * inner ℝ v₁ w = inner ℝ g u)
    (heq₂ : ∀ (u : H) (w : V), (u, w) ∈ U →
      a * inner ℝ f₂ u + b * inner ℝ v₂ w = inner ℝ g u) :
    (f₁, v₁) = (f₂, v₂) := by
  have hdiff : (f₁ - f₂, v₁ - v₂) ∈ U := U.sub_mem h₁ h₂
  let u := f₁ - f₂
  let w := v₁ - v₂
  have hEq₁ := heq₁ u w hdiff
  have hEq₂ := heq₂ u w hdiff
  have hZero : a * inner ℝ u u + b * inner ℝ w w = 0 := by
    change a * inner ℝ (f₁ - f₂) u + b * inner ℝ (v₁ - v₂) w = 0
    rw [inner_sub_left, inner_sub_left]
    linarith only [hEq₁, hEq₂]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hZero
  have hNonneg : 0 ≤ b * ‖w‖ ^ 2 := by positivity
  have hNu : ‖u‖ ^ 2 = 0 := by nlinarith only [hZero, sq_nonneg ‖u‖, hNonneg, ha]
  have hNw : ‖w‖ ^ 2 = 0 := by
    rw [hNu, mul_zero, zero_add, mul_eq_zero] at hZero
    exact hZero.resolve_left hb.ne'
  rw [pow_two, mul_eq_zero, or_self] at hNu hNw
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp hNu))
    (sub_eq_zero.mp (norm_eq_zero.mp hNw))

omit [CompleteSpace H] [CompleteSpace V] in
/-- The configuration component satisfies the sharp `1/a` resolvent norm bound. -/
theorem closedGraph_resolvent_norm_le (U : Submodule ℝ (H × V))
    {a : ℝ} (ha : 0 < a) {g f : H} {v : V} (hmem : (f, v) ∈ U)
    (heq : ∀ (u : H) (w : V), (u, w) ∈ U →
      inner ℝ v w / 2 + a * inner ℝ f u = inner ℝ g u) :
    ‖f‖ ≤ ‖g‖ / a := by
  have hTest := heq f v hmem
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hTest
  have hNorm : a * (‖f‖ * ‖f‖) ≤ ‖g‖ * ‖f‖ := by
    rw [← pow_two]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ ‖v‖ ^ 2 / 2)).trans
      (hTest.trans_le (real_inner_le_norm _ _))
  rcases eq_or_lt_of_le (norm_nonneg f) with hf | hf
  · rw [← hf]
    exact div_nonneg (norm_nonneg _) ha.le
  · apply (le_div_iff₀ ha).2
    rw [← mul_assoc] at hNorm
    simpa only [mul_comm] using le_of_mul_le_mul_right hNorm hf

end Hilbert

end
end CollisionNoncollision
