module

public import SineBetaMom.ReversedCanonicalStochasticFiniteVariation
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- A global norm bound for the Hessian replacement error. No coordinate
chart or probabilistic assumption is involved. -/
theorem reversedCanonicalStochasticHessian_difference_bound (p v w : ℝ × ℝ) :
    |canonicalPhaseAngleHessianQuadratic p v-canonicalPhaseAngleHessianQuadratic p w| ≤
      2*‖canonicalPhaseAngleHessian p‖*(‖v‖+‖w‖)*‖v-w‖ := by
  let H := canonicalPhaseAngleHessian p
  have hEq : canonicalPhaseAngleHessianQuadratic p v-canonicalPhaseAngleHessianQuadratic p w =
      reversedCanonicalStochasticDot (H (v-w)) v+reversedCanonicalStochasticDot (H w) (v-w) := by
    simp only [reversedCanonicalStochasticDot,canonicalPhaseAngleHessianQuadratic,
      map_sub,Prod.fst_sub,Prod.snd_sub,H]
    ring
  rw [hEq]
  have h1 := (reversedCanonicalStochastic_abs_dot_cross_le (d := v) (le_refl ‖H (v-w)‖)).1
  have h2 := (reversedCanonicalStochastic_abs_dot_cross_le (d := v-w) (le_refl ‖H w‖)).1
  have hV := H.le_opNorm (v-w)
  have hW := H.le_opNorm w
  calc
    _ ≤ |reversedCanonicalStochasticDot (H (v-w)) v|+
      |reversedCanonicalStochasticDot (H w) (v-w)| := abs_add_le _ _
    _ ≤ 2*‖H (v-w)‖*‖v‖+2*‖H w‖*‖v-w‖ := add_le_add h1 h2
    _ ≤ 2*(‖H‖*‖v-w‖)*‖v‖+2*(‖H‖*‖w‖)*‖v-w‖ := by
      gcongr
    _ = _ := by dsimp [H]; ring

/-- Hessian coefficients vary continuously along every continuous nonzero
frame. -/
theorem continuousOn_reversedCanonicalStochastic_hessian
    {X : Type*} [TopologicalSpace X] {K : Set X} {p : X → ℝ × ℝ}
    (hp : ContinuousOn p K) (hne : ∀ x ∈ K, p x ≠ 0) :
    ContinuousOn (fun x => canonicalPhaseAngleHessian (p x)) K := by
  have hR : ContinuousOn (fun x => canonicalPhaseRadiusSq (p x)^2) K := by
    unfold canonicalPhaseRadiusSq
    exact ((hp.fst.pow 2).add (hp.snd.pow 2)).pow 2
  have hR0 : ∀ x ∈ K, canonicalPhaseRadiusSq (p x)^2 ≠ 0 :=
    fun x hx => pow_ne_zero 2 (canonicalPhaseRadiusSq_pos (hne x hx)).ne'
  have h1 : ContinuousOn (fun x =>
      (-4*(p x).1*(p x).2/canonicalPhaseRadiusSq (p x)^2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2*((p x).1^2-(p x).2^2)/canonicalPhaseRadiusSq (p x)^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) K := by
    fun_prop (disch := assumption)
  have h2 : ContinuousOn (fun x =>
      (2*((p x).1^2-(p x).2^2)/canonicalPhaseRadiusSq (p x)^2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (4*(p x).1*(p x).2/canonicalPhaseRadiusSq (p x)^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) K := by
    fun_prop (disch := assumption)
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ) ℝ).continuous.comp_continuousOn
    (h1.prodMk h2)

/-- A compact regular frame has one finite Hessian norm bound. -/
theorem exists_reversedCanonicalStochasticHessian_compact_bound
    {a b : ℝ} {p : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc a b))
    (hne : ∀ t ∈ Icc a b, p t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b,
      ‖canonicalPhaseAngleHessian (p t)‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_reversedCanonicalStochastic_hessian hp hne)
  exact ⟨max 0 C,le_max_left _ _,fun t ht => (hC t ht).trans (le_max_right _ _)⟩

end SineBetaMom

end
