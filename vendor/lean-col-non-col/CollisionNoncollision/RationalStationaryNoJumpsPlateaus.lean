module

public import CollisionNoncollision.CoreCalculus
public import CollisionNoncollision.LogarithmicCutoff
public import CollisionNoncollision.CapacityBasics

/-! Smooth core plateaus separating two scalar ranges of a continuous core probe. -/

@[expose] public section
namespace CollisionNoncollision
open Filter MeasureTheory Set Function
open scoped Topology ContDiff ENNReal
noncomputable section

def crossingScalarTransition (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

theorem crossingScalarTransition_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (crossingScalarTransition a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem crossingScalarTransition_mem_Icc (a b x : ℝ) :
    crossingScalarTransition a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem crossingScalarTransition_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    crossingScalarTransition a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem crossingScalarTransition_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    crossingScalarTransition a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < b - a)).mpr (by linarith))

theorem crossingScalarTransition_deriv_bound {a b : ℝ} (hab : a < b) :
    ∃ D : ℝ, ∀ x, |deriv (crossingScalarTransition a b) x| ≤ D := by
  obtain ⟨M, _, hM⟩ := exists_smoothTransition_deriv_bound
  refine ⟨M / (b - a), fun x => ?_⟩
  have hlin : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const _
  have hd := ((Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt.comp x hlin).deriv
  change |deriv (Real.smoothTransition ∘ fun x : ℝ => (x - a) / (b - a)) x| ≤ _
  rw [hd, abs_mul, abs_of_pos (by positivity : 0 < 1 / (b - a))]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_right (hM _) (by positivity : 0 ≤ (b - a)⁻¹)

theorem exists_separated_core_crossing_plateaus {μ : Law} (p : Core μ)
    (hp : Continuous p.val) {a b : ℝ} (hab : a < b) :
    ∃ f g : Core μ, Continuous f.val ∧ Continuous g.val ∧
      (∀ θ, f.val θ ∈ Icc (0 : ℝ) 1) ∧ (∀ θ, g.val θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ θ, p.val θ < a → f.val θ = 1) ∧
      (∀ θ, b < p.val θ → g.val θ = 1) ∧
      ∃ U : Set Configuration, IsOpen U ∧
        (∀ θ ∈ U, f.val θ = 0) ∧ tsupport g.val ⊆ U := by
  let c := (2 * a + b) / 3
  let d := (a + 2 * b) / 3
  have hac : a < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  obtain ⟨D₁, hD₁⟩ := crossingScalarTransition_deriv_bound hac
  obtain ⟨D₂, hD₂⟩ := crossingScalarTransition_deriv_bound hdb
  have hfCore : IsCore μ (fun θ => 1 - crossingScalarTransition a c (p.val θ)) :=
    (isCore_const μ 1).sub (p.property.comp (crossingScalarTransition_contDiff a c) hD₁)
  have hgCore : IsCore μ (crossingScalarTransition d b ∘ p.val) :=
    p.property.comp (crossingScalarTransition_contDiff d b) hD₂
  let f : Core μ := ⟨fun θ => 1 - crossingScalarTransition a c (p.val θ), hfCore⟩
  let g : Core μ := ⟨crossingScalarTransition d b ∘ p.val, hgCore⟩
  refine ⟨f, g, continuous_const.sub ((crossingScalarTransition_contDiff a c).continuous.comp hp),
    (crossingScalarTransition_contDiff d b).continuous.comp hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    have h := crossingScalarTransition_mem_Icc a c (p.val θ)
    exact ⟨by dsimp [f]; linarith [h.2], by dsimp [f]; linarith [h.1]⟩
  · intro θ
    exact crossingScalarTransition_mem_Icc d b (p.val θ)
  · intro θ hθ
    change 1 - crossingScalarTransition a c (p.val θ) = 1
    rw [crossingScalarTransition_zero hac hθ.le, sub_zero]
  · intro θ hθ
    exact crossingScalarTransition_one hdb hθ.le
  · refine ⟨{θ | c < p.val θ}, isOpen_lt continuous_const hp, ?_, ?_⟩
    · intro θ hθ
      change 1 - crossingScalarTransition a c (p.val θ) = 0
      rw [crossingScalarTransition_one hac hθ.le, sub_self]
    · have hSupp : support g.val ⊆ {θ | d ≤ p.val θ} := by
        intro θ hθ
        by_contra hn
        exact hθ (crossingScalarTransition_zero hdb (not_le.mp hn).le)
      have hClosed : IsClosed {θ | d ≤ p.val θ} := isClosed_le continuous_const hp
      intro θ hθ
      exact hcd.trans_le ((closure_minimal hSupp hClosed) hθ)

end
end CollisionNoncollision
