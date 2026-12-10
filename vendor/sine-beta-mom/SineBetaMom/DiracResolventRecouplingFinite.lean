module

public import SineBetaMom.FiniteJacobiDiracTracePath
public import SineBetaMom.FiniteJacobiModifiedLaw

@[expose] public section

open MeasureTheory

namespace SineBetaMom

private theorem measurable_finiteJacobiWalk_of_coefficients
    {Ω : Type*} [MeasurableSpace Ω] {γ : Ω → ℕ → ℂ}
    (hγ : ∀ j, Measurable (fun ω => γ ω j)) (k : ℕ) :
    Measurable (fun ω => finiteJacobiWalk (γ ω) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hV : Measurable finiteJacobiV := by unfold finiteJacobiV cjAffineIncrement; fun_prop
    have hW : Measurable finiteJacobiW := by unfold finiteJacobiW cjAffineIncrement; fun_prop
    exact (ih.fst.add ((hV.comp (hγ k)).mul ih.snd)).prodMk
      ((measurable_const.add (hW.comp (hγ k))).mul ih.snd)

/-- The step path and its terminal endpoint are measurable in the row
and time when each finite walk coefficient is measurable. -/
theorem measurable_finiteJacobiDiracPath_of_coefficients
    {Ω : Type*} [MeasurableSpace Ω] {γ : Ω → ℕ → ℂ}
    (hγ : ∀ j, Measurable (fun ω => γ ω j)) (N : ℕ) :
    Measurable (fun p : Ω × ℝ => (finiteJacobiDiracPath (γ p.1) N).x p.2) ∧
    Measurable (fun p : Ω × ℝ => (finiteJacobiDiracPath (γ p.1) N).y p.2) ∧
    Measurable (fun ω : Ω => (finiteJacobiDiracPath (γ ω) N).endpoint) := by
  have hWalk : Measurable (fun p : Ω × ℕ => finiteJacobiWalk (γ p.1) p.2) :=
    measurable_from_prod_countable_left (measurable_finiteJacobiWalk_of_coefficients hγ)
  have hJoint : Measurable
      (fun p : Ω × ℝ => finiteJacobiWalk (γ p.1) (finiteJacobiCellIndex N p.2)) :=
    hWalk.comp (measurable_fst.prodMk ((measurable_finiteJacobiCellIndex N).comp measurable_snd))
  exact ⟨hJoint.fst,hJoint.snd,(measurable_finiteJacobiWalk_of_coefficients hγ N).fst⟩

end SineBetaMom

end
