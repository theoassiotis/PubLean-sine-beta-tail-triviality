module

public import CollisionNoncollision.RationalMarkovFamily

/-! The rational skeleton of a pointwise rational Markov semigroup. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

variable (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)

/-- A measurable law on all nonnegative rational observations, with the
chronological finite laws furnished by the original transition kernels. -/
def rationalMarkovKernel : Kernel E (ℚ≥0 → E) :=
  projectiveKernel (rationalFiniteMarginal K) (isProjectiveKernelFamily_rationalFiniteMarginal K hK)

instance rationalMarkovKernel_markov : IsMarkovKernel (rationalMarkovKernel K hK) :=
  projectiveKernel_markov _ _

/-- The full skeleton's finite marginal is exactly its sorted iterated law. -/
theorem rationalMarkovKernel_map_finite (I : Finset ℚ≥0) :
    (rationalMarkovKernel K hK).map I.restrict = rationalFiniteMarginal K I := by
  ext1 x
  rw [Kernel.map_apply _ (Finset.measurable_restrict I)]
  exact projectiveKernel_map_restrict (rationalFiniteMarginal K)
    (isProjectiveKernelFamily_rationalFiniteMarginal K hK) x I

theorem rationalMarkovKernel_finite_law (x : E) (I : Finset ℚ≥0) :
    (rationalMarkovKernel K hK x).map I.restrict =
      ((finiteMarkovKernel K 0 (I.orderEmbOfFin rfl)).map (rationalTimeRelabel I)) x :=
  projectiveKernel_map_restrict (rationalFiniteMarginal K)
    (isProjectiveKernelFamily_rationalFiniteMarginal K hK) x I

/-- The one-coordinate marginal is the supplied rational transition kernel. -/
theorem rationalMarkovKernel_map_coordinate (q : ℚ≥0) :
    (rationalMarkovKernel K hK).map (fun ω => ω q) = K q := by
  let I : Finset ℚ≥0 := {q}
  let i : I := ⟨q, Finset.mem_singleton_self q⟩
  have hmI : Measurable (I.restrict : (ℚ≥0 → E) → (I → E)) := Finset.measurable_restrict I
  have he := congrArg (fun L : Kernel E (I → E) => L.map (fun x => x i))
    (rationalMarkovKernel_map_finite K hK I)
  rw [← Kernel.map_comp_right _ hmI (measurable_pi_apply i), rationalFiniteMarginal_map_coordinate K hK] at he
  exact he

theorem rationalMarkovKernel_coordinate_law (x : E) (q : ℚ≥0) :
    (rationalMarkovKernel K hK x).map (fun ω => ω q) = K q x := by
  rw [← Kernel.map_apply _ (measurable_pi_apply q), rationalMarkovKernel_map_coordinate K hK]

/-- Identity at zero retains the deterministic original starting state. -/
theorem rationalMarkovKernel_starts (h0 : K 0 = Kernel.id) (x : E) :
    ∀ᵐ ω ∂rationalMarkovKernel K hK x, ω 0 = x := by
  have he := rationalMarkovKernel_coordinate_law K hK x 0
  rw [h0, Kernel.id_apply] at he
  have hae : ∀ᵐ y ∂(rationalMarkovKernel K hK x).map (fun ω => ω 0), y = x := by
    rw [he]
    simp
  exact ae_of_ae_map (measurable_pi_apply (0 : ℚ≥0)).aemeasurable hae

end
end CollisionNoncollision
