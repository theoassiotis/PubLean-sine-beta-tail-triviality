module

public import CollisionNoncollision.FiniteMarkovSubsequence
public import Mathlib.Data.Finset.Sort

/-! Consistent finite marginals of a pointwise rational transition semigroup. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Transfer a chronologically ordered tuple back to its timestamp labels. -/
def rationalTimeRelabel (I : Finset ℚ≥0) (x : Fin I.card → E) (i : I) : E :=
  x ((I.orderIsoOfFin rfl).symm i)

theorem measurable_rationalTimeRelabel (I : Finset ℚ≥0) :
    Measurable (rationalTimeRelabel (E := E) I) :=
  Measurable.of_eval fun i => measurable_pi_apply ((I.orderIsoOfFin rfl).symm i)

/-- The finite timestamp law is the iterated kernel law, sorted once and
then relabelled by the original rational timestamps. -/
def rationalFiniteMarginal (K : ℚ≥0 → Kernel E E) (I : Finset ℚ≥0) : Kernel E (I → E) :=
  (finiteMarkovKernel K 0 (I.orderEmbOfFin rfl)).map (rationalTimeRelabel I)

instance rationalFiniteMarginal_markov (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (I : Finset ℚ≥0) : IsMarkovKernel (rationalFiniteMarginal K I) :=
  Kernel.IsMarkovKernel.map _ (measurable_rationalTimeRelabel I)

/-- Exact finite-set marginal consistency, including the empty target set. -/
theorem rationalFiniteMarginal_map_restrict (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {I J : Finset ℚ≥0} (hJI : J ⊆ I) :
    (rationalFiniteMarginal K I).map (Finset.restrict₂ (π := fun _ : ℚ≥0 => E) hJI) =
      rationalFiniteMarginal K J := by
  let incl (j : J) : I := ⟨j.val, hJI j.property⟩
  let e (j : Fin J.card) : Fin I.card := (I.orderIsoOfFin rfl).symm (incl (J.orderIsoOfFin rfl j))
  have he : StrictMono e := by
    intro i j hij
    apply (I.orderIsoOfFin rfl).symm.strictMono
    exact (J.orderIsoOfFin rfl).strictMono hij
  have htime : (I.orderEmbOfFin rfl) ∘ e = J.orderEmbOfFin rfl := by
    funext j
    exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply (incl (J.orderIsoOfFin rfl j)))
  have hsub := finiteMarkovKernel_map_subsequence K hK 0 (I.orderEmbOfFin rfl)
    (I.orderEmbOfFin rfl).monotone (fun _ => bot_le) e he
  rw [htime] at hsub
  have hsel : Measurable (fun x : Fin I.card → E => x ∘ e) :=
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  have hfunc : (Finset.restrict₂ (π := fun _ : ℚ≥0 => E) hJI) ∘ rationalTimeRelabel I =
      rationalTimeRelabel J ∘ (fun x : Fin I.card → E => x ∘ e) := by
    funext x j
    change x ((I.orderIsoOfFin rfl).symm (incl j)) =
      x (e ((J.orderIsoOfFin rfl).symm j))
    simp only [e, (J.orderIsoOfFin rfl).apply_symm_apply]
  unfold rationalFiniteMarginal
  rw [← Kernel.map_comp_right _ (measurable_rationalTimeRelabel I) (Finset.measurable_restrict₂ hJI),
    ← hsub, ← Kernel.map_comp_right _ hsel (measurable_rationalTimeRelabel J), hfunc]

/-- The finite rational laws are a genuine projective kernel family. -/
theorem isProjectiveKernelFamily_rationalFiniteMarginal (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) :
    IsProjectiveKernelFamily (rationalFiniteMarginal K) := by
  intro x I J hJI
  have he := congrArg (fun L : Kernel E (J → E) => L x)
    (rationalFiniteMarginal_map_restrict K hK hJI)
  have hm : Measurable (Finset.restrict₂ (π := fun _ : ℚ≥0 => E) hJI) :=
    Finset.measurable_restrict₂ hJI
  rw [Kernel.map_apply _ hm] at he
  exact he.symm

/-- Each labelled finite marginal retains the original transition kernel. -/
theorem rationalFiniteMarginal_map_coordinate (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (I : Finset ℚ≥0) (i : I) :
    (rationalFiniteMarginal K I).map (fun x => x i) = K i.val := by
  unfold rationalFiniteMarginal
  rw [← Kernel.map_comp_right _ (measurable_rationalTimeRelabel I) (measurable_pi_apply i)]
  have he : (fun x : I → E => x i) ∘ rationalTimeRelabel I =
      fun x : Fin I.card → E => x ((I.orderIsoOfFin rfl).symm i) := rfl
  rw [he, finiteMarkovKernel_map_coordinate K hK 0 (I.orderEmbOfFin rfl)
    (I.orderEmbOfFin rfl).monotone (fun _ => bot_le)]
  have htime : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm i) = i.val :=
    congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply i)
  rw [htime, tsub_zero]

end
end CollisionNoncollision
