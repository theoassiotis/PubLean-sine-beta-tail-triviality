module

public import CollisionNoncollision.RationalMarkovPastMarginal

/-! Exact deterministic future restart of the full rational skeleton law. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E]

def rationalMarkovShift (r : ℚ≥0) (ω : ℚ≥0 → E) : ℚ≥0 → E := fun q => ω (r + q)

theorem measurable_rationalMarkovShift (r : ℚ≥0) : Measurable (rationalMarkovShift (E := E) r) :=
  Measurable.of_eval fun q => measurable_pi_apply (r + q)

/-- Translating the anchor and all observations retains every successive gap. -/
theorem finiteMarkovKernel_add_shift (K : ℚ≥0 → Kernel E E) {n : ℕ}
    (r s : ℚ≥0) (t : Fin n → ℚ≥0) :
    finiteMarkovKernel K (r + s) (fun i => r + t i) = finiteMarkovKernel K s t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [finiteMarkovKernel_succ, finiteMarkovKernel_succ]
    simp only [add_tsub_add_eq_tsub_left]
    rw [ih]

variable [StandardBorelSpace E] [Nonempty E]

theorem rationalMarkovKernel_map_tuple_kernel (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (t : Fin n → ℚ≥0) (ht : StrictMono t) :
    (rationalMarkovKernel K hK).map (fun ω => fun i => ω (t i)) = finiteMarkovKernel K 0 t := by
  ext1 x
  rw [Kernel.map_apply _ (Measurable.of_eval fun i => measurable_pi_apply (t i))]
  exact rationalMarkovKernel_map_tuple K hK t ht x

/-- Every finite marginal of the shifted skeleton is the fresh finite law
mixed against the original elapsed-time transition. -/
theorem rationalMarkovShift_map_finite (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) (I : Finset ℚ≥0) :
    ((rationalMarkovKernel K hK).map (rationalMarkovShift r)).map I.restrict =
      rationalFiniteMarginal K I ∘ₖ K r := by
  let t : Fin I.card → ℚ≥0 := I.orderEmbOfFin rfl
  let v : Fin I.card → ℚ≥0 := fun i => r + t i
  have hv : StrictMono v := by
    intro i j hij
    exact add_lt_add_right ((I.orderEmbOfFin rfl).strictMono hij) r
  have hmTuple : Measurable (fun ω : ℚ≥0 → E => fun i => ω (v i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (v i)
  have hfunc : I.restrict ∘ rationalMarkovShift (E := E) r =
      rationalTimeRelabel I ∘ (fun ω => fun i => ω (v i)) := by
    funext ω i
    change ω (r + i.val) = ω (r + t ((I.orderIsoOfFin rfl).symm i))
    congr 2
    exact (congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply i)).symm
  rw [← Kernel.map_comp_right _ (measurable_rationalMarkovShift r) (Finset.measurable_restrict I),
    hfunc, Kernel.map_comp_right _ hmTuple (measurable_rationalTimeRelabel I),
    rationalMarkovKernel_map_tuple_kernel K hK v hv]
  have hAnchor : finiteMarkovKernel K 0 v = finiteMarkovKernel K 0 t ∘ₖ K r := by
    have h := finiteMarkovKernel_comp_anchor K hK (r := 0) (s := r) (by positivity) v
      (fun i => le_add_of_nonneg_right (show 0 ≤ t i from zero_le))
    simp only [tsub_zero] at h
    rw [show finiteMarkovKernel K r v = finiteMarkovKernel K 0 t from by
      simpa only [add_zero] using finiteMarkovKernel_add_shift K r 0 t] at h
    exact h.symm
  rw [hAnchor, Kernel.map_comp]
  rfl

/-- The full future skeleton has exactly the mixture of fresh laws at its
elapsed-time state, for every time and every initial state. -/
theorem rationalMarkovKernel_map_shift (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) :
    (rationalMarkovKernel K hK).map (rationalMarkovShift r) = rationalMarkovKernel K hK ∘ₖ K r := by
  ext1 x
  let M (I : Finset ℚ≥0) := (rationalFiniteMarginal K I ∘ₖ K r) x
  have hLeft : IsProjectiveLimit (((rationalMarkovKernel K hK).map (rationalMarkovShift r)) x) M := by
    intro I
    rw [← Kernel.map_apply _ (Finset.measurable_restrict I), rationalMarkovShift_map_finite K hK r I]
  have hRight : IsProjectiveLimit ((rationalMarkovKernel K hK ∘ₖ K r) x) M := by
    intro I
    rw [← Kernel.map_apply _ (Finset.measurable_restrict I), Kernel.map_comp,
      rationalMarkovKernel_map_finite K hK I]
  exact hLeft.unique hRight

theorem rationalMarkovKernel_shift_law (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) (x : E) :
    (rationalMarkovKernel K hK x).map (rationalMarkovShift r) =
      (K r x).bind (rationalMarkovKernel K hK) := by
  rw [← Kernel.map_apply _ (measurable_rationalMarkovShift r), rationalMarkovKernel_map_shift K hK r,
    Kernel.comp_apply]

end
end CollisionNoncollision
