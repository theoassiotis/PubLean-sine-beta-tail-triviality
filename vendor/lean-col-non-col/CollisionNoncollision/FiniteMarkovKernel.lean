module

public import CollisionNoncollision.ProjectiveKernel
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Chronological finite Markov laws. Every transition assumption is scoped
to nonnegative rational times, including the original time zero. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

theorem measurable_finCons (n : ℕ) :
    Measurable (fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n + 1) → E)) := by
  apply Measurable.of_eval
  intro i
  exact Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

/-- Successive rational gaps, with each sampled state retained in the output.
The empty tuple law has mass one, independently of the starting state. -/
def finiteMarkovKernel (K : ℚ≥0 → Kernel E E) : {n : ℕ} → ℚ≥0 → (Fin n → ℚ≥0) → Kernel E (Fin n → E)
  | 0, _, _ => Kernel.const E (Measure.dirac Fin.elim0)
  | n + 1, s, t =>
    (((Kernel.id ×ₖ finiteMarkovKernel K (t 0) (fun j => t j.succ)) ∘ₖ K (t 0 - s))).map
      (fun p : E × (Fin n → E) => Fin.cons p.1 p.2)

instance finiteMarkovKernel_markov (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin n → ℚ≥0) : IsMarkovKernel (finiteMarkovKernel K s t) := by
  induction n generalizing s with
  | zero => change IsMarkovKernel (Kernel.const E (Measure.dirac Fin.elim0)); infer_instance
  | succ n ih =>
    let := ih (t 0) (fun j => t j.succ)
    exact Kernel.IsMarkovKernel.map _ (measurable_finCons n)

theorem finiteMarkovKernel_succ (K : ℚ≥0 → Kernel E E) {n : ℕ} (s : ℚ≥0)
    (t : Fin (n + 1) → ℚ≥0) :
    finiteMarkovKernel K s t =
      (((Kernel.id ×ₖ finiteMarkovKernel K (t 0) (fun j => t j.succ)) ∘ₖ K (t 0 - s))).map
        (fun p : E × (Fin n → E) => Fin.cons p.1 p.2) := rfl

/-- The first coordinate has exactly the first transition law. -/
theorem finiteMarkovKernel_map_zero (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin (n + 1) → ℚ≥0) :
    (finiteMarkovKernel K s t).map (fun x => x 0) = K (t 0 - s) := by
  rw [finiteMarkovKernel_succ, ← Kernel.map_comp_right _ (measurable_finCons n) (measurable_pi_apply 0)]
  change (((Kernel.id ×ₖ finiteMarkovKernel K (t 0) (fun j => t j.succ)) ∘ₖ K (t 0 - s))).map Prod.fst = _
  rw [Kernel.map_comp, ← Kernel.fst_eq, Kernel.fst_prod, Kernel.id_comp]

/-- Discarding the first observation leaves the remaining chain composed
with the first transition; no semigroup identity is needed for this formula. -/
theorem finiteMarkovKernel_map_tail (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin (n + 1) → ℚ≥0) :
    (finiteMarkovKernel K s t).map (fun x => fun j : Fin n => x j.succ) =
      finiteMarkovKernel K (t 0) (fun j => t j.succ) ∘ₖ K (t 0 - s) := by
  have htail : Measurable (fun x : Fin (n + 1) → E => fun j : Fin n => x j.succ) :=
    Measurable.of_eval fun j => measurable_pi_apply j.succ
  rw [finiteMarkovKernel_succ, ← Kernel.map_comp_right _ (measurable_finCons n) htail]
  change (((Kernel.id ×ₖ finiteMarkovKernel K (t 0) (fun j => t j.succ)) ∘ₖ K (t 0 - s))).map Prod.snd = _
  rw [Kernel.map_comp, ← Kernel.snd_eq, Kernel.snd_prod]

/-- Moving the anchor earlier only prepends its transition. Rational CK
merges the first two gaps; all timestamps stay in the original skeleton. -/
theorem finiteMarkovKernel_comp_anchor (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} {r s : ℚ≥0} (hrs : r ≤ s) (t : Fin n → ℚ≥0) (ht : ∀ i, s ≤ t i) :
    finiteMarkovKernel K s t ∘ₖ K (s - r) = finiteMarkovKernel K r t := by
  cases n with
  | zero => exact Kernel.const_comp' _ _
  | succ n =>
    rw [finiteMarkovKernel_succ, finiteMarkovKernel_succ, Kernel.map_comp]
    rw [Kernel.comp_assoc]
    have he : (s - r) + (t 0 - s) = t 0 - r := by
      rw [add_comm]
      exact tsub_add_tsub_cancel (ht 0) hrs
    rw [← hK, he]
    exact (Kernel.map_comp _ _ _).symm


/-- The chronological finite law is the actual iterated transition integral. -/
theorem lintegral_finiteMarkovKernel_succ (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin (n + 1) → ℚ≥0) (x : E)
    {F : (Fin (n + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂finiteMarkovKernel K s t x) =
      ∫⁻ y, ∫⁻ z, F (Fin.cons y z)
        ∂finiteMarkovKernel K (t 0) (fun j => t j.succ) y ∂K (t 0 - s) x := by
  have hm : Measurable (fun p : E × (Fin n → E) => F (Fin.cons p.1 p.2)) :=
    hF.comp (measurable_finCons n)
  rw [finiteMarkovKernel_succ, Kernel.lintegral_map _ (measurable_finCons n) x hF,
    Kernel.lintegral_comp _ _ _ hm]
  apply lintegral_congr
  intro y
  exact Kernel.lintegral_id_prod hm _ y

end
end CollisionNoncollision
