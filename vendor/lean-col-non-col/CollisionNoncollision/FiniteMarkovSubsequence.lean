module

public import CollisionNoncollision.FiniteMarkovKernel

/-! Removing observations from a chronological rational Markov law. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

def markovConsKernel {n : ℕ} (L : Kernel E (Fin n → E)) : Kernel E (Fin (n + 1) → E) :=
  (Kernel.id ×ₖ L).map (fun p : E × (Fin n → E) => Fin.cons p.1 p.2)

instance markovConsKernel_markov {n : ℕ} (L : Kernel E (Fin n → E)) [IsMarkovKernel L] :
    IsMarkovKernel (markovConsKernel L) := Kernel.IsMarkovKernel.map _ (measurable_finCons n)

theorem finiteMarkovKernel_succ_cons (K : ℚ≥0 → Kernel E E) {n : ℕ} (s : ℚ≥0)
    (t : Fin (n + 1) → ℚ≥0) : finiteMarkovKernel K s t =
      markovConsKernel (finiteMarkovKernel K (t 0) (fun j => t j.succ)) ∘ₖ K (t 0 - s) :=
  Kernel.map_comp _ _ _

theorem markovConsKernel_map {n m : ℕ} (L : Kernel E (Fin n → E)) [IsMarkovKernel L]
    (f : (Fin n → E) → (Fin m → E)) (hf : Measurable f) :
    (markovConsKernel L).map (fun x => Fin.cons (x 0) (f (fun j => x j.succ))) =
      markovConsKernel (L.map f) := by
  have hg : Measurable (fun x : Fin (n + 1) → E =>
      (Fin.cons (x 0) (f (fun j => x j.succ)) : Fin (m + 1) → E)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases (measurable_pi_apply 0) (fun j => ?_) i
    exact (measurable_pi_apply j).comp (hf.comp (Measurable.of_eval fun k => measurable_pi_apply k.succ))
  unfold markovConsKernel
  rw [← Kernel.map_comp_right _ (measurable_finCons n) hg]
  have he : (fun x : Fin (n + 1) → E => (Fin.cons (x 0) (f (fun j => x j.succ)) : Fin (m + 1) → E)) ∘
      (fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n + 1) → E)) =
      (fun p : E × (Fin m → E) => (Fin.cons p.1 p.2 : Fin (m + 1) → E)) ∘ Prod.map id f := by
    funext p i
    refine Fin.cases (by simp) (fun j => by simp) i
  rw [he, Kernel.map_comp_right _ (measurable_id.prodMap hf) (measurable_finCons m)]
  rw [← Kernel.map_prod_map _ _ measurable_id hf, Kernel.map_id]

theorem finiteMarkovKernel_map_empty (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin n → ℚ≥0) (e : Fin 0 → Fin n) :
    (finiteMarkovKernel K s t).map (fun x => x ∘ e) =
      finiteMarkovKernel K s (t ∘ e) := by
  have he : (fun x : Fin n → E => x ∘ e) = fun _ => (Fin.elim0 : Fin 0 → E) := by
    funext x i
    exact i.elim0
  rw [he]
  ext x
  rw [Kernel.map_apply _ measurable_const, Measure.map_const, measure_univ, one_smul]
  rfl

theorem finiteMarkovKernel_map_tail_eq (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (s : ℚ≥0) (t : Fin (n + 1) → ℚ≥0) (ht : Monotone t)
    (hs : ∀ i, s ≤ t i) :
    (finiteMarkovKernel K s t).map (fun x => fun j : Fin n => x j.succ) =
      finiteMarkovKernel K s (fun j => t j.succ) := by
  rw [finiteMarkovKernel_map_tail]
  exact finiteMarkovKernel_comp_anchor K hK (hs 0) _ (fun i => ht (Fin.zero_le i.succ))


/-- Every increasing subsequence has its own chronological finite law.
The proof deletes omitted leading observations and keeps retained heads. -/
theorem finiteMarkovKernel_map_subsequence (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (s : ℚ≥0) (t : Fin n → ℚ≥0) (ht : Monotone t) (hs : ∀ i, s ≤ t i)
    {m : ℕ} (e : Fin m → Fin n) (he : StrictMono e) :
    (finiteMarkovKernel K s t).map (fun x => x ∘ e) = finiteMarkovKernel K s (t ∘ e) := by
  induction n generalizing m s with
  | zero =>
    cases m with
    | zero => exact finiteMarkovKernel_map_empty K s t e
    | succ m => exact (e 0).elim0
  | succ n ih =>
    cases m with
    | zero => exact finiteMarkovKernel_map_empty K s t e
    | succ m =>
      have htail : Measurable (fun x : Fin (n + 1) → E => fun j : Fin n => x j.succ) :=
        Measurable.of_eval fun j => measurable_pi_apply j.succ
      have htTail : Monotone (fun j : Fin n => t j.succ) := ht.comp Fin.strictMono_succ.monotone
      by_cases hhead : e 0 = 0
      · have hne (j : Fin m) : e j.succ ≠ 0 := by
          have hh := he (show (0 : Fin (m + 1)) < j.succ from Nat.zero_lt_succ _)
          rw [hhead] at hh
          exact ne_of_gt hh
        let e' (j : Fin m) : Fin n := (e j.succ).pred (hne j)
        have heq (j : Fin m) : (e' j).succ = e j.succ := Fin.succ_pred _ _
        have he' : StrictMono e' := by
          intro i j hij
          have hh := he (Fin.succ_lt_succ_iff.mpr hij)
          rw [← heq i, ← heq j] at hh
          exact Fin.succ_lt_succ_iff.mp hh
        have hmap : (fun x : Fin (n + 1) → E => x ∘ e) =
            fun x => Fin.cons (x 0) ((fun j => x j.succ) ∘ e') := by
          funext x j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp only [Function.comp_apply, hhead, Fin.cons_zero]
          · simp only [Function.comp_apply, Fin.cons_succ, heq]
        have htime : ((fun j : Fin n => t j.succ) ∘ e') = (fun j : Fin m => t (e j.succ)) := by
          funext j
          exact congrArg t (heq j)
        have hright : finiteMarkovKernel K s (t ∘ e) =
            markovConsKernel (finiteMarkovKernel K (t 0) ((fun j => t j.succ) ∘ e')) ∘ₖ K (t 0 - s) := by
          rw [htime]
          simpa only [Function.comp_apply, hhead] using finiteMarkovKernel_succ_cons K s (t ∘ e)
        rw [hright, finiteMarkovKernel_succ_cons, Kernel.map_comp, hmap]
        rw [markovConsKernel_map _ (fun x : Fin n → E => x ∘ e')
          (Measurable.of_eval fun j => measurable_pi_apply (e' j))]
        rw [ih (t 0) (fun j => t j.succ) htTail (fun j => ht (Fin.zero_le j.succ)) e' he']
      · have hne (j : Fin (m + 1)) : e j ≠ 0 :=
          ne_of_gt ((Fin.pos_iff_ne_zero.mpr hhead).trans_le (he.monotone (Fin.zero_le j)))
        let e' (j : Fin (m + 1)) : Fin n := (e j).pred (hne j)
        have heq (j : Fin (m + 1)) : (e' j).succ = e j := Fin.succ_pred _ _
        have he' : StrictMono e' := by
          intro i j hij
          have hh := he hij
          rw [← heq i, ← heq j] at hh
          exact Fin.succ_lt_succ_iff.mp hh
        have hmap : (fun x : Fin (n + 1) → E => x ∘ e) =
            (fun x : Fin n → E => x ∘ e') ∘ (fun x => fun j : Fin n => x j.succ) := by
          funext x j
          simp only [Function.comp_apply, heq]
        have htime : ((fun j : Fin n => t j.succ) ∘ e') = t ∘ e := by
          funext j
          simp only [Function.comp_apply, heq]
        have hsel : Measurable (fun x : Fin n → E => x ∘ e') :=
          Measurable.of_eval fun j => measurable_pi_apply (e' j)
        rw [hmap, Kernel.map_comp_right _ htail hsel, finiteMarkovKernel_map_tail_eq K hK s t ht hs]
        rw [ih s (fun j => t j.succ) htTail (fun j => hs j.succ) e' he', htime]


/-- Every individual observation has exactly its elapsed-time transition law. -/
theorem finiteMarkovKernel_map_coordinate (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (s : ℚ≥0) (t : Fin n → ℚ≥0) (ht : Monotone t) (hs : ∀ i, s ≤ t i)
    (i : Fin n) : (finiteMarkovKernel K s t).map (fun x => x i) = K (t i - s) := by
  let e : Fin 1 → Fin n := fun _ => i
  have he : StrictMono e := by
    intro a b hab
    have hh : a = b := Subsingleton.elim _ _
    exact (not_lt_of_ge hh.ge hab).elim
  have hsub := finiteMarkovKernel_map_subsequence K hK s t ht hs e he
  have hm : Measurable (fun x : Fin n → E => x ∘ e) :=
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  have hh := congrArg (fun L : Kernel E (Fin 1 → E) => L.map (fun x => x 0)) hsub
  rw [← Kernel.map_comp_right _ hm (measurable_pi_apply 0), finiteMarkovKernel_map_zero] at hh
  exact hh

end
end CollisionNoncollision
