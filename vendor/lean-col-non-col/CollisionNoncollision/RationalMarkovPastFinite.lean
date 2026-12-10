module

public import CollisionNoncollision.RationalMarkovKernel

/-! Terminal integration for chronological finite rational Markov laws. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E]

def finiteMarkovLastOr : {n : ℕ} → E → (Fin n → E) → E
  | 0, x, _ => x
  | n + 1, _, z => z (Fin.last n)

theorem measurable_finiteMarkovLastOr {n : ℕ} (x : E) :
    Measurable (finiteMarkovLastOr (n := n) x) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply (Fin.last n)

omit [MeasurableSpace E] in
theorem finiteMarkovLastOr_cons {n : ℕ} (x y : E) (z : Fin n → E) :
    finiteMarkovLastOr x (Fin.cons y z : Fin (n + 1) → E) = finiteMarkovLastOr y z := by
  cases n with
  | zero => rfl
  | succ n => exact @Fin.cons_last n (fun _ => E) y z

omit [MeasurableSpace E] in
theorem fin_init_cons {n : ℕ} (y : E) (z : Fin (n + 1) → E) :
    Fin.init (Fin.cons y z : Fin (n + 2) → E) = (Fin.cons y (Fin.init z) : Fin (n + 1) → E) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]

theorem fin_tail_snoc {α : Type*} {n : ℕ} (t : Fin (n + 1) → α) (u : α) :
    Fin.tail (Fin.snoc t u : Fin (n + 2) → α) = (Fin.snoc (Fin.tail t) u : Fin (n + 1) → α) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.tail, Fin.snoc_last]
    exact @Fin.snoc_last (n + 1) (fun _ => α) u t
  · simp only [Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The last chronological observation is integrated against exactly its
last transition. No CK or zero-time identity is required. -/
theorem lintegral_finiteMarkovKernel_snoc (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    {n : ℕ} (s : ℚ≥0) (t : Fin n → ℚ≥0) (u : ℚ≥0) (x : E)
    {F : (Fin n → E) × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (Fin.init z, z (Fin.last n)) ∂finiteMarkovKernel K s (Fin.snoc t u) x) =
      ∫⁻ z, ∫⁻ y, F (z, y) ∂K (u - finiteMarkovLastOr s t) (finiteMarkovLastOr x z)
        ∂finiteMarkovKernel K s t x := by
  have hL : Measurable (fun z : Fin (n + 1) → E => F (Fin.init z, z (Fin.last n))) :=
    hF.comp ((Measurable.of_eval fun j => measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last n)))
  induction n generalizing s x with
  | zero =>
    rw [lintegral_finiteMarkovKernel_succ K s (Fin.snoc t u) x hL]
    simp only [Fin.snoc_zero, finiteMarkovKernel, Kernel.const_apply, lintegral_dirac,
      finiteMarkovLastOr]
    congr 1
    funext y
    congr 1
    exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    let v := Fin.tail t
    have hhead : (Fin.snoc t u : Fin (n + 2) → ℚ≥0) 0 = t 0 :=
      @Fin.snoc_apply_zero (n + 1) (fun _ => ℚ≥0) u t inferInstance
    have htail : (fun j : Fin (n + 1) => (Fin.snoc t u : Fin (n + 2) → ℚ≥0) j.succ) =
        (Fin.snoc v u : Fin (n + 1) → ℚ≥0) := by
      simpa only [Fin.tail_def, v] using fin_tail_snoc t u
    let L : Kernel (Fin (n + 1) → E) E :=
      (K (u - finiteMarkovLastOr s t)).comap (finiteMarkovLastOr x) (measurable_finiteMarkovLastOr x)
    have hG : Measurable (fun z : Fin (n + 1) → E =>
        ∫⁻ y, F (z, y) ∂K (u - finiteMarkovLastOr s t) (finiteMarkovLastOr x z)) :=
      hF.lintegral_kernel_prod_right' (κ := L)
    rw [lintegral_finiteMarkovKernel_succ K s (Fin.snoc t u) x hL,
      lintegral_finiteMarkovKernel_succ K s t x hG, hhead, htail]
    apply lintegral_congr
    intro y
    have hcons : Measurable (fun z : Fin n → E => (Fin.cons y z : Fin (n + 1) → E)) :=
      (measurable_finCons n).comp (measurable_const.prodMk measurable_id)
    have hFy : Measurable (fun p : (Fin n → E) × E => F ((Fin.cons y p.1 : Fin (n + 1) → E), p.2)) :=
      hF.comp ((hcons.comp measurable_fst).prodMk measurable_snd)
    have hEq := ih (t 0) v y hFy
      (hFy.comp ((Measurable.of_eval fun j => measurable_pi_apply j.castSucc).prodMk
        (measurable_pi_apply (Fin.last n))))
    change (∫⁻ z, F (Fin.init (Fin.cons y z : Fin (n + 2) → E), (Fin.cons y z : Fin (n + 2) → E) (Fin.last (n + 1)))
      ∂finiteMarkovKernel K (t 0) (Fin.snoc v u) y) = _
    simp only [fin_init_cons, Fin.cons_last]
    rw [hEq]
    apply lintegral_congr
    intro z
    rw [finiteMarkovLastOr_cons]
    have htlast : finiteMarkovLastOr s t = finiteMarkovLastOr (t 0) v := by
      cases n with
      | zero => rfl
      | succ n => rfl
    rw [htlast]

end
end CollisionNoncollision
