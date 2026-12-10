module

public import CollisionNoncollision.RationalMarkovPastFinite

/-! Arbitrary chronological tuple marginals of the exact rational skeleton. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ProbabilityTheory ENNReal NNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- Any strictly chronological observation tuple has the original finite Markov law. -/
theorem rationalMarkovKernel_map_tuple (K : ℚ≥0 → Kernel E E) [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (t : Fin n → ℚ≥0) (ht : StrictMono t) (x : E) :
    (rationalMarkovKernel K hK x).map (fun ω => fun i => ω (t i)) = finiteMarkovKernel K 0 t x := by
  let I : Finset ℚ≥0 := Finset.univ.image t
  let j (i : Fin n) : I := ⟨t i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let e (i : Fin n) : Fin I.card := (I.orderIsoOfFin rfl).symm (j i)
  have he : StrictMono e := by
    intro i k hik
    exact (I.orderIsoOfFin rfl).symm.strictMono (ht hik)
  have htime : (I.orderEmbOfFin rfl) ∘ e = t := by
    funext i
    exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply (j i))
  let select (z : I → E) := fun i : Fin n => z (j i)
  have hselect : Measurable select := Measurable.of_eval fun i => measurable_pi_apply (j i)
  have hfinite := rationalMarkovKernel_finite_law K hK x I
  have hmap := congrArg (fun ν : Measure (I → E) => ν.map select) hfinite
  rw [Measure.map_map hselect (Finset.measurable_restrict I),
    Kernel.map_apply _ (measurable_rationalTimeRelabel I),
    Measure.map_map hselect (measurable_rationalTimeRelabel I)] at hmap
  have hsub := finiteMarkovKernel_map_subsequence K hK 0 (I.orderEmbOfFin rfl)
    (I.orderEmbOfFin rfl).monotone (fun _ => bot_le) e he
  rw [htime] at hsub
  have hsel : Measurable (fun z : Fin I.card → E => z ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hfun : select ∘ rationalTimeRelabel I = (fun z : Fin I.card → E => z ∘ e) := rfl
  rw [hfun, ← Kernel.map_apply _ hsel, hsub] at hmap
  exact hmap

/-- Terminal conditional integration for every finite chronological past tuple
whose last observation is the conditioning time. -/
theorem lintegral_rationalMarkovKernel_tuple_future (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    {n : ℕ} (t : Fin (n + 1) → ℚ≥0) (ht : StrictMono t) {r s : ℚ≥0}
    (htr : t (Fin.last n) = r) (hs : 0 < s) (x : E)
    {F : (Fin (n + 1) → E) × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F ((fun i => ω (t i)), ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω, (∫⁻ y, F ((fun i => ω (t i)), y) ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  let t' : Fin (n + 2) → ℚ≥0 := Fin.snoc t (r + s)
  have ht' : StrictMono t' := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij; exact (lt_irrefl _ hij).elim
      · intro _
        simp only [t', Fin.snoc_castSucc, Fin.snoc_last]
        have hir := (ht.monotone (Fin.le_last i)).trans_eq htr
        exact hir.trans_lt (lt_add_of_pos_right r hs)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij; exact (not_lt_of_ge (Fin.le_last j.castSucc) hij).elim
      · intro hij
        simp only [t', Fin.snoc_castSucc]
        exact ht (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hMap := rationalMarkovKernel_map_tuple K hK t' ht' x
  have hPast := rationalMarkovKernel_map_tuple K hK t ht x
  have hZ : Measurable (fun z : Fin (n + 2) → E => F (Fin.init z, z (Fin.last (n + 1)))) :=
    hF.comp ((Measurable.of_eval fun i => measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _))
  have hMeasPast : Measurable (fun ω : ℚ≥0 → E => fun i => ω (t i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (t i)
  let L : Kernel (Fin (n + 1) → E) E := (K s).comap (fun z => z (Fin.last n)) (measurable_pi_apply _)
  have hG : Measurable (fun z : Fin (n + 1) → E => ∫⁻ y, F (z, y) ∂K s (z (Fin.last n))) :=
    hF.lintegral_kernel_prod_right' (κ := L)
  have hSnoc := lintegral_finiteMarkovKernel_snoc K 0 t (r + s) x hF
  have hgap : r + s - finiteMarkovLastOr 0 t = s := by
    change r + s - t (Fin.last n) = s
    rw [htr, add_tsub_cancel_left]
  rw [hgap] at hSnoc
  have hLeft : (∫⁻ z, F (Fin.init z, z (Fin.last (n + 1))) ∂finiteMarkovKernel K 0 t' x) =
      ∫⁻ ω, F ((fun i => ω (t i)), ω (r + s)) ∂rationalMarkovKernel K hK x := by
    rw [← hMap, lintegral_map hZ (Measurable.of_eval fun i => measurable_pi_apply (t' i))]
    apply lintegral_congr
    intro ω
    congr 1
    apply Prod.ext
    · funext i
      exact congrArg ω (Fin.snoc_castSucc _ _ i)
    · exact congrArg ω (Fin.snoc_last _ _)
  rw [hLeft] at hSnoc
  simp only [finiteMarkovLastOr] at hSnoc
  rw [← hPast, lintegral_map hG hMeasPast] at hSnoc
  simpa only [finiteMarkovLastOr, htr] using hSnoc

end
end CollisionNoncollision
