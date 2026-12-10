module

public import CollisionNoncollision.ProperTransitionComposition
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.NNRat.Encodable

/-! One invariant Borel exceptional set suffices for the full
nonnegative rational form semigroup. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology ProbabilityTheory

noncomputable section

def rationalNNReal (q : ℚ≥0) : ℝ≥0 :=
  ⟨((q : ℚ) : ℝ), by exact_mod_cast q.property⟩

@[simp] theorem rationalNNReal_zero : rationalNNReal 0 = 0 := by
  apply Subtype.ext
  simp [rationalNNReal]

@[simp] theorem rationalNNReal_add (s t : ℚ≥0) :
    rationalNNReal (s + t) = rationalNNReal s + rationalNNReal t := by
  apply Subtype.ext
  change (((s + t : ℚ≥0) : ℚ) : ℝ) = ((s : ℚ) : ℝ) + ((t : ℚ) : ℝ)
  exact Rat.cast_add (s : ℚ) (t : ℚ)

theorem rationalNNReal_pos {q : ℚ≥0} (hq : 0 < q) : 0 < rationalNNReal q := by
  change (0 : ℝ) < ((q : ℚ) : ℝ)
  exact_mod_cast hq

private def extend_rationalExceptional {μ : Law} (hcl : Closable μ) (N : Set Configuration) :
    Set Configuration :=
  N ∪ ⋃ q : {q : ℚ≥0 // 0 < q}, {θ | properFormTransitionKernel hcl (rationalNNReal q.val) θ N ≠ 0}

private theorem measurableSet_extend_rationalExceptional {μ : Law} (hcl : Closable μ)
    {N : Set Configuration} (hN : MeasurableSet N) :
    MeasurableSet (extend_rationalExceptional hcl N) :=
  hN.union (MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun ((properFormTransitionKernel hcl (rationalNNReal q.val)).measurable_coe hN)
      measurable_const).compl)

private theorem capacity_extend_rationalExceptional_eq_zero {μ : Law} (hcl : Closable μ)
    {N : Set Configuration} (hN : MeasurableSet N) (hC : capacity μ N = 0) :
    capacity μ (extend_rationalExceptional hcl N) = 0 := by
  have hμ : (μ : Measure Configuration) N = 0 :=
    le_antisymm ((measure_le_capacity μ N).trans_eq hC) bot_le
  apply capacity_union_eq_zero hcl hC
  apply capacity_iUnion_eq_zero_countable hcl
  intro q
  exact quasiEverywhere_properFormTransitionKernel_apply_null hcl (rationalNNReal_pos q.property) hN hμ

private theorem exists_invariant_Borel_rational_exceptional {μ : Law} (hcl : Closable μ) :
    ∃ N : Set Configuration, MeasurableSet N ∧ capacity μ N = 0 ∧
      (∀ θ ∉ N, ∀ s t : ℚ≥0, properFormTransitionKernel hcl (rationalNNReal (s + t)) θ =
        (properFormTransitionKernel hcl (rationalNNReal t) ∘ₖ
          properFormTransitionKernel hcl (rationalNNReal s)) θ) ∧
      (∀ θ ∉ N, ∀ q : ℚ≥0, properFormTransitionKernel hcl (rationalNNReal q) θ N = 0) := by
  let good (θ : Configuration) : Prop := ∀ s t : ℚ≥0,
    properFormTransitionKernel hcl (rationalNNReal (s + t)) θ =
      (properFormTransitionKernel hcl (rationalNNReal t) ∘ₖ
        properFormTransitionKernel hcl (rationalNNReal s)) θ
  have hQe : QuasiEverywhere μ good :=
    QuasiEverywhere.forall_countable hcl fun s => QuasiEverywhere.forall_countable hcl fun t => by
      rw [rationalNNReal_add]
      exact quasiEverywhere_properFormTransitionKernel_add hcl (rationalNNReal s) (rationalNNReal t)
  obtain ⟨F, hF, hSub⟩ := formExceptional_of_capacity_eq_zero hcl hQe
  let N₀ := (⋃ n, F n)ᶜ
  have hN₀ : MeasurableSet N₀ := (MeasurableSet.iUnion fun n => (hF.2.1 n).measurableSet).compl
  let B (n : ℕ) := (extend_rationalExceptional hcl)^[n] N₀
  have hStep (n : ℕ) : B (n + 1) = extend_rationalExceptional hcl (B n) :=
    Function.iterate_succ_apply' _ n _
  have hB (n : ℕ) : MeasurableSet (B n) := by
    induction n with
    | zero => exact hN₀
    | succ n ih => rw [hStep]; exact measurableSet_extend_rationalExceptional hcl ih
  have hCap (n : ℕ) : capacity μ (B n) = 0 := by
    induction n with
    | zero => exact hF.capacity_compl_iUnion_eq_zero
    | succ n ih => rw [hStep]; exact capacity_extend_rationalExceptional_eq_zero hcl (hB n) ih
  let N := ⋃ n, B n
  refine ⟨N, .iUnion hB, capacity_iUnion_eq_zero hcl B hCap, ?_, ?_⟩
  · intro θ hθ
    have h : good θ := by
      by_contra hh
      exact hθ (mem_iUnion.mpr ⟨0, hSub hh⟩)
    exact h
  · intro θ hθ q
    rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ q from zero_le) with h0 | hq
    · subst q
      rw [rationalNNReal_zero, properFormTransitionKernel_zero, Kernel.id_apply,
        Measure.dirac_apply' _ (.iUnion hB)]
      exact indicator_of_notMem (f := fun _ : Configuration => (1 : ℝ≥0∞)) hθ
    · apply measure_iUnion_null
      intro n
      by_contra hn
      apply hθ
      apply mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      rw [hStep]
      exact Or.inr (mem_iUnion.mpr ⟨⟨q, hq⟩, hn⟩)

/-- Changing only a capacity-zero set of starting configurations produces
an actual pointwise transition semigroup at every nonnegative rational time. -/
theorem exists_rational_formTransitionSemigroup {μ : Law} (hcl : Closable μ) :
    ∃ (N : Set Configuration) (K : ℚ≥0 → Kernel Configuration Configuration),
      MeasurableSet N ∧ capacity μ N = 0 ∧ (∀ t, IsMarkovKernel (K t)) ∧
      K 0 = Kernel.id ∧ (∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) ∧
      (∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ ∧ K q θ N = 0) := by
  obtain ⟨N, hN, hCap, hComp, hAvoid⟩ := exists_invariant_Borel_rational_exceptional hcl
  let P (q : ℚ≥0) := properFormTransitionKernel hcl (rationalNNReal q)
  let K (q : ℚ≥0) := Kernel.piecewise hN Kernel.id (P q)
  have hEq (q : ℚ≥0) {θ : Configuration} (hθ : θ ∉ N) : K q θ = P q θ := by
    simp [K, Kernel.piecewise_apply, hθ]
  have hId (q : ℚ≥0) {θ : Configuration} (hθ : θ ∈ N) : K q θ = Measure.dirac θ := by
    simp [K, Kernel.piecewise_apply, hθ, Kernel.id_apply]
  refine ⟨N, K, hN, hCap, fun q => inferInstanceAs (IsMarkovKernel (Kernel.piecewise hN Kernel.id (P q))),
    ?_, ?_, fun θ hθ q => ⟨hEq q hθ, (congrArg (fun ν : Measure Configuration => ν N) (hEq q hθ)).trans (hAvoid θ hθ q)⟩⟩
  · ext θ B hB
    simp [K, P, Kernel.piecewise_apply, properFormTransitionKernel_zero]
  · intro s t
    ext θ B hB
    rw [Kernel.comp_apply' _ _ _ hB]
    by_cases hθ : θ ∈ N
    · rw [hId (s + t) hθ, hId s hθ, lintegral_dirac' θ ((K t).measurable_coe hB), hId t hθ]
    · rw [hEq (s + t) hθ, hEq s hθ]
      have he : P (s + t) θ = (P t ∘ₖ P s) θ := hComp θ hθ s t
      rw [he, Kernel.comp_apply' _ _ _ hB]
      have hn : ∀ᵐ η ∂P s θ, η ∉ N :=
        ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hAvoid θ hθ s)
      exact lintegral_congr_ae (hn.mono fun η hη =>
        (congrArg (fun ν : Measure Configuration => ν B) (hEq t hη)).symm)

end

end CollisionNoncollision

end
