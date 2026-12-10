module

public import SineBetaTailTriviality.OrderedSector
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace SineBetaTailTriviality

/-- Almost-everywhere constants assigned locally on a preconnected set agree.
A countable subcover is needed to glue their exceptional null sets. -/
theorem ae_eq_const_on_preconnected_of_locally {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {O : Set X} (hO : IsPreconnected O) {f : X → ℝ}
    (hLoc : ∀ x ∈ O, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∃ c : ℝ, f =ᵐ[μ.restrict U] fun _ => c) :
    ∃ c : ℝ, f =ᵐ[μ.restrict O] fun _ => c := by
  classical
  rcases O.eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
  · refine ⟨0, ?_⟩
    rw [hEmpty, Measure.restrict_empty, ae_zero]
    exact eventually_bot
  choose U hUo hMem hSub c hC using fun x : O => hLoc x x.2
  have hOverlap (x y : O) (hy : y.val ∈ U x) : c y = c x := by
    let V := U x ∩ U y
    have hMass : μ V ≠ 0 := ((hUo x).inter (hUo y)).measure_ne_zero μ ⟨y, hy, hMem y⟩
    have : NeZero (μ.restrict V) := ⟨by
      intro hz
      have h := congrArg (fun m : Measure X => m univ) hz
      exact hMass (by simpa using h)⟩
    have hx' : f =ᵐ[μ.restrict V] fun _ => c x :=
      (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous.ae_le (hC x)
    have hy' : f =ᵐ[μ.restrict V] fun _ => c y :=
      (Measure.restrict_mono inter_subset_right le_rfl).absolutelyContinuous.ae_le (hC y)
    obtain ⟨z, hz⟩ := (hy'.symm.trans hx').exists
    exact hz
  have hLocal : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    exact ⟨Subtype.val ⁻¹' U x, (hUo x).preimage continuous_subtype_val, hMem x,
      fun y hy => hOverlap x y hy⟩
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hO
  have hSame (x : O) : c x = c ⟨x₀, hx₀⟩ := hLocal.apply_eq_of_preconnectedSpace x _
  have hCover : (⋃ x : O, U x) = O := by
    apply Subset.antisymm
    · exact iUnion_subset hSub
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨I, hI, hIcover⟩ := isOpen_iUnion_countable U hUo
  refine ⟨c ⟨x₀, hx₀⟩, ?_⟩
  have hAe : ∀ᵐ y ∂μ.restrict (⋃ x ∈ I, U x), f y = c ⟨x₀, hx₀⟩ := by
    apply (ae_restrict_biUnion_iff U hI _).2
    intro x _
    filter_upwards [hC x] with y hy
    exact hy.trans (hSame x)
  have hRestrict := congrArg μ.restrict (hIcover.trans hCover)
  rwa [hRestrict] at hAe

/-- Strict order and strict window bounds describe the interior chamber. -/
def openOrderedChamber (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (-r) r}

theorem isOpen_openOrderedChamber (n : ℕ) (r : ℝ) : IsOpen (openOrderedChamber n r) := by
  simp only [openOrderedChamber, ofPred_and, StrictMono, ofPred_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (continuous_apply i)

theorem convex_openOrderedChamber (n : ℕ) (r : ℝ) : Convex ℝ (openOrderedChamber n r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun i => (convex_Ioo (-r) r) (hx.2 i) (hy.2 i) ha hb hab⟩
  intro i j hij
  change a * x i + b * y i < a * x j + b * y j
  by_cases ha' : a = 0
  · have hb' : b = 1 := by linarith only [ha', hab]
    simpa only [ha', hb', zero_mul, one_mul, zero_add] using hy.1 hij
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.1 hij) (lt_of_le_of_ne ha (Ne.symm ha')))
      (mul_le_mul_of_nonneg_left (hy.1 hij).le hb)

theorem isPreconnected_openOrderedChamber (n : ℕ) (r : ℝ) :
    IsPreconnected (openOrderedChamber n r) := (convex_openOrderedChamber n r).isPreconnected

end SineBetaTailTriviality

end
