module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

open Function MeasureTheory Set

namespace SineBetaMom

/-- Record a finite binary prefix with its most recent bit first. -/
def binaryPrefix (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => x n :: binaryPrefix x n

@[simp] theorem binaryPrefix_length (x : ℕ → Bool) (n : ℕ) :
    (binaryPrefix x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binaryPrefix, List.length_cons, ih]

theorem binaryPrefix_eval_eq_of_eq {x y : ℕ → Bool} {n j : ℕ} (hj : j < n)
    (h : binaryPrefix x n = binaryPrefix y n) : x j = y j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    have h' := List.cons.inj h
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact h'.1
    · exact ih hj' h'.2

/-- The cylinder determined by a finite binary prefix. -/
def binaryPrefixCell : List Bool → Set (ℕ → Bool)
  | [] => univ
  | b :: p => binaryPrefixCell p ∩ {x | x p.length = b}

theorem measurableSet_binaryPrefixCell (p : List Bool) : MeasurableSet (binaryPrefixCell p) := by
  induction p with
  | nil => exact MeasurableSet.univ
  | cons b p ih =>
    exact ih.inter (measurableSet_eq_fun (measurable_pi_apply p.length) measurable_const)

theorem mem_binaryPrefixCell {x : ℕ → Bool} {p : List Bool} :
    x ∈ binaryPrefixCell p ↔ binaryPrefix x p.length = p := by
  induction p with
  | nil => simp only [binaryPrefixCell, List.length_nil, binaryPrefix, mem_univ, iff_self]
  | cons b p ih =>
    change x ∈ binaryPrefixCell p ∧ x p.length = b ↔ binaryPrefix x (p.length+1) = b :: p
    rw [ih]
    simp only [binaryPrefix, List.cons.injEq, and_comm]

theorem binaryPrefixCell_children_union (p : List Bool) :
    binaryPrefixCell (false :: p) ∪ binaryPrefixCell (true :: p) = binaryPrefixCell p := by
  ext x
  simp only [binaryPrefixCell, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  · intro h
    cases x p.length with
    | false => exact Or.inl ⟨h,rfl⟩
    | true => exact Or.inr ⟨h,rfl⟩

theorem binaryPrefixCell_children_disjoint (p : List Bool) :
    Disjoint (binaryPrefixCell (false :: p)) (binaryPrefixCell (true :: p)) :=
  Set.disjoint_left.mpr fun _ h₀ h₁ => Bool.false_ne_true (h₀.2.symm.trans h₁.2)

private theorem measure_finsetRectangle_eq_of_binaryPrefixCell
    {μ ν : Measure (ℕ → Bool)} (h : ∀ p, μ (binaryPrefixCell p) = ν (binaryPrefixCell p))
    (I : Finset ℕ) (U : ℕ → Set Bool) :
    μ ((I : Set ℕ).pi U) = ν ((I : Set ℕ).pi U) := by
  let n := I.sup id + 1
  let P := {p : List Bool // ∃ x ∈ (I : Set ℕ).pi U, binaryPrefix x n = p}
  let C (p : P) := binaryPrefixCell p.val
  have hLen (p : P) : p.val.length = n := by
    obtain ⟨x,_,hx⟩ := p.property
    rw [← hx, binaryPrefix_length]
  have hRect : (I : Set ℕ).pi U = ⋃ p : P, C p := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨⟨binaryPrefix x n, x, hx, rfl⟩, ?_⟩
      apply mem_binaryPrefixCell.mpr
      rw [binaryPrefix_length]
    · intro hx
      obtain ⟨p,hxp⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,hyp⟩ := p.property
      have hPrefix := mem_binaryPrefixCell.mp hxp
      rw [hLen p, ← hyp] at hPrefix
      intro i hi
      have hi' : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [binaryPrefix_eval_eq_of_eq hi' hPrefix]
      exact hy i hi
  have hDisj : Pairwise (Disjoint on C) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun x hp hq => hpq (Subtype.ext ?_)
    have hp' := mem_binaryPrefixCell.mp hp
    have hq' := mem_binaryPrefixCell.mp hq
    rw [hLen p] at hp'
    rw [hLen q] at hq'
    exact hp'.symm.trans hq'
  have hMeas (p : P) : MeasurableSet (C p) := measurableSet_binaryPrefixCell _
  rw [hRect, measure_iUnion hDisj hMeas, measure_iUnion hDisj hMeas]
  exact tsum_congr fun p => h p.val

/-- Finite binary prefix cells determine a finite measure on binary codes. -/
theorem measure_eq_of_binaryPrefixCell {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (h : ∀ p, μ (binaryPrefixCell p) = ν (binaryPrefixCell p)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (by simp)) ?_ (h [])
  rintro _ ⟨I,U,_,rfl⟩
  exact measure_finsetRectangle_eq_of_binaryPrefixCell h I U

end SineBetaMom

end
