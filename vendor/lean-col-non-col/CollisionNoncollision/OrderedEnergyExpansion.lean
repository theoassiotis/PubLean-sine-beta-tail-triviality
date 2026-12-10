module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FinCases

/-! The finite ordered-pair and ordered-triple expansion in Assiotis–Suzuki,
arXiv:2607.22333v1, (2.9), used before the factorial integrations in (2.11).
Distinctness concerns particle labels, so no separation of their positions is assumed. -/

@[expose] public section

namespace CollisionNoncollision

open Finset
open scoped BigOperators

/-- A squared finite sum splits into the diagonal squares and ordered
cross terms. No factor `2` is inserted: both orders of distinct indices occur. -/
theorem sum_sq_eq_diagonal_add_ordered_cross
    {ι R : Type*} [DecidableEq ι] [Semiring R] (s : Finset ι) (f : ι → R) :
    (∑ j ∈ s, f j) ^ 2 =
      (∑ j ∈ s, (f j) ^ 2) +
        ∑ j ∈ s, ∑ k ∈ s.erase j, f j * f k := by
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_two]
  exact (Finset.add_sum_erase s (fun k => f j * f k) hj).symm

/-- Source (2.9): the squared sum over all neighbours of a particle splits
exactly into ordered distinct-pair squares and pairwise-distinct-triple terms.
The identity holds in every semiring, including nonnegative extended reals. -/
theorem orderedEnergyExpansion
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] (A : ι → ι → R) :
    (∑ i, (∑ j ∈ (univ : Finset ι).erase i, A i j) ^ 2) =
      (∑ i, ∑ j ∈ (univ : Finset ι).erase i, (A i j) ^ 2) +
        ∑ i, ∑ j ∈ (univ : Finset ι).erase i,
          ∑ k ∈ ((univ : Finset ι).erase i).erase j, A i j * A i k := by
  simp_rw [sum_sq_eq_diagonal_add_ordered_cross, Finset.sum_add_distrib]

/-- Reindex an ordered distinct-pair sum by injective factorial labels. -/
theorem sum_pair_embeddings
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R] (F : ι → ι → R) :
    (∑ p : Fin 2 ↪ ι, F (p 0) (p 1)) =
      ∑ i, ∑ j ∈ (univ : Finset ι).erase i, F i j := by
  let e : (Fin 2 ↪ ι) ≃ Σ i : ι, {j : ι // i ≠ j} :=
    Function.Embedding.twoEmbeddingEquiv.trans (Equiv.subtypeProdEquivSigmaSubtype (fun i j : ι => i ≠ j))
  rw [Fintype.sum_equiv e (fun p => F (p 0) (p 1))
    (fun p => F p.1 p.2.val) (fun _ => rfl), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_subtype ((univ : Finset ι).erase i)
    (fun j => by simp [ne_comm]) (fun j => F i j)).symm

/-- Pairwise-distinct ordered triples as an iterated dependent pair. -/
def tripleEmbeddingEquiv (ι : Type*) :
    (Fin 3 ↪ ι) ≃ Σ i : ι, Σ j : {j : ι // i ≠ j}, {k : ι // i ≠ k ∧ j.val ≠ k} where
  toFun p := ⟨p 0, ⟨⟨p 1, p.injective.ne (by decide)⟩,
    ⟨p 2, p.injective.ne (by decide), p.injective.ne (by decide)⟩⟩⟩
  invFun p := {
    toFun := Fin.cons p.1 (Fin.cons p.2.1.val (Fin.cons p.2.2.val Fin.elim0))
    inj' := by
      have hij := p.2.1.prop
      have hik := p.2.2.prop.1
      have hjk := p.2.2.prop.2
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first
        | rfl
        | exact (hij hab).elim
        | exact (hij hab.symm).elim
        | exact (hik hab).elim
        | exact (hik hab.symm).elim
        | exact (hjk hab).elim
        | exact (hjk hab.symm).elim }
  left_inv p := by
    ext a
    fin_cases a <;> rfl
  right_inv p := by
    rcases p with ⟨i, ⟨⟨j, hij⟩, ⟨k, hik, hjk⟩⟩⟩
    rfl

/-- Reindex the ordered pairwise-distinct triple sum by injective factorial labels. -/
theorem sum_triple_embeddings
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R] (F : ι → ι → ι → R) :
    (∑ p : Fin 3 ↪ ι, F (p 0) (p 1) (p 2)) =
      ∑ i, ∑ j ∈ (univ : Finset ι).erase i,
        ∑ k ∈ ((univ : Finset ι).erase i).erase j, F i j k := by
  rw [Fintype.sum_equiv (tripleEmbeddingEquiv ι) (fun p => F (p 0) (p 1) (p 2))
    (fun p => F p.1 p.2.1.val p.2.2.val) (fun _ => rfl), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  have heq : (∑ j : {j : ι // i ≠ j}, ∑ k : {k : ι // i ≠ k ∧ j.val ≠ k}, F i j.val k.val) =
      ∑ j : {j : ι // i ≠ j}, ∑ k ∈ ((univ : Finset ι).erase i).erase j.val, F i j.val k := by
    apply Finset.sum_congr rfl
    intro j _
    exact (Finset.sum_subtype (((univ : Finset ι).erase i).erase j.val)
      (fun k => by simp [ne_comm, and_comm]) (fun k => F i j.val k)).symm
  rw [heq]
  exact (Finset.sum_subtype ((univ : Finset ι).erase i)
    (fun j => by simp [ne_comm])
    (fun j => ∑ k ∈ ((univ : Finset ι).erase i).erase j, F i j k)).symm

/-- Source (2.9), expressed using exactly the injective pair and triple labels
that enter factorial measures in (2.11). No positivity or symmetry of `A` is needed. -/
theorem orderedEnergyExpansion_embeddings
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] (A : ι → ι → R) :
    (∑ i, (∑ j ∈ (univ : Finset ι).erase i, A i j) ^ 2) =
      (∑ p : Fin 2 ↪ ι, (A (p 0) (p 1)) ^ 2) +
        ∑ p : Fin 3 ↪ ι, A (p 0) (p 1) * A (p 0) (p 2) := by
  rw [sum_pair_embeddings (fun i j => (A i j) ^ 2),
    sum_triple_embeddings (fun i j k => A i j * A i k), orderedEnergyExpansion]

end CollisionNoncollision
