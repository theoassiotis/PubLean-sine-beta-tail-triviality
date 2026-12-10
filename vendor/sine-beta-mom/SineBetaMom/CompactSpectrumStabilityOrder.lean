module

public import SineBetaMom.CompactSpectrumStabilityWeyl
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

namespace PositiveDiagonalEnumeration

/-- A countable square-summable family admits a decreasing enumeration of its
positive entries, including repetitions, with zeros after the last positive entry. -/
theorem exists_of_summable_sq {ι : Type*} [Countable ι] {ev : ι → ℝ}
    (hSq : Summable (fun i => (ev i)^2)) :
    Nonempty (PositiveDiagonalEnumeration ev) := by
  classical
  let I := {i // 0 < ev i}
  let : Encodable I := Encodable.ofCountable I
  let outranks (i j : I) : Prop :=
    ev j < ev i ∨ ev i = ev j ∧ Encodable.encode i < Encodable.encode j
  have hRefl (i : I) : ¬ outranks i i := by simp [outranks]
  have hTrans {i j k : I} (hij : outranks i j) (hjk : outranks j k) : outranks i k := by
    rcases hij with h | ⟨h, hab⟩
    · rcases hjk with h' | ⟨h', _⟩
      · exact Or.inl (h'.trans h)
      · exact Or.inl (h' ▸ h)
    · rcases hjk with h' | ⟨h', hbc⟩
      · exact Or.inl (h ▸ h')
      · exact Or.inr ⟨h.trans h', hab.trans hbc⟩
  have hTotal (i j : I) : outranks i j ∨ i = j ∨ outranks j i := by
    rcases lt_trichotomy (ev i) (ev j) with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases lt_trichotomy (Encodable.encode i) (Encodable.encode j) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl (Encodable.encode_injective h'))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inl (Or.inl h)
  have hLe {i j : I} (h : outranks i j) : ev j ≤ ev i :=
    h.elim le_of_lt (fun h' => h'.1.ge)
  have hFin (j : I) : {i | outranks i j}.Finite := by
    have hs : Summable (fun i : I => (ev i)^2) := hSq.subtype _
    refine (eventually_cofinite.1 (hs.tendsto_cofinite_zero
      (gt_mem_nhds (sq_pos_of_pos j.property)))).subset ?_
    intro i hi
    exact not_lt.mpr (pow_le_pow_left₀ j.property.le (hLe hi) 2)
  let pred (i : I) := (hFin i).toFinset
  have hMem (i j : I) : i ∈ pred j ↔ outranks i j := (hFin j).mem_toFinset
  let rank (i : I) := (pred i).card
  have hRank {i j : I} (hij : outranks i j) : rank i < rank j := by
    have hSub : pred i ⊆ pred j := fun k hk =>
      (hMem k j).mpr (hTrans ((hMem k i).mp hk) hij)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hSub).mpr
      ⟨i, (hMem i j).mpr hij, fun h => hRefl i ((hMem i i).mp h)⟩)
  have hRankInj : Function.Injective rank := by
    intro i j hij
    rcases hTotal i j with h | h | h
    · exact ((hRank h).ne hij).elim
    · exact h
    · exact ((hRank h).ne hij.symm).elim
  have hDown (j : I) (k : ℕ) (hk : k ≤ rank j) : ∃ i, rank i = k := by
    rcases eq_or_lt_of_le hk with h | h
    · exact ⟨j, h.symm⟩
    let f (i : pred j) : Fin (rank j) :=
      ⟨rank i, hRank ((hMem i j).mp i.property)⟩
    have hf : Function.Injective f := fun i₁ i₂ h =>
      Subtype.ext (hRankInj (congrArg Fin.val h))
    have hCard : Fintype.card (pred j) = Fintype.card (Fin (rank j)) := by
      simp [rank]
    have hSurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hCard⟩).2
    obtain ⟨i, hi⟩ := hSurj ⟨k, h⟩
    exact ⟨i, congrArg Fin.val hi⟩
  let value (k : ℕ) : ℝ :=
    if hk : ∃ i, rank i = k then ev (Classical.choose hk : I) else 0
  have hValue {k : ℕ} (h : ∃ i, rank i = k) : value k = ev (Classical.choose h : I) := by
    simp only [value, dite_eq_left h]
  have hPos (k : ℕ) : 0 < value k ↔ ∃ i, rank i = k := by
    by_cases h : ∃ i, rank i = k
    · rw [hValue h]
      exact iff_of_true (Classical.choose h).property h
    · simp [value, h]
  have hNonneg (k : ℕ) : 0 ≤ value k := by
    by_cases h : ∃ i, rank i = k
    · exact ((hPos k).mpr h).le
    · simp [value, h]
  have hAnti : Antitone value := by
    intro n m hnm
    by_cases hm : ∃ j, rank j = m
    · obtain ⟨j, hj⟩ := hm
      have hm' : ∃ j, rank j = m := ⟨j, hj⟩
      have hn := hDown j n (hj ▸ hnm)
      rw [hValue hm', hValue hn]
      let a := Classical.choose hn
      let b := Classical.choose hm'
      have ha : rank a = n := Classical.choose_spec hn
      have hb : rank b = m := Classical.choose_spec hm'
      rcases hTotal a b with h | h | h
      · exact hLe h
      · exact (congrArg (fun i : I => ev i) h).ge
      · exact ((hRank h).not_ge (ha ▸ hb ▸ hnm)).elim
    · simpa only [value, dite_eq_right hm] using hNonneg n
  let f (k : {k // 0 < value k}) : I := Classical.choose ((hPos k).mp k.property)
  have hf (k : {k // 0 < value k}) : rank (f k) = k :=
    Classical.choose_spec ((hPos k).mp k.property)
  let g (i : I) : {k // 0 < value k} := ⟨rank i, (hPos _).mpr ⟨i, rfl⟩⟩
  exact ⟨{
    value := value
    nonneg := hNonneg
    antitone := hAnti
    toIndex := ⟨f, g, fun k => Subtype.ext (hf k), fun i => hRankInj (hf (g i))⟩
    value_eq := fun k => hValue ((hPos k).mp k.property) }⟩

end PositiveDiagonalEnumeration

end SineBetaMom

end
