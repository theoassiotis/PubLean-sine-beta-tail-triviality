/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriWallCoefficient

/-! # Pairing all admissible moves outside the branching support

Every supported top increment and every supported predecessor is paired at
the upper wall that prevents the original pair from interlacing.
-/

@[expose] public section

namespace CBetaE

theorem upper_violation_of_not_interlaces {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (hlower : ∀ j : Fin n, top.val j.succ ≤ mu.val j) :
    ∃ j : Fin n, top.val j.castSucc < mu.val j := by
  by_contra hn
  apply hnot
  intro j
  exact ⟨hlower j, le_of_not_gt (fun h => hn ⟨j, h⟩)⟩

theorem offSupport_top_position {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (a : TopRaiseIndex mu top) :
    ∃ j : Fin n, a.val = j.castSucc ∧ mu.val j = top.val j.castSucc + 1 := by
  have hlower (j : Fin n) : top.val j.succ ≤ mu.val j := by
    have h := (a.interlaces j).1
    simp only [TopRaiseIndex.raised, Signature.raise_val] at h
    split_ifs at h <;> omega
  obtain ⟨j, hj⟩ := upper_violation_of_not_interlaces mu top hnot hlower
  have h := (a.interlaces j).2
  simp only [TopRaiseIndex.raised, Signature.raise_val] at h
  have he : j.castSucc = a.val := by
    by_contra he
    simp only [he, ite_false, Nat.add_zero] at h
    omega
  rw [← he] at h
  simp only [ite_true] at h
  exact ⟨j, he.symm, by omega⟩

theorem offSupport_lower_wall {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (b : LowerPredecessorIndex mu top) :
    b.previous.val b.val = top.val b.val.castSucc := by
  have hlower (j : Fin n) : top.val j.succ ≤ mu.val j :=
    ((b.interlaces j).1).trans (Nat.sub_le _ _)
  obtain ⟨j, hj⟩ := upper_violation_of_not_interlaces mu top hnot hlower
  have h := (b.interlaces j).2
  simp only [LowerPredecessorIndex.previous_val] at h
  have he : j = b.val := by
    by_contra he
    simp only [he, ite_false, Nat.sub_zero] at h
    omega
  subst j
  have hp := b.property.1
  simp only [ite_true] at h
  simp only [LowerPredecessorIndex.previous_val, ite_true]
  omega

/-- Lowering the newly exposed upper-wall part gives a genuine predecessor. -/
theorem predecessor_domain_of_top_wall {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (a : TopRaiseIndex mu top)
    (j : Fin n) (ha : a.val = j.castSucc) (hwall : mu.val j = top.val j.castSucc + 1) :
    0 < mu.val j ∧ Antitone (fun i => mu.val i - if i = j then 1 else 0) ∧
      Interlaces (fun i => mu.val i - if i = j then 1 else 0) top.val := by
  have hupper (i : Fin n) (hij : i ≠ j) : mu.val i ≤ top.val i.castSucc := by
    have h := (a.interlaces i).2
    have hne : i.castSucc ≠ a.val := by
      rw [ha]
      intro he
      exact hij (Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) he))
    simpa only [TopRaiseIndex.raised, Signature.raise_val, hne, ite_false, Nat.add_zero] using h
  refine ⟨by omega, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p = j
    · subst p
      by_cases hq : q = j
      · subst q
        exact le_refl _
      · have hbound := (hupper q hq).trans (top.property (Fin.castSucc_le_castSucc_iff.mpr hpq))
        simp only [hq, ite_true, ite_false, Nat.sub_zero]
        omega
    · have hbound := mu.property hpq
      simp only [hp, ite_false, Nat.sub_zero]
      exact (Nat.sub_le _ _).trans hbound
  · intro i
    constructor
    · by_cases hij : i = j
      · subst i
        have hbound := top.property (show j.castSucc ≤ j.succ by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
        simp only [ite_true]
        omega
      · have h := (a.interlaces i).1
        simp only [TopRaiseIndex.raised, Signature.raise_val] at h
        simp only [hij, ite_false, Nat.sub_zero]
        split_ifs at h <;> omega
    · by_cases hij : i = j
      · subst i
        simp only [ite_true]
        omega
      · simpa only [hij, ite_false, Nat.sub_zero] using hupper i hij

/-- The paired predecessor of an off-support top increment. -/
noncomputable def offSupportPredecessor {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (a : TopRaiseIndex mu top) : LowerPredecessorIndex mu top :=
  let h := offSupport_top_position mu top hnot a
  ⟨h.choose, predecessor_domain_of_top_wall mu top a h.choose h.choose_spec.1 h.choose_spec.2⟩

theorem offSupportPredecessor_cast {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (a : TopRaiseIndex mu top) :
    a.val = (offSupportPredecessor mu top hnot a).val.castSucc :=
  (offSupport_top_position mu top hnot a).choose_spec.1

/-- Every admissible predecessor gives its paired admissible top increment. -/
noncomputable def offSupportTopIncrement {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (b : LowerPredecessorIndex mu top) : TopRaiseIndex mu top := by
  have hw := offSupport_lower_wall mu top hnot b
  have ht := canRaise_top_of_interlacing_wall b.previous top b.interlaces b.val b.canRaise hw
  refine ⟨b.val.castSucc, ht, ?_⟩
  have h := interlaces_raise_both_at_wall b.previous top b.interlaces b.val b.canRaise hw ht
  rw [b.raise_previous] at h
  exact h

theorem offSupportTopIncrement_val {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) (hnot : ¬ Interlaces mu.val top.val)
    (b : LowerPredecessorIndex mu top) :
    (offSupportTopIncrement mu top hnot b).val = b.val.castSucc := rfl

end CBetaE

end
