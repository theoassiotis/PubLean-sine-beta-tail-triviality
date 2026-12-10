/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriFullIndices

/-! # The paired increment at an upper branching wall -/

@[expose] public section

namespace CBetaE

theorem canRaise_top_of_interlacing_wall {n : ℕ}
    (nu : Signature n) (top : Signature (n + 1)) (hi : Interlaces nu.val top.val)
    (k : Fin n) (hk : nu.CanRaise k) (hwall : nu.val k = top.val k.castSucc) :
    top.CanRaise k.castSucc := by
  intro i hik
  let j : Fin n := ⟨i.val, by have hv : i.val < k.val := hik; omega⟩
  have hji : j.castSucc = i := Fin.ext rfl
  have hjk : j < k := by exact (show i.val < k.val from hik)
  have hp := (hk j hjk).trans_le (hi j).2
  simpa only [hwall, hji] using hp

theorem interlaces_raise_top_at_wall {n : ℕ}
    (nu : Signature n) (top : Signature (n + 1)) (hi : Interlaces nu.val top.val)
    (k : Fin n) (hk : nu.CanRaise k) (hwall : nu.val k = top.val k.castSucc)
    (ht : top.CanRaise k.castSucc) : Interlaces nu.val (top.raise k.castSucc ht).val := by
  intro j
  constructor
  · by_cases hj : j.succ = k.castSucc
    · have hjk : j < k := by
        have he := congrArg Fin.val hj
        simp only [Fin.val_succ, Fin.val_castSucc] at he
        exact (show j.val < k.val by omega)
      have hp := hk j hjk
      simp only [Signature.raise_val, hj, ite_true]
      omega
    · simpa only [Signature.raise_val, hj, ite_false, Nat.add_zero] using (hi j).1
  · have h := (hi j).2
    simp only [Signature.raise_val]
    split_ifs <;> omega

theorem interlaces_raise_both_at_wall {n : ℕ}
    (nu : Signature n) (top : Signature (n + 1)) (hi : Interlaces nu.val top.val)
    (k : Fin n) (hk : nu.CanRaise k) (hwall : nu.val k = top.val k.castSucc)
    (ht : top.CanRaise k.castSucc) :
    Interlaces (nu.raise k hk).val (top.raise k.castSucc ht).val := by
  have hit := interlaces_raise_top_at_wall nu top hi k hk hwall ht
  intro j
  constructor
  · have h := (hit j).1
    simp only [Signature.raise_val] at h ⊢
    split_ifs at h ⊢ <;> omega
  · by_cases hj : j = k
    · subst j
      simp only [Signature.raise_val, ite_true, hwall]
      exact le_refl _
    · have hcast : j.castSucc ≠ k.castSucc := by
        intro he
        exact hj (Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) he))
      simpa only [Signature.raise_val, hj, hcast, ite_false, Nat.add_zero] using (hi j).2

end CBetaE

end
