/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignatureConjugation

/-! # The finite rectangular index set for the Jack dual-Cauchy sum -/

@[expose] public section

namespace CBetaE

/-- All source signatures whose diagrams fit inside an n-by-m rectangle. -/
def BoundedSignature (n m : ℕ) := {mu : Signature n // ∀ i, mu.val i ≤ m}

namespace BoundedSignature

def encode {n m : ℕ} (mu : BoundedSignature n m) : Fin n → Fin (m + 1) :=
  fun i => ⟨mu.val.val i, Nat.lt_succ_of_le (mu.property i)⟩

theorem encode_injective (n m : ℕ) : Function.Injective (encode (n := n) (m := m)) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun he i)

instance (n m : ℕ) : Finite (BoundedSignature n m) :=
  Finite.of_injective encode (encode_injective n m)

noncomputable instance (n m : ℕ) : Fintype (BoundedSignature n m) := Fintype.ofFinite _

/-- Conjugation is an exact equivalence of the two finite rectangular shape sets. -/
def conjugateEquiv (n m : ℕ) : BoundedSignature n m ≃ BoundedSignature m n where
  toFun mu := ⟨mu.val.conjugateIn m mu.property, mu.val.conjugateIn_le m mu.property⟩
  invFun nu := ⟨nu.val.conjugateIn n nu.property, nu.val.conjugateIn_le n nu.property⟩
  left_inv mu := by
    apply Subtype.ext
    exact mu.val.conjugateIn_conjugateIn m mu.property
  right_inv nu := by
    apply Subtype.ext
    exact nu.val.conjugateIn_conjugateIn n nu.property

/-- Reindexing the dual-Cauchy sum by conjugation preserves the degree. -/
theorem rowSum_conjugateEquiv {n m : ℕ} (mu : BoundedSignature n m) :
    rowSum ((conjugateEquiv n m mu).val.val) = rowSum mu.val.val :=
  mu.val.rowSum_conjugateIn m mu.property

end BoundedSignature
end CBetaE

end
