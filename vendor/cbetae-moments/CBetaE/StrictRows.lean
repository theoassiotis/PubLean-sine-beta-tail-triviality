/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousSourceDomain
public import CBetaE.BranchingContinuousIdentity

/-! # Strict source-domain rows and the endpoint extension -/

@[expose] public section

namespace CBetaE.Continuous

theorem leftRow_strictAnti {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q) (r : ℕ) (hr : r ≤ k * q) :
    StrictAnti (leftRow (restore x) r hr) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact strictly_interlacing_upper_strictAnti (hx.2.1 r (by omega))

theorem rightRow_strictAnti {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q) (r : ℕ) (hr : r ≤ k * q) :
    StrictAnti (rightRow (restore x) r hr) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r => exact strictly_interlacing_upper_strictAnti (hx.2.2 r (by omega))

theorem strictly_interlaces_edgeExtension {r : ℕ}
    {y : Fin r → ℝ} {z : Fin (r + 1) → ℝ}
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc)
    (hz : ∀ i, 0 < z i ∧ z i < 1) :
    ∀ i, edgeExtension y i.succ < z i ∧ z i < edgeExtension y i.castSucc := by
  intro i
  constructor
  · change (Fin.snoc y 0 : Fin (r + 1) → ℝ) i < z i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact (hz _).1
    · rw [Fin.snoc_castSucc]
      exact (hi j).2
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [edgeExtension, Fin.castSucc_zero, Fin.cons_zero] using (hz 0).2
    · simpa only [edgeExtension, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
        using (hi j).1

theorem rightRow_strictly_interlaces_extension {k q : ℕ} {x : FreeIndex k q → ℝ}
    (hx : x ∈ strictRegion k q) (r : ℕ) (hr : r < k * q) :
    ∀ i, edgeExtension (rightRow (restore x) r (by omega)) i.succ <
        rightRow (restore x) (r + 1) hr i ∧
      rightRow (restore x) (r + 1) hr i <
        edgeExtension (rightRow (restore x) r (by omega)) i.castSucc :=
  strictly_interlaces_edgeExtension (hx.2.2 r hr) (fun _i => hx.1 _)

end CBetaE.Continuous

end
