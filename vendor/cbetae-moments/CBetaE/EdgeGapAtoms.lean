/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffinePowerCompression
public import CBetaE.ContinuousDensityIdentity

/-! # A finite affine-gap family for one branching edge

Unused triangular positions have exponent zero and constant gap one. In
particular the identically zero lower-row diagonal gap is never included as
a singular factor: its contribution is the separate Gamma normaliser.
-/

@[expose] public section

namespace CBetaE.Continuous

abbrev EdgeAtom (n : ℕ) := Fin n × Fin n × Bool × Bool

noncomputable def edgeGap {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) :
    EdgeAtom n → (E →ᵃ[ℝ] ℝ)
  | (i, j, false, false) => if i ≤ j then y i - z j.succ else AffineMap.const ℝ E 1
  | (i, j, false, true) => if i ≤ j then z i.castSucc - y j else AffineMap.const ℝ E 1
  | (i, j, true, false) => if i ≤ j then z i.castSucc - z j.succ else AffineMap.const ℝ E 1
  | (i, j, true, true) => if i < j then y i - y j else AffineMap.const ℝ E 1

def edgePower {n : ℕ} (delta : ℝ) : EdgeAtom n → ℝ
  | (i, j, false, _) => if i ≤ j then delta - 1 else 0
  | (i, j, true, false) => if i ≤ j then 1 - delta else 0
  | (i, j, true, true) => if i < j then 1 - delta else 0

theorem edgeGap_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : Antitone (fun i => y i x)) (hi : Interlaces (fun i => y i x) (fun i => z i x))
    (a : EdgeAtom n) : 0 ≤ edgeGap y z a x := by
  rcases a with ⟨i, j, b, c⟩
  cases b <;> cases c
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_nonneg.mpr ((hi j).1.trans (hy hij))
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_le_one
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_nonneg.mpr ((hy hij).trans (hi i).2)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_le_one
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_nonneg.mpr (((hi j).1.trans (hy hij)).trans (hi i).2)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_le_one
  · by_cases hij : i < j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_nonneg.mpr (hy hij.le)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_le_one

theorem edgeGap_pos {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (y : Fin n → (E →ᵃ[ℝ] ℝ)) (z : Fin (n + 1) → (E →ᵃ[ℝ] ℝ)) (x : E)
    (hy : StrictAnti (fun i => y i x))
    (hi : ∀ i, z i.succ x < y i x ∧ y i x < z i.castSucc x)
    (a : EdgeAtom n) : 0 < edgeGap y z a x := by
  rcases a with ⟨i, j, b, c⟩
  cases b <;> cases c
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_pos.mpr ((hi j).1.trans_le (hy.antitone hij))
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_lt_one
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_pos.mpr ((hy.antitone hij).trans_lt (hi i).2)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_lt_one
  · by_cases hij : i ≤ j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_pos.mpr (((hi j).1.trans_le (hy.antitone hij)).trans (hi i).2)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_lt_one
  · by_cases hij : i < j
    · simp only [edgeGap, ite_eq_left hij, AffineMap.coe_sub, Pi.sub_apply]
      exact sub_pos.mpr (hy hij)
    · simp only [edgeGap, ite_eq_right hij, AffineMap.const_apply]
      exact zero_lt_one

end CBetaE.Continuous

end
