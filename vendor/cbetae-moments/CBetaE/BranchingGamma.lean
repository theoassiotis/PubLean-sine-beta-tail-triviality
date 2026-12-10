/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GammaRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact Gamma-factor form of the discrete branching weights

All four arguments are nonnegative integer gaps. The identity is valid on
weakly interlacing arrays, including collisions, where every Gamma shift is
strictly positive.
-/

@[expose] public section

namespace CBetaE

/-- The positive-shift Gamma ratio attached to an integer gap. -/
noncomputable def gammaGap (delta : ℝ) (s n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + delta * s + delta) /
    Real.Gamma ((n : ℝ) + delta * s + 1)

theorem gammaGap_pos {delta : ℝ} (hd : 0 < delta) (s n : ℕ) :
    0 < gammaGap delta s n := by
  unfold gammaGap
  apply div_pos <;> apply Real.Gamma_pos_of_pos <;> positivity

theorem gammaGap_zero {delta : ℝ} (_hd : 0 < delta) :
    gammaGap delta 0 0 = Real.Gamma delta := by
  simp [gammaGap, Real.Gamma_one]

/-- The exact Gamma-ratio factor on a weakly interlacing quadruple. -/
theorem branchFactor_eq_gammaGap {delta : ℝ} (hd : 0 < delta)
    {a b c d s : ℕ} (ha : c ≤ a) (hb : c ≤ b) (hc : d ≤ c) :
    branchFactor delta a b c d s =
      (gammaGap delta s (b - d) / gammaGap delta s (b - c)) *
        (gammaGap delta s (a - c) / gammaGap delta s (a - d)) := by
  have hab : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hbc : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have h1 : 0 < (b : ℝ) - c + delta * s + delta := by linarith
  have h2 : 0 < (a : ℝ) - c + delta * s + 1 := by linarith
  have h3 : 0 < (b : ℝ) - c + delta * s + 1 := by linarith
  have h4 : 0 < (a : ℝ) - c + delta * s + delta := by linarith
  have had : d ≤ a := hc.trans ha
  have hbd : d ≤ b := hc.trans hb
  have he1 : (b : ℝ) - c + delta * s + delta + (c - d : ℕ) =
      (b - d : ℕ) + delta * s + delta := by rw [Nat.cast_sub hc, Nat.cast_sub hbd]; ring
  have he2 : (a : ℝ) - c + delta * s + 1 + (c - d : ℕ) =
      (a - d : ℕ) + delta * s + 1 := by rw [Nat.cast_sub hc, Nat.cast_sub had]; ring
  have he3 : (b : ℝ) - c + delta * s + 1 + (c - d : ℕ) =
      (b - d : ℕ) + delta * s + 1 := by rw [Nat.cast_sub hc, Nat.cast_sub hbd]; ring
  have he4 : (a : ℝ) - c + delta * s + delta + (c - d : ℕ) =
      (a - d : ℕ) + delta * s + delta := by rw [Nat.cast_sub hc, Nat.cast_sub had]; ring
  unfold branchFactor
  rw [rising_eq_gamma_ratio h1, rising_eq_gamma_ratio h2,
    rising_eq_gamma_ratio h3, rising_eq_gamma_ratio h4, he1, he2, he3, he4]
  unfold gammaGap
  rw [Nat.cast_sub hb, Nat.cast_sub ha]
  have hga := (Real.Gamma_pos_of_pos h1).ne'
  have hgb := (Real.Gamma_pos_of_pos h2).ne'
  have hgc := (Real.Gamma_pos_of_pos h3).ne'
  have hgd := (Real.Gamma_pos_of_pos h4).ne'
  have hge := (Real.Gamma_pos_of_pos (by positivity :
    0 < (a - d : ℕ) + delta * (s : ℝ) + delta)).ne'
  have hgf := (Real.Gamma_pos_of_pos (by positivity :
    0 < (b - d : ℕ) + delta * (s : ℝ) + 1)).ne'
  field_simp

/-- The triangular product is exactly the product of the Gamma factors.
This identity includes the diagonal and all collision cases. -/
theorem branchingProduct_eq_gammaGap {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {mu : Fin n → ℕ} {lam : Fin (n + 1) → ℕ}
    (hmu : Antitone mu) (hi : Interlaces mu lam) :
    branchingProduct delta mu lam = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then
        (gammaGap delta (j.val - i.val) (mu i - lam j.succ) /
          gammaGap delta (j.val - i.val) (mu i - mu j)) *
        (gammaGap delta (j.val - i.val) (lam i.castSucc - mu j) /
          gammaGap delta (j.val - i.val) (lam i.castSucc - lam j.succ))
      else 1 := by
  unfold branchingProduct
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with hij
  · exact branchFactor_eq_gammaGap hd ((hmu hij).trans (hi i).2) (hmu hij) (hi j).1
  · rfl

end CBetaE

end
