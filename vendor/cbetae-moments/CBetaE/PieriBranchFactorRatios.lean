/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact one-box shifts of the source branching factors

These identities use the original Pochhammer definition. In particular they
include zero Pochhammer length, rather than presuming strict interlacing.
-/

@[expose] public section

namespace CBetaE

/-- Shifting the start of a rising factorial by one, including length zero. -/
theorem rising_start_shift {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    rising (x + 1) m = rising x m * (x + m) / x := by
  apply (eq_div_iff hx).mpr
  have hl : rising x (m + 1) = x * rising (x + 1) m := by
    simp only [rising, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
  have hr : rising x (m + 1) = rising x m * (x + m) := by
    rw [rising_eq_prod, Finset.prod_range_succ, ← rising_eq_prod]
  rw [mul_comm, ← hl, hr]

/-- Increasing `a=lam_i` in one source factor gives an explicit rational ratio. -/
theorem branchFactor_succ_a {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) :
    let u : ℝ := (a : ℝ) - c + delta * s + 1
    let v : ℝ := (a : ℝ) - c + delta * s + delta
    branchFactor delta (a + 1) b c d s = branchFactor delta a b c d s *
      ((u + (c - d : ℕ)) * v) / (u * (v + (c - d : ℕ))) := by
  dsimp only
  let u : ℝ := (a : ℝ) - c + delta * s + 1
  let v : ℝ := (a : ℝ) - c + delta * s + delta
  let w : ℝ := (b : ℝ) - c + delta * s + 1
  have hgap : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hgapb : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (add_nonneg hgap hs) zero_lt_one
  have hv : 0 < v := add_pos_of_nonneg_of_pos (add_nonneg hgap hs) hd
  have hw : 0 < w := add_pos_of_nonneg_of_pos (add_nonneg hgapb hs) zero_lt_one
  have hvlen : v + (c - d : ℕ) ≠ 0 := (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg _)).ne'
  have hsu : ((a + 1 : ℕ) : ℝ) - c + delta * s + 1 = u + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, u]
    ring
  have hsv : ((a + 1 : ℕ) : ℝ) - c + delta * s + delta = v + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, v]
    ring
  unfold branchFactor
  rw [hsu, hsv, rising_start_shift hu.ne', rising_start_shift hv.ne']
  change (rising ((b : ℝ) - c + delta * s + delta) (c - d) *
    (rising u (c - d) * (u + (c - d : ℕ)) / u)) /
    (rising w (c - d) * (rising v (c - d) * (v + (c - d : ℕ)) / v)) =
    (rising ((b : ℝ) - c + delta * s + delta) (c - d) * rising u (c - d)) /
    (rising w (c - d) * rising v (c - d)) * ((u + (c - d : ℕ)) * v) /
      (u * (v + (c - d : ℕ)))
  field_simp [hu.ne', hv.ne', hvlen, (rising_pos hv (c - d)).ne',
    (rising_pos hw (c - d)).ne']

/-- Increasing `b=mu_i` gives the complementary explicit rational ratio. -/
theorem branchFactor_succ_b {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) :
    let u : ℝ := (b : ℝ) - c + delta * s + delta
    let v : ℝ := (b : ℝ) - c + delta * s + 1
    branchFactor delta a (b + 1) c d s = branchFactor delta a b c d s *
      ((u + (c - d : ℕ)) * v) / (u * (v + (c - d : ℕ))) := by
  dsimp only
  let u : ℝ := (b : ℝ) - c + delta * s + delta
  let v : ℝ := (b : ℝ) - c + delta * s + 1
  let w : ℝ := (a : ℝ) - c + delta * s + delta
  have hgap : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hgapa : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (add_nonneg hgap hs) hd
  have hv : 0 < v := add_pos_of_nonneg_of_pos (add_nonneg hgap hs) zero_lt_one
  have hw : 0 < w := add_pos_of_nonneg_of_pos (add_nonneg hgapa hs) hd
  have hvlen : v + (c - d : ℕ) ≠ 0 := (add_pos_of_pos_of_nonneg hv (Nat.cast_nonneg _)).ne'
  have hsu : ((b + 1 : ℕ) : ℝ) - c + delta * s + delta = u + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, u]
    ring
  have hsv : ((b + 1 : ℕ) : ℝ) - c + delta * s + 1 = v + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, v]
    ring
  unfold branchFactor
  rw [hsu, hsv, rising_start_shift hu.ne', rising_start_shift hv.ne']
  change ((rising u (c - d) * (u + (c - d : ℕ)) / u) *
    rising ((a : ℝ) - c + delta * s + 1) (c - d)) /
    ((rising v (c - d) * (v + (c - d : ℕ)) / v) * rising w (c - d)) =
    (rising u (c - d) * rising ((a : ℝ) - c + delta * s + 1) (c - d)) /
    (rising v (c - d) * rising w (c - d)) * ((u + (c - d : ℕ)) * v) /
      (u * (v + (c - d : ℕ)))
  field_simp [hu.ne', hv.ne', hvlen, (rising_pos hv (c - d)).ne',
    (rising_pos hw (c - d)).ne']

/-- Removing the last factor from each Pochhammer gives the lower-endpoint ratio. -/
theorem branchFactor_length_step {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) (hdc : d < c) :
    let m := c - (d + 1)
    let u : ℝ := (b : ℝ) - c + delta * s + delta
    let v : ℝ := (a : ℝ) - c + delta * s + 1
    let w : ℝ := (b : ℝ) - c + delta * s + 1
    let z : ℝ := (a : ℝ) - c + delta * s + delta
    branchFactor delta a b c d s = branchFactor delta a b c (d + 1) s *
      ((u + m) * (v + m)) / ((w + m) * (z + m)) := by
  dsimp only
  let m := c - (d + 1)
  let u : ℝ := (b : ℝ) - c + delta * s + delta
  let v : ℝ := (a : ℝ) - c + delta * s + 1
  let w : ℝ := (b : ℝ) - c + delta * s + 1
  let z : ℝ := (a : ℝ) - c + delta * s + delta
  have haR : 0 ≤ (a : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast ha)
  have hbR : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hb)
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hw : 0 < w := add_pos_of_nonneg_of_pos (add_nonneg hbR hs) zero_lt_one
  have hz : 0 < z := add_pos_of_nonneg_of_pos (add_nonneg haR hs) hd
  have hwm : w + m ≠ 0 := (add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg _)).ne'
  have hzm : z + m ≠ 0 := (add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg _)).ne'
  have hstep (t : ℝ) : rising t (m + 1) = rising t m * (t + m) := by
    rw [rising_eq_prod, Finset.prod_range_succ, ← rising_eq_prod]
  change (rising u (c - d) * rising v (c - d)) / (rising w (c - d) * rising z (c - d)) =
    (rising u m * rising v m) / (rising w m * rising z m) *
      ((u + m) * (v + m)) / ((w + m) * (z + m))
  rw [show c - d = m + 1 by dsimp [m]; omega]
  simp_rw [hstep]
  field_simp [hwm, hzm, (rising_pos hw m).ne', (rising_pos hz m).ne']

/-- Increasing the lower entry `c=mu_j` changes both starts and Pochhammer length. -/
theorem branchFactor_succ_c {delta : ℝ} (hd : 0 < delta) {a b c d s : ℕ}
    (ha : c < a) (hb : c < b) (hdc : d ≤ c) :
    let u : ℝ := (b : ℝ) - c + delta * s + delta
    let v : ℝ := (a : ℝ) - c + delta * s + 1
    let w : ℝ := (b : ℝ) - c + delta * s + 1
    let z : ℝ := (a : ℝ) - c + delta * s + delta
    branchFactor delta a b (c + 1) d s = branchFactor delta a b c d s *
      ((u - 1) * (v - 1)) / ((w - 1) * (z - 1)) := by
  dsimp only
  let u : ℝ := (b : ℝ) - c + delta * s + delta
  let v : ℝ := (a : ℝ) - c + delta * s + 1
  let w : ℝ := (b : ℝ) - c + delta * s + 1
  let z : ℝ := (a : ℝ) - c + delta * s + delta
  have haR : 1 ≤ (a : ℝ) - c := by
    have h : (c : ℝ) + 1 ≤ a := by exact_mod_cast ha
    linarith
  have hbR : 1 ≤ (b : ℝ) - c := by
    have h : (c : ℝ) + 1 ≤ b := by exact_mod_cast hb
    linarith
  have hs : 0 ≤ delta * (s : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg s)
  have hw : 0 < w := by dsimp [w]; linarith
  have hz : 0 < z := by dsimp [z]; linarith
  have hw1 : w - 1 ≠ 0 := by dsimp [w]; linarith
  have hz1 : z - 1 ≠ 0 := by dsimp [z]; linarith
  have hlen : c + 1 - d = (c - d) + 1 := by omega
  have hshift (q : ℝ) : rising (q - 1) ((c - d) + 1) = (q - 1) * rising q (c - d) := by
    simp only [rising, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, sub_add_cancel]
  have hsu : (b : ℝ) - (c + 1 : ℕ) + delta * s + delta = u - 1 := by
    simp only [Nat.cast_add, Nat.cast_one, u]
    ring
  have hsv : (a : ℝ) - (c + 1 : ℕ) + delta * s + 1 = v - 1 := by
    simp only [Nat.cast_add, Nat.cast_one, v]
    ring
  have hsw : (b : ℝ) - (c + 1 : ℕ) + delta * s + 1 = w - 1 := by
    simp only [Nat.cast_add, Nat.cast_one, w]
    ring
  have hsz : (a : ℝ) - (c + 1 : ℕ) + delta * s + delta = z - 1 := by
    simp only [Nat.cast_add, Nat.cast_one, z]
    ring
  unfold branchFactor
  rw [hsu, hsv, hsw, hsz, hlen]
  simp_rw [hshift]
  change ((u - 1) * rising u (c - d) * ((v - 1) * rising v (c - d))) /
      ((w - 1) * rising w (c - d) * ((z - 1) * rising z (c - d))) =
    (rising u (c - d) * rising v (c - d)) / (rising w (c - d) * rising z (c - d)) *
      ((u - 1) * (v - 1)) / ((w - 1) * (z - 1))
  field_simp [hw1, hz1, (rising_pos hw (c - d)).ne', (rising_pos hz (c - d)).ne']

/-- Raising the first top part in the complete source branching product.
This is an exact arbitrary-rank product ratio, including weak interlacing. -/
theorem branchingProduct_raise_first {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu tail : Fin (n + 1) → ℕ) (a : ℕ) (hmu : Antitone mu) (ha : mu 0 ≤ a) :
    branchingProduct delta mu (Fin.cons (a + 1) tail) =
      branchingProduct delta mu (Fin.cons a tail) *
        ∏ j : Fin (n + 1),
          (((a : ℝ) - mu j + delta * j.val + 1 + (mu j - tail j : ℕ)) *
            ((a : ℝ) - mu j + delta * j.val + delta)) /
          (((a : ℝ) - mu j + delta * j.val + 1) *
            ((a : ℝ) - mu j + delta * j.val + delta + (mu j - tail j : ℕ))) := by
  have hf :
      (∏ j : Fin (n + 1), branchFactor delta (a + 1) (mu 0) (mu j) (tail j) j.val) =
      (∏ j : Fin (n + 1), branchFactor delta a (mu 0) (mu j) (tail j) j.val) *
        ∏ j : Fin (n + 1),
          (((a : ℝ) - mu j + delta * j.val + 1 + (mu j - tail j : ℕ)) *
            ((a : ℝ) - mu j + delta * j.val + delta)) /
          (((a : ℝ) - mu j + delta * j.val + 1) *
            ((a : ℝ) - mu j + delta * j.val + delta + (mu j - tail j : ℕ))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simpa only [mul_div_assoc] using branchFactor_succ_a hd (d := tail j) (s := j.val)
      ((hmu (Fin.zero_le j)).trans ha) (hmu (Fin.zero_le j))
  have hsplit (z : ℕ) : branchingProduct delta mu (Fin.cons z tail) =
      (∏ j : Fin (n + 1), branchFactor delta z (mu 0) (mu j) (tail j) j.val) *
        ∏ i : Fin n, ∏ j : Fin (n + 1),
          if i.succ ≤ j then branchFactor delta (tail i.castSucc) (mu i.succ)
            (mu j) (tail j) (j.val - i.succ.val) else 1 := by
    unfold branchingProduct
    conv_lhs => rw [Fin.prod_univ_succ]
    simp only [Fin.zero_le, ite_true, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Nat.sub_zero, Fin.castSucc_succ]
  rw [hsplit (a + 1), hsplit a, hf]
  ring

end CBetaE

end
