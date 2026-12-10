module

public import SineBetaMom.CJVerticalPathBound
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace SineBetaMom

private theorem cjVerticalDiffusion_suffix_eq_sub (f : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ Finset.range n \ Finset.range (n - k), f j) =
      (∑ j ∈ Finset.range n, f j) - ∑ j ∈ Finset.range (n - k), f j := by
  have h := Finset.sum_sdiff (f := f) (Finset.range_mono (Nat.sub_le n k))
  linarith

/-- The harmonic sum controlling the Brownian time at a finite prefix. -/
theorem cjVerticalDiffusion_harmonic_exact {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ Finset.range n \ Finset.range (n-k), 1 / ((j : ℝ) + 1)) +
      Real.log (1 - (k : ℝ) / ((n : ℝ) + 1)) =
        Real.eulerMascheroniSeq n - Real.eulerMascheroniSeq (n-k) := by
  have hCast (m : ℕ) : (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) = (harmonic m : ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv, one_div, Nat.cast_add]
  rw [cjVerticalDiffusion_suffix_eq_sub _ hk, hCast, hCast]
  have hRatio : 1 - (k : ℝ) / ((n : ℝ) + 1) =
      (((n-k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [Nat.cast_sub hk]
    field_simp
    ring
  rw [hRatio, Real.log_div (by positivity) (by positivity), Real.eulerMascheroniSeq,
    Real.eulerMascheroniSeq]
  ring

/-- A bulk prefix leaves a diverging number of disk steps. -/
theorem cjVerticalDiffusion_remaining_tendsto {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ}
    (ht : t < 1)
    (hRatio : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    Tendsto (fun n => n - k n) atTop atTop := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hBase : Tendsto (fun n => 1 - (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1-t)) :=
    tendsto_const_nhds.sub hRatio
  have hRem : Tendsto (fun n => ((n-k n : ℕ) : ℝ) + 1) atTop atTop := by
    convert hN.atTop_mul_pos (sub_pos.mpr ht) hBase using 1
    funext n
    rw [Nat.cast_sub (hk n)]
    field_simp
    ring
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  simpa only [add_neg_cancel_right] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hRem

/-- The uniform log-moment error actually vanishes in the bulk. Absolute
summability cancels the Gamma tails, and the two harmonic remainders have
the same Euler--Mascheroni limit. This scalar theorem allows every fixed
real signed tilt; no global last-cell moment restriction is needed. -/
theorem tendsto_cjVerticalGammaLog_prefix {β : ℝ} (hβ : 0 < β) (d r : ℝ)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hRatio : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    Tendsto (fun n => ∑ j ∈ Finset.range (k n),
      cjVerticalGammaLog (β * ((n-j : ℕ) : ℝ) / 2) d r) atTop
      (𝓝 ((2*r*(d-r)/β) * Real.log (1-t))) := by
  let a := β / 2
  let q := r * (d-r) / a
  let e (j : ℕ) := cjVerticalGammaLog (a * ((j : ℝ) + 1)) d r +
    r * (d-r) / (a * ((j : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hS : Summable e := (summable_abs_cjVerticalGammaLog_remainder ha d r).of_abs
  have hTail := cjVerticalDiffusion_remaining_tendsto hk ht hRatio
  have hE : Tendsto (fun n => (∑ j ∈ Finset.range n, e j) -
      ∑ j ∈ Finset.range (n-k n), e j) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using hS.hasSum.tendsto_sum_nat.sub (hS.hasSum.tendsto_sum_nat.comp hTail)
  have hH : Tendsto (fun n => Real.eulerMascheroniSeq n - Real.eulerMascheroniSeq (n-k n))
      atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using Real.tendsto_eulerMascheroniSeq.sub
      (Real.tendsto_eulerMascheroniSeq.comp hTail)
  have hL := (tendsto_const_nhds.sub hRatio).log (sub_pos.mpr ht).ne'
  have hTotal := (hE.sub (hH.const_mul q)).add (hL.const_mul q)
  have hq : q = 2*r*(d-r)/β := by dsimp [q,a]; field_simp
  simp only [mul_zero, sub_zero, zero_add, hq] at hTotal
  apply hTotal.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  have hkn := hk n
  let I := Finset.range n \ Finset.range (n-k n)
  have hShape : (∑ j ∈ Finset.range (k n), cjVerticalGammaLog (β * ((n-j : ℕ) : ℝ) / 2) d r) =
      ∑ j ∈ I, cjVerticalGammaLog (a * ((j : ℝ) + 1)) d r := by
    rw [← sum_range_rev_shape_eq_suffix _ (hk n)]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    have hj' := Finset.mem_range.mp hj
    rw [← Nat.cast_succ, show n-j = (n-1-j).succ by omega]
    dsimp [a]
    ring
  have hError : (∑ j ∈ I, e j) =
      (∑ j ∈ I, cjVerticalGammaLog (a * ((j : ℝ) + 1)) d r) +
        q * (∑ j ∈ I, 1 / ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [e,q]
    field_simp [ha.ne']
  have hHarmonic := cjVerticalDiffusion_harmonic_exact (hk n)
  change (∑ j ∈ I, 1 / ((j : ℝ) + 1)) + Real.log (1 - (k n : ℝ) / ((n : ℝ) + 1)) = _ at hHarmonic
  rw [← cjVerticalDiffusion_suffix_eq_sub e (hk n)]
  change (∑ j ∈ I, e j) - (2*r*(d-r)/β) *
    (Real.eulerMascheroniSeq n - Real.eulerMascheroniSeq (n-k n)) +
    (2*r*(d-r)/β) * Real.log (1-(k n : ℝ)/((n : ℝ)+1)) = _
  rw [← hq, hError, ← hHarmonic, hShape]
  ring

end SineBetaMom

end
