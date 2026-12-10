/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriLowerBoundary
public import CBetaE.PieriTopBoundary

/-! # The source kernel identity away from a finite exceptional set

The exceptional parameters are listed explicitly. Their exclusions are
removed later by continuity of the actual source sums.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- A finite set containing every pole of the shifted combined-node argument. -/
noncomputable def pieriExceptionalParameters {n : ℕ}
    (mu : Signature n) (top : Signature (n + 1)) : Finset ℝ :=
  insert 1 (Finset.univ.biUnion fun i : Fin (n + 1) =>
    Finset.univ.image fun j : Fin n =>
      ((mu.val j : ℝ) - top.val i - 1) / ((j.val : ℝ) - i.val))

theorem pieri_shifted_nodes_ne {n : ℕ} {delta : ℝ}
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (hd : delta ∉ pieriExceptionalParameters mu top) (i : Fin (n + 1)) (j : Fin n) :
    signatureSpectralNode delta top i ≠ signatureSpectralNode delta mu j + delta - 1 := by
  intro he
  have hcross : (top.val i : ℝ) - mu.val j + delta * ((j.val : ℝ) - i.val + 1) = delta - 1 := by
    rw [← signatureSpectralNode_cross_sub]
    linarith
  by_cases hij : i.val = j.val
  · have heq : i = j.castSucc := Fin.ext hij
    have hp : (mu.val j : ℝ) ≤ top.val i := by exact_mod_cast (heq ▸ (hi j).2)
    have hv : (i.val : ℝ) = j.val := by exact_mod_cast hij
    rw [hv] at hcross
    nlinarith only [hcross, hp]
  · have hn : (j.val : ℝ) - i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij)
    have heq : delta = ((mu.val j : ℝ) - top.val i - 1) / ((j.val : ℝ) - i.val) := by
      apply (eq_div_iff hn).mpr
      nlinarith only [hcross]
    apply hd
    rw [pieriExceptionalParameters, heq]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

theorem pieri_combined_nodes_injective {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) :
    Function.Injective (Sum.elim (signatureSpectralNode delta top)
      (fun j => signatureSpectralNode delta mu j + delta - 1)) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      exact congrArg Sum.inl ((signatureSpectralNode_strictAnti hd top).injective hab)
    | inr j =>
      exact False.elim (pieri_shifted_nodes_ne mu top hi hgeneric i j hab)
  | inr i =>
    cases b with
    | inl j =>
      exact False.elim (pieri_shifted_nodes_ne mu top hi hgeneric j i hab.symm)
    | inr j =>
      have he : signatureSpectralNode delta mu i = signatureSpectralNode delta mu j := by
        change _ + delta - 1 = _ + delta - 1 at hab
        linarith
      exact congrArg Sum.inr ((signatureSpectralNode_strictAnti hd mu).injective he)

/-- Lagrange interpolation gives the desired difference away from finitely many parameters. -/
theorem pieri_kernel_sum_generic {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1)) (hi : Interlaces mu.val top.val)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) :
    (∑ k : Fin (n + 1), topPieriKernelTerm delta mu top k) -
      (∑ k : Fin n, lowerPieriKernelTerm delta mu top k) = 1 := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta mu
  have ht : (1 : ℝ) - delta ≠ 0 := by
    intro he
    have heq : delta = 1 := by linarith
    apply hgeneric
    rw [heq, pieriExceptionalParameters]
    exact Finset.mem_insert_self _ _
  have h := pieri_rational_kernel_one x (fun j => y j + delta - 1)
    (pieri_combined_nodes_injective hd mu top hi hgeneric) (1 - delta) ht
  have htop (a b : ℝ) : a - b + (1 - delta) = a - b + 1 - delta := by ring
  have hcross (a b : ℝ) :
      (a - (b + delta - 1) - (1 - delta)) / (a - (b + delta - 1)) =
        (a - b) / (a - b + 1 - delta) := by
    congr 1 <;> ring
  have hlower (a b : ℝ) :
      ((a + delta - 1) - (b + delta - 1) - (1 - delta)) /
          ((a + delta - 1) - (b + delta - 1)) =
        (a - b + delta - 1) / (a - b) := by
    congr 1 <;> ring
  simp_rw [hlower, hcross, htop] at h
  change (∑ k : Fin (n + 1), topPieriKernelTerm delta mu top k) -
    (∑ k : Fin n, lowerPieriKernelTerm delta mu top k) = _ at h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] using h

end CBetaE

end
