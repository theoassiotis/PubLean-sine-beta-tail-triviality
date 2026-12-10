/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriWallInterlacing

/-! # The source coefficient diamond at an upper branching wall

Simultaneously raising an equal upper/lower part identifies the old top
kernel term with the new lower kernel term. The two checked coefficient
bridges then prove the boundary coefficient identity without divisions.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem pieri_wall_kernel_identity {n : ℕ} (delta : ℝ)
    (nu : Signature n) (top : Signature (n + 1)) (k : Fin n)
    (hk : nu.CanRaise k) (ht : top.CanRaise k.castSucc)
    (hwall : nu.val k = top.val k.castSucc) :
    topPieriKernelTerm delta nu top k.castSucc =
      lowerPieriKernelTerm delta (nu.raise k hk) (top.raise k.castSucc ht) k := by
  let x := signatureSpectralNode delta top
  let y := signatureSpectralNode delta nu
  let f : Fin (n + 1) → ℝ := fun i => (x k.castSucc - x i + 1 - delta) / (x k.castSucc - x i)
  let g : Fin n → ℝ := fun j => (x k.castSucc - y j) / (x k.castSucc - y j + 1 - delta)
  have hdiff : x k.castSucc - y k = delta := by
    dsimp only [x, y]
    rw [signatureSpectralNode_cross_sub, ← hwall]
    simp only [Fin.val_castSucc, sub_self, zero_add, mul_one]
  have hx : x k.castSucc = y k + delta := by linarith
  have hgk : g k = delta := by
    dsimp only [g]
    rw [hdiff, show delta + 1 - delta = 1 by ring, div_one]
  have hfirst :
      (∏ j ∈ Finset.univ.erase k,
        (signatureSpectralNode delta (nu.raise k hk) k -
          signatureSpectralNode delta (nu.raise k hk) j + delta - 1) /
        (signatureSpectralNode delta (nu.raise k hk) k -
          signatureSpectralNode delta (nu.raise k hk) j)) =
      ∏ j ∈ Finset.univ.erase k, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp only [signatureSpectralNode_raise, hne, ite_true, ite_false, add_zero]
    dsimp only [g, y]
    rw [hx]
    congr 1 <;> ring
  have hcross (i : Fin (n + 1)) :
      (signatureSpectralNode delta (top.raise k.castSucc ht) i -
        signatureSpectralNode delta (nu.raise k hk) k) /
        (signatureSpectralNode delta (top.raise k.castSucc ht) i -
          signatureSpectralNode delta (nu.raise k hk) k + 1 - delta) =
      if i = k.castSucc then delta else f i := by
    by_cases hi : i = k.castSucc
    · subst i
      simp only [signatureSpectralNode_raise, ite_true]
      change ((x k.castSucc + 1 - (y k + 1)) /
        (x k.castSucc + 1 - (y k + 1) + 1 - delta)) = delta
      rw [show x k.castSucc + 1 - (y k + 1) = delta by linarith,
        show delta + 1 - delta = 1 by ring, div_one]
    · simp only [signatureSpectralNode_raise, hi, ite_true, ite_false, add_zero]
      change (x i - (y k + 1)) / (x i - (y k + 1) + 1 - delta) = f i
      calc
        _ = (-(x k.castSucc - x i + 1 - delta)) / (-(x k.castSucc - x i)) := by
          congr 1 <;> rw [hx] <;> ring
        _ = _ := neg_div_neg_eq _ _
  have hsecond :
      (∏ i : Fin (n + 1),
        (signatureSpectralNode delta (top.raise k.castSucc ht) i -
          signatureSpectralNode delta (nu.raise k hk) k) /
        (signatureSpectralNode delta (top.raise k.castSucc ht) i -
          signatureSpectralNode delta (nu.raise k hk) k + 1 - delta)) =
      delta * ∏ i ∈ Finset.univ.erase k.castSucc, f i := by
    simp_rw [hcross]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k.castSucc)]
    simp only [ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [(Finset.mem_erase.mp hi).1, ite_false]
  dsimp only [topPieriKernelTerm, lowerPieriKernelTerm]
  rw [hfirst, hsecond]
  change (∏ i ∈ Finset.univ.erase k.castSucc, f i) * (∏ j : Fin n, g j) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hgk]
  ring

/-- The only nonzero off-support coefficient diamond, with the actual source
products and explicit hook coefficients, for every positive parameter. -/
theorem source_pieri_wall_coefficient {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (nu : Signature n) (top : Signature (n + 1)) (hi : Interlaces nu.val top.val)
    (k : Fin n) (hk : nu.CanRaise k) (ht : top.CanRaise k.castSucc)
    (hwall : nu.val k = top.val k.castSucc) :
    oneBoxHookProduct delta top k.castSucc *
      branchingProduct delta (nu.raise k hk).val (top.raise k.castSucc ht).val =
        oneBoxHookProduct delta nu k * branchingProduct delta nu.val top.val := by
  have hiTop := interlaces_raise_top_at_wall nu top hi k hk hwall ht
  have hiBoth := interlaces_raise_both_at_wall nu top hi k hk hwall ht
  have htop := source_top_pieri_coefficient_identity hd nu top k.castSucc ht hi hiTop
  have hlower := source_lower_pieri_coefficient_identity hd nu (top.raise k.castSucc ht) k hk hiTop hiBoth
  rw [← pieri_wall_kernel_identity delta nu top k hk ht hwall] at hlower
  have hA := (branchingProduct_pos hd nu.property hiTop).ne'
  apply mul_right_cancel₀ hA
  calc
    _ = branchingProduct delta (nu.raise k hk).val (top.raise k.castSucc ht).val *
        (oneBoxHookProduct delta top k.castSucc *
          branchingProduct delta nu.val (top.raise k.castSucc ht).val) := by ring
    _ = branchingProduct delta (nu.raise k hk).val (top.raise k.castSucc ht).val *
        (branchingProduct delta nu.val top.val * topPieriKernelTerm delta nu top k.castSucc) := by
      rw [htop]
    _ = branchingProduct delta nu.val top.val *
        (branchingProduct delta (nu.raise k hk).val (top.raise k.castSucc ht).val *
          topPieriKernelTerm delta nu top k.castSucc) := by ring
    _ = branchingProduct delta nu.val top.val *
        (oneBoxHookProduct delta nu k * branchingProduct delta nu.val (top.raise k.castSucc ht).val) := by
      rw [← hlower]
    _ = _ := by ring

end CBetaE

end
