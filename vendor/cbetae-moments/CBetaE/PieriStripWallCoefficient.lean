/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripInsertion
public import CBetaE.PieriWallCoefficient

/-! # Simultaneous source coefficient diamond at upper branching walls

The proof increases the selected coordinates in ascending order. Each
one-box source identity is applied to a proved interlacing intermediate
pair. The extra hook factors agree in the two rows and cancel positively.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem stripInsertionCorrection_cast_wall {n : ℕ} (delta : ℝ)
    (nu : Signature n) (top : Signature (n + 1)) (k : Fin n) (s : Finset (Fin n))
    (hk : nu.val k = top.val k.castSucc) (hs : ∀ j ∈ s, nu.val j = top.val j.castSucc) :
    stripInsertionCorrection delta top k.castSucc (s.map Fin.castSuccEmb) =
      stripInsertionCorrection delta nu k s := by
  unfold stripInsertionCorrection
  rw [Finset.prod_map]
  simp only [Fin.castSuccEmb_apply]
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  calc
    _ = (signatureSpectralNode delta top k.castSucc - signatureSpectralNode delta top j.castSucc) + 1 := by ring
    _ = (signatureSpectralNode delta nu k - signatureSpectralNode delta nu j) + 1 := by
      rw [signatureSpectralNode_sub, signatureSpectralNode_sub, hk, hs j hj]
      rfl
    _ = _ := by ring

theorem source_strip_wall_coefficient {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (nu : Signature n) (top : Signature (n + 1)) (hi : Interlaces nu.val top.val)
    (d : Finset (Fin n)) (hnu : nu.CanRaiseSet d)
    (ht : top.CanRaiseSet (d.map Fin.castSuccEmb))
    (hwall : ∀ k ∈ d, nu.val k = top.val k.castSucc) :
    stripHookProduct delta top (d.map Fin.castSuccEmb) *
      branchingProduct delta (nu.raiseSet d hnu).val (top.raiseSet (d.map Fin.castSuccEmb) ht).val =
      stripHookProduct delta nu d * branchingProduct delta nu.val top.val := by
  induction d using Finset.induction_on_min generalizing nu top with
  | empty =>
    have hn : nu.raiseSet ∅ hnu = nu := by
      apply Subtype.ext
      funext j
      simp only [Signature.raiseSet_val, Finset.notMem_empty, ite_false, Nat.add_zero]
    have ht0 : top.raiseSet (Finset.map Fin.castSuccEmb ∅) ht = top := by
      apply Subtype.ext
      funext j
      simp only [Signature.raiseSet_val, Finset.map_empty, Finset.notMem_empty, ite_false, Nat.add_zero]
    rw [hn, ht0, Finset.map_empty, stripHookProduct_empty, stripHookProduct_empty]
  | insert k s hmin ih =>
    have hks : k ∉ s := fun h => lt_irrefl _ (hmin k h)
    have hkNu : nu.CanRaise k := nu.canRaise_of_min_insert k s hnu hmin
    have hwk : nu.val k = top.val k.castSucc := hwall k (Finset.mem_insert_self _ _)
    have hkTop : top.CanRaise k.castSucc := canRaise_top_of_interlacing_wall nu top hi k hkNu hwk
    have htopInsert : top.CanRaiseSet (insert k.castSucc (s.map Fin.castSuccEmb)) := by
      simpa only [Finset.map_insert, Fin.castSuccEmb_apply] using ht
    have hminTop : ∀ j ∈ s.map Fin.castSuccEmb, k.castSucc < j := by
      intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hj
      exact Fin.castSucc_lt_castSucc_iff.mpr (hmin l hl)
    have hksTop : k.castSucc ∉ s.map Fin.castSuccEmb := by simpa using hks
    have hnRest := nu.canRaiseSet_after_min_insert k s hnu hkNu hks
    have htRest := top.canRaiseSet_after_min_insert k.castSucc (s.map Fin.castSuccEmb) htopInsert hkTop hksTop
    have hiRest := interlaces_raise_both_at_wall nu top hi k hkNu hwk hkTop
    have hwRest : ∀ j ∈ s, (nu.raise k hkNu).val j = (top.raise k.castSucc hkTop).val j.castSucc := by
      intro j hj
      have hjk := ne_of_gt (hmin j hj)
      have hcast : j.castSucc ≠ k.castSucc := fun h => hjk (Fin.castSucc_inj.mp h)
      simpa only [Signature.raise_val, hjk, hcast, ite_false, Nat.add_zero] using
        hwall j (Finset.mem_insert_of_mem hj)
    have hstep := ih (nu.raise k hkNu) (top.raise k.castSucc hkTop) hiRest hnRest htRest hwRest
    have hnFinal := nu.raiseSet_after_min_insert k s hnu hkNu hks
    have htFinal : (top.raise k.castSucc hkTop).raiseSet (s.map Fin.castSuccEmb) htRest =
        top.raiseSet ((insert k s).map Fin.castSuccEmb) ht := by
      simpa only [Finset.map_insert, Fin.castSuccEmb_apply] using
        top.raiseSet_after_min_insert k.castSucc (s.map Fin.castSuccEmb) htopInsert hkTop hksTop
    rw [hnFinal, htFinal] at hstep
    have hone := source_pieri_wall_coefficient hd nu top hi k hkNu hkTop hwk
    have htopHook := stripHookProduct_min_insert delta top k.castSucc (s.map Fin.castSuccEmb) hkTop hminTop
    have hnuHook := stripHookProduct_min_insert delta nu k s hkNu hmin
    have hcorr := stripInsertionCorrection_cast_wall delta nu top k s hwk
      (fun j hj => hwall j (Finset.mem_insert_of_mem hj))
    rw [hcorr] at htopHook
    have htopHook' : oneBoxHookProduct delta top k.castSucc *
        stripHookProduct delta (top.raise k.castSucc hkTop) (s.map Fin.castSuccEmb) =
        stripHookProduct delta top ((insert k s).map Fin.castSuccEmb) * stripInsertionCorrection delta nu k s := by
      simpa only [Finset.map_insert, Fin.castSuccEmb_apply] using htopHook
    have hpos := stripInsertionCorrection_pos hd nu k s hnu hkNu hmin
    apply mul_right_cancel₀ hpos.ne'
    calc
      _ = (stripHookProduct delta top ((insert k s).map Fin.castSuccEmb) *
          stripInsertionCorrection delta nu k s) *
          branchingProduct delta (nu.raiseSet (insert k s) hnu).val
            (top.raiseSet ((insert k s).map Fin.castSuccEmb) ht).val := by ring
      _ = (oneBoxHookProduct delta top k.castSucc *
          stripHookProduct delta (top.raise k.castSucc hkTop) (s.map Fin.castSuccEmb)) *
          branchingProduct delta (nu.raiseSet (insert k s) hnu).val
            (top.raiseSet ((insert k s).map Fin.castSuccEmb) ht).val := by rw [htopHook']
      _ = oneBoxHookProduct delta top k.castSucc *
          (stripHookProduct delta (nu.raise k hkNu) s *
            branchingProduct delta (nu.raise k hkNu).val (top.raise k.castSucc hkTop).val) := by
        rw [mul_assoc, hstep]
      _ = stripHookProduct delta (nu.raise k hkNu) s *
          (oneBoxHookProduct delta top k.castSucc *
            branchingProduct delta (nu.raise k hkNu).val (top.raise k.castSucc hkTop).val) := by ring
      _ = stripHookProduct delta (nu.raise k hkNu) s *
          (oneBoxHookProduct delta nu k * branchingProduct delta nu.val top.val) := by rw [hone]
      _ = (oneBoxHookProduct delta nu k * stripHookProduct delta (nu.raise k hkNu) s) *
          branchingProduct delta nu.val top.val := by ring
      _ = (stripHookProduct delta nu (insert k s) * stripInsertionCorrection delta nu k s) *
          branchingProduct delta nu.val top.val := by rw [hnuHook]
      _ = _ := by ring

end CBetaE

end
