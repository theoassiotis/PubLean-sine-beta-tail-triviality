/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedResidualSupport

/-! # Forced-node normalization including zero source coefficients -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem topStripSourceCoefficient_forced_union {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (a : Finset (Fin (n + 1))) (ha : Disjoint ((upperStripDefects mu top).map Fin.castSuccEmb) a) :
    topStripSourceCoefficient delta mu top (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) =
    forcedSourceCoefficient delta mu top *
      restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) a := by
  by_cases hv : ∃ hs : top.CanRaiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a),
      Interlaces mu.val (top.raiseSet (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) hs).val
  · obtain ⟨hs, hi⟩ := hv
    rw [topStripSourceCoefficient_of_supported delta mu top _ hs hi]
    exact source_top_forced_strip_normalization hd mu top hlow hupp a ha hs hi
  · have hz : topStripSourceCoefficient delta mu top (((upperStripDefects mu top).map Fin.castSuccEmb) ∪ a) = 0 := by
      by_contra hn
      exact hv (topStripSourceCoefficient_support_of_ne_zero delta mu top _ hn)
    have hr : restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) a = 0 := by
      by_contra hn
      exact hv (top_forced_residual_support hd mu top hlow hupp a ha hn)
    rw [hz, hr, mul_zero]

theorem lowerStripSourceCoefficient_forced_union {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (b : Finset (Fin n)) (hb : Disjoint (upperStripDefects mu top) b) :
    lowerStripSourceCoefficient delta mu top ((upperStripDefects mu top) ∪ b) =
    forcedSourceCoefficient delta mu top *
      restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) b := by
  by_cases hv : ∃ s : LowerPredecessorStripIndex mu top ((upperStripDefects mu top) ∪ b).card,
      s.val = (upperStripDefects mu top) ∪ b
  · obtain ⟨s, he⟩ := hv
    have hcoef := lowerStripSourceCoefficient_of_predecessor delta s
    rw [he] at hcoef
    rw [hcoef]
    have h := source_lower_forced_strip_normalization hd mu top hlow hupp s
    have hb' : s.val \ upperStripDefects mu top = b := by
      rw [he, Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_iff_disjoint.mpr hb.symm
    rw [hb', he] at h
    exact h
  · have hz : lowerStripSourceCoefficient delta mu top ((upperStripDefects mu top) ∪ b) = 0 := by
      by_contra hn
      exact hv (lowerStripSourceCoefficient_support_of_ne_zero delta mu top _ hn)
    have hr : restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
        (fun j => signatureSpectralNode delta mu j + (delta - 1))
        (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
        (Finset.univ \ upperStripDefects mu top) b = 0 := by
      by_contra hn
      exact hv (lower_forced_residual_support hd mu top hlow hupp b hb hn)
    rw [hz, hr, mul_zero]

theorem topStripSourceCoefficient_forced {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (s : Finset (Fin (n + 1))) :
    topStripSourceCoefficient delta mu top s =
    if (upperStripDefects mu top).map Fin.castSuccEmb ⊆ s then
      forcedSourceCoefficient delta mu top *
        restrictedUpperKernel (1 - delta) (signatureSpectralNode delta top)
          (fun j => signatureSpectralNode delta mu j + (delta - 1))
          (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
          (Finset.univ \ upperStripDefects mu top) (s \ (upperStripDefects mu top).map Fin.castSuccEmb)
    else 0 := by
  let f := (upperStripDefects mu top).map Fin.castSuccEmb
  by_cases hf : f ⊆ s
  · rw [ite_eq_left hf]
    have hrec : f ∪ (s \ f) = s := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hf
    have hdisj : Disjoint f (s \ f) := Finset.disjoint_left.mpr (fun k hk hs => (Finset.mem_sdiff.mp hs).2 hk)
    have h := topStripSourceCoefficient_forced_union hd mu top hlow hupp (s \ f) hdisj
    rwa [hrec] at h
  · rw [ite_eq_right hf]
    by_contra hn
    obtain ⟨hs, hi⟩ := topStripSourceCoefficient_support_of_ne_zero delta mu top s hn
    let a : TopStripIndex mu top s.card := ⟨s, rfl, hs, hi⟩
    apply hf
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact (topStrip_forced_at_upper_wall a j ((mem_upperStripDefects mu top j).mp hj)).1

theorem lowerStripSourceCoefficient_forced {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (s : Finset (Fin n)) :
    lowerStripSourceCoefficient delta mu top s =
    if upperStripDefects mu top ⊆ s then
      forcedSourceCoefficient delta mu top *
        restrictedLowerKernel (1 - delta) (signatureSpectralNode delta top)
          (fun j => signatureSpectralNode delta mu j + (delta - 1))
          (Finset.univ \ (upperStripDefects mu top).map Fin.castSuccEmb)
          (Finset.univ \ upperStripDefects mu top) (s \ upperStripDefects mu top)
    else 0 := by
  let d := upperStripDefects mu top
  by_cases hd' : d ⊆ s
  · rw [ite_eq_left hd']
    have hrec : d ∪ (s \ d) = s := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hd'
    have hdisj : Disjoint d (s \ d) := Finset.disjoint_left.mpr (fun k hk hs => (Finset.mem_sdiff.mp hs).2 hk)
    have h := lowerStripSourceCoefficient_forced_union hd mu top hlow hupp (s \ d) hdisj
    rwa [hrec] at h
  · rw [ite_eq_right hd']
    by_contra hn
    obtain ⟨a, ha⟩ := lowerStripSourceCoefficient_support_of_ne_zero delta mu top s hn
    apply hd'
    simpa only [ha] using predecessorStrip_defects_subset a

end CBetaE

end
