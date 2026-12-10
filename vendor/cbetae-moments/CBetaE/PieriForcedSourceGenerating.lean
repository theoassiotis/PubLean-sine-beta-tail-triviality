/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriForcedCoefficientExtension
public import CBetaE.PieriForcedSubsetSum
public import CBetaE.PieriGenericKernel

/-! # The source generating identity for every feasible base pair

The forced coordinates contribute a common positive source coefficient and
a common monomial. The retained-node kernel supplies the factor 1+t.
Only a finite set of exceptional positive parameters is excluded here.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem remaining_shifted_nodes_ne {n : ℕ} {delta : ℝ}
    (mu : Signature n) (top : Signature (n + 1))
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) (i : Fin (n + 1)) (j : Fin n)
    (hj : j ∉ upperStripDefects mu top) :
    signatureSpectralNode delta top i ≠ signatureSpectralNode delta mu j + (delta - 1) := by
  intro he
  have hcross : (top.val i : ℝ) - mu.val j + delta * ((j.val : ℝ) - i.val + 1) = delta - 1 := by
    rw [← signatureSpectralNode_cross_sub]
    linarith only [he]
  by_cases hij : i.val = j.val
  · have heq : i = j.castSucc := Fin.ext hij
    have hp : (mu.val j : ℝ) ≤ top.val i := by
      have h : mu.val j ≤ top.val j.castSucc := le_of_not_gt (by simpa only [mem_upperStripDefects] using hj)
      exact_mod_cast (heq ▸ h)
    have hv : (i.val : ℝ) = j.val := by exact_mod_cast hij
    rw [hv] at hcross
    nlinarith only [hcross, hp]
  · have hn : (j.val : ℝ) - i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij)
    have heq : delta = ((mu.val j : ℝ) - top.val i - 1) / ((j.val : ℝ) - i.val) := by
      apply (eq_div_iff hn).mpr
      nlinarith only [hcross]
    apply hgeneric
    rw [pieriExceptionalParameters, heq]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

theorem source_strip_generating_generic {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (mu : Signature n) (top : Signature (n + 1))
    (hlow : ∀ k, top.val k.succ ≤ mu.val k) (hupp : ∀ k, mu.val k ≤ top.val k.castSucc + 1)
    (hgeneric : delta ∉ pieriExceptionalParameters mu top) (t : ℝ) :
    (∑ s : Finset (Fin (n + 1)), t ^ s.card * topStripSourceCoefficient delta mu top s) =
      (1 + t) * ∑ s : Finset (Fin n), t ^ s.card * lowerStripSourceCoefficient delta mu top s := by
  let d := upperStripDefects mu top
  let f := d.map Fin.castSuccEmb
  let i := (Finset.univ : Finset (Fin (n + 1))) \ f
  let j := (Finset.univ : Finset (Fin n)) \ d
  let x := signatureSpectralNode delta top
  let y : Fin n → ℝ := fun k => signatureSpectralNode delta mu k + (delta - 1)
  let c := forcedSourceCoefficient delta mu top
  have hcard : i.card = j.card + 1 := by
    dsimp only [i, j, f]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hdc : d.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_le_card (Finset.subset_univ d))
    omega
  have hx : ∀ a ∈ i, ∀ b ∈ i, x a = x b → a = b := fun a _ b _ h =>
    (signatureSpectralNode_strictAnti hd top).injective h
  have hy : ∀ a ∈ j, ∀ b ∈ j, y a = y b → a = b := fun a _ b _ h =>
    (signatureSpectralNode_strictAnti hd mu).injective (add_right_cancel h)
  have hxy : ∀ a ∈ i, ∀ b ∈ j, x a ≠ y b := fun a _ b hb =>
    remaining_shifted_nodes_ne mu top hgeneric a b (Finset.mem_sdiff.mp hb).2
  have hker := restricted_kernel_generating x y i j (1 - delta) t hcard hx hy hxy
  have htop : (∑ s : Finset (Fin (n + 1)), t ^ s.card * topStripSourceCoefficient delta mu top s) =
      t ^ d.card * c * ∑ s ∈ i.powerset, t ^ s.card * restrictedUpperKernel (1 - delta) x y i j s := by
    simp_rw [topStripSourceCoefficient_forced hd mu top hlow hupp]
    have h := sum_powerset_forced_scaled (Finset.univ : Finset (Fin (n + 1))) f
      (Finset.subset_univ _) t c (restrictedUpperKernel (1 - delta) x y i j)
    simpa only [Finset.powerset_univ, f, Finset.card_map] using h
  have hlower : (∑ s : Finset (Fin n), t ^ s.card * lowerStripSourceCoefficient delta mu top s) =
      t ^ d.card * c * ∑ s ∈ j.powerset, t ^ s.card * restrictedLowerKernel (1 - delta) x y i j s := by
    simp_rw [lowerStripSourceCoefficient_forced hd mu top hlow hupp]
    have h := sum_powerset_forced_scaled (Finset.univ : Finset (Fin n)) d
      (Finset.subset_univ _) t c (restrictedLowerKernel (1 - delta) x y i j)
    simpa only [Finset.powerset_univ] using h
  rw [htop, hlower, hker]
  ring

end CBetaE

end
