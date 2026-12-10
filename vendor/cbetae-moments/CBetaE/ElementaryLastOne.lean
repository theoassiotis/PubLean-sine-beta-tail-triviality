/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.HomogeneousLastOne
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Homogeneity and last-variable specialization of elementary polynomials -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem isHomogeneous_esymm {n : ℕ} (r : ℕ) :
    (MvPolynomial.esymm (Fin n) ℝ r).IsHomogeneous r := by
  unfold MvPolynomial.esymm
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hp := MvPolynomial.IsHomogeneous.prod s (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℝ i)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.mp hs).2] using hp

theorem esymm_fin_succ {n : ℕ} (r : ℕ) :
    MvPolynomial.esymm (Fin (n + 1)) ℝ (r + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) ℝ (r + 1)) +
      MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) ℝ r) := by
  let u := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
  have hlast : Fin.last n ∉ u := by simp [u]
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) u := by
    simpa only [Finset.cons_eq_insert] using Fin.univ_castSuccEmb n
  have hdisj : Disjoint (u.powersetCard (r + 1)) ((u.powersetCard r).image (insert (Fin.last n))) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    exact hlast ((Finset.mem_powersetCard.mp ha).1 (Finset.mem_insert_self _ _))
  have hnot (s : Finset (Fin (n + 1))) {k : ℕ} (hs : s ∈ u.powersetCard k) : Fin.last n ∉ s :=
    fun h => hlast ((Finset.mem_powersetCard.mp hs).1 h)
  have hinj : Set.InjOn (insert (Fin.last n)) (↑(u.powersetCard r) : Set (Finset (Fin (n + 1)))) := by
    intro a ha b hb hab
    have h := congrArg (fun s : Finset (Fin (n + 1)) => s.erase (Fin.last n)) hab
    simpa [hnot a ha, hnot b hb] using h
  have hsmall (k : ℕ) :
      (∑ s ∈ u.powersetCard k, ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) ℝ k) := by
    rw [show u = (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb from rfl,
      Finset.powersetCard_map, Finset.sum_map]
    change (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∏ i ∈ s.map Fin.castSuccEmb, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)) = _
    simp only [Finset.prod_map, Fin.castSuccEmb_apply, MvPolynomial.esymm,
      map_sum, map_prod, MvPolynomial.rename_X]
  have hbig : (∑ s ∈ u.powersetCard r, ∏ i ∈ insert (Fin.last n) s,
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ)) =
      MvPolynomial.X (Fin.last n) * ∑ s ∈ u.powersetCard r, ∏ i ∈ s, MvPolynomial.X i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    exact Finset.prod_insert (hnot s hs)
  rw [MvPolynomial.esymm, huniv, Finset.powersetCard_succ_insert hlast,
    Finset.sum_union hdisj, Finset.sum_image hinj, hbig, hsmall (r + 1), hsmall r]

theorem lastOneHom_esymm {n : ℕ} (r : ℕ) :
    lastOneHom n (MvPolynomial.esymm (Fin (n + 1)) ℝ (r + 1)) =
      MvPolynomial.rename Fin.rev (MvPolynomial.esymm (Fin n) ℝ (r + 1)) +
      MvPolynomial.rename Fin.rev (MvPolynomial.esymm (Fin n) ℝ r) := by
  rw [esymm_fin_succ, map_add, map_mul, lastOneHom_rename_castSucc,
    lastOneHom_rename_castSucc, lastOneHom_X_last, one_mul]

end CBetaE

end
