/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.GeneratingPieri
public import CBetaE.PrefixJackPatterns

/-! # Finite dual Cauchy for the actual branching-defined Jack polynomials

The two parameters are delta and its reciprocal, with the monic source
normalization. The sum ranges over all shapes in the finite rectangle.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_conjugateBranchPaths {R : Type*} [AddCommMonoid R] (n m : ℕ)
    (f : ConjugateBranchPath n m → R) :
    (∑ lam : BoundedSignature n (m + 1), ∑ nu : LowerSignature
      (lam.val.conjugateIn (m + 1) lam.property), f ⟨lam, nu⟩) =
      ∑ mu : BoundedSignature n m, ∑ s : mu.val.AllStrips, f (stripPathToBranchPath ⟨mu, s⟩) := by
  have h := Fintype.sum_equiv (conjugateStripPathEquiv n m)
    (fun p => f (stripPathToBranchPath p)) f (fun _ => rfl)
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at h
  exact h.symm

theorem stripPath_degree {n m : ℕ} (p : BoundedStripPath n m) :
    rowSum ((stripPathToBranchPath p).1.val.conjugateIn (m + 1)
        (stripPathToBranchPath p).1.property).val - rowSum (stripPathToBranchPath p).2.val.val =
      p.2.val.card := by
  rw [Signature.rowSum_conjugateIn]
  change rowSum p.2.raised.val - rowSum (p.1.val.conjugateIn m p.1.property).val = _
  rw [Signature.rowSum_conjugateIn]
  change rowSum (p.1.val.raiseSet p.2.val p.2.property).val - rowSum p.1.val.val = _
  rw [Signature.rowSum_raiseSet, Nat.add_sub_cancel_left]

                                                                          
                                          
noncomputable def dualCauchySum {R : Type*} [CommRing R] (coeff : ℝ →+* R)
    {n m : ℕ} (delta : ℝ) (hd : 0 < delta) (x : Fin n → R) (y : Fin m → R) : R :=
  ∑ lam : BoundedSignature n m,
    MvPolynomial.eval₂ coeff x (jackPolynomial delta hd lam.val) *
      MvPolynomial.eval₂ coeff y
        (jackPolynomial delta⁻¹ (inv_pos.mpr hd) (lam.val.conjugateIn m lam.property))

theorem eval₂_jackPolynomial_branching {R : Type*} [CommRing R] (coeff : ℝ →+* R)
    {m : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature (m + 1)) (y : Fin (m + 1) → R) :
    MvPolynomial.eval₂ coeff y (jackPolynomial delta hd top) =
      ∑ nu : LowerSignature top, coeff (branchingProduct delta nu.val.val top.val) *
        MvPolynomial.eval₂ coeff (fun j => y j.castSucc) (jackPolynomial delta hd nu.val) *
          y (Fin.last m) ^ (rowSum top.val - rowSum nu.val.val) := by
  rw [jackPolynomial_branching]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename, Function.comp_def]

theorem dualCauchySum_succ {R : Type*} [CommRing R] (coeff : ℝ →+* R)
    {n m : ℕ} {delta : ℝ} (hd : 0 < delta) (x : Fin n → R) (y : Fin (m + 1) → R) :
    dualCauchySum coeff delta hd x y =
      (∏ i, (1 + x i * y (Fin.last m))) *
        dualCauchySum coeff delta hd x (fun j => y j.castSucc) := by
  let f : ConjugateBranchPath n m → R := fun p =>
    MvPolynomial.eval₂ coeff x (jackPolynomial delta hd p.1.val) *
      (coeff (branchingProduct delta⁻¹ p.2.val.val
        (p.1.val.conjugateIn (m + 1) p.1.property).val) *
        MvPolynomial.eval₂ coeff (fun j => y j.castSucc)
          (jackPolynomial delta⁻¹ (inv_pos.mpr hd) p.2.val) *
          y (Fin.last m) ^ (rowSum (p.1.val.conjugateIn (m + 1) p.1.property).val - rowSum p.2.val.val))
  have hstart : dualCauchySum coeff delta hd x y =
      ∑ lam : BoundedSignature n (m + 1), ∑ nu : LowerSignature
        (lam.val.conjugateIn (m + 1) lam.property), f ⟨lam, nu⟩ := by
    unfold dualCauchySum
    simp_rw [eval₂_jackPolynomial_branching coeff (inv_pos.mpr hd), mul_sum]
    rfl
  rw [hstart, sum_conjugateBranchPaths]
  unfold dualCauchySum
  rw [mul_sum]
  apply sum_congr rfl
  intro mu _
  have hterm (s : mu.val.AllStrips) : f (stripPathToBranchPath ⟨mu, s⟩) =
      (coeff (stripHookProduct delta mu.val s.val) *
        MvPolynomial.eval₂ coeff x (jackPolynomial delta hd s.raised) * y (Fin.last m) ^ s.val.card) *
      MvPolynomial.eval₂ coeff (fun j => y j.castSucc)
        (jackPolynomial delta⁻¹ (inv_pos.mpr hd) (mu.val.conjugateIn m mu.property)) := by
    have hc := stripHookProduct_eq_branchingProduct_conjugate hd mu.val s.val s.property mu.property
    change stripHookProduct delta mu.val s.val = branchingProduct delta⁻¹
      (mu.val.conjugateIn m mu.property).val
      (s.raised.conjugateIn (m + 1) (mu.val.raiseSet_width s.val s.property mu.property)).val at hc
    have he := stripPath_degree (⟨mu, s⟩ : BoundedStripPath n m)
    dsimp only [f]
    rw [he]
    change MvPolynomial.eval₂ coeff x (jackPolynomial delta hd s.raised) *
        (coeff (branchingProduct delta⁻¹ (mu.val.conjugateIn m mu.property).val
          (s.raised.conjugateIn (m + 1) (mu.val.raiseSet_width s.val s.property mu.property)).val) *
          MvPolynomial.eval₂ coeff (fun j => y j.castSucc)
            (jackPolynomial delta⁻¹ (inv_pos.mpr hd) (mu.val.conjugateIn m mu.property)) *
              y (Fin.last m) ^ s.val.card) = _
    rw [← hc]
    ring
  simp_rw [hterm]
  rw [← sum_mul, ← jackPolynomial_generating_pieri coeff x (y (Fin.last m)) hd mu.val]
  ring

theorem dualCauchySum_zero {R : Type*} [CommRing R] (coeff : ℝ →+* R)
    {n : ℕ} {delta : ℝ} (hd : 0 < delta) (x : Fin n → R) (y : Fin 0 → R) :
    dualCauchySum coeff delta hd x y = 1 := by
  let z : BoundedSignature n 0 := ⟨constantSignature n 0, fun _ => le_rfl⟩
  have hz (lam : BoundedSignature n 0) : lam = z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have := lam.property i
    change lam.val.val i = 0
    omega
  have : Subsingleton (BoundedSignature n 0) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  have hconj : z.val.conjugateIn 0 z.property = constantSignature 0 0 := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  rw [dualCauchySum, Fintype.sum_subsingleton _ z, hconj]
  change MvPolynomial.eval₂ coeff x (jackPolynomial delta hd (constantSignature n 0)) * _ = _
  rw [jackPolynomial_constantSignature hd, jackPolynomial_constantSignature (inv_pos.mpr hd)]
  simp only [pow_zero, MvPolynomial.eval₂_one, mul_one]

                                                                           
                                                                         
theorem finite_dual_Cauchy_eval₂ {R : Type*} [CommRing R] (coeff : ℝ →+* R)
    {n m : ℕ} {delta : ℝ} (hd : 0 < delta) (x : Fin n → R) (y : Fin m → R) :
    dualCauchySum coeff delta hd x y = ∏ i, ∏ j, (1 + x i * y j) := by
  induction m with
  | zero =>
    rw [dualCauchySum_zero coeff hd]
    simp only [Fin.prod_univ_zero, prod_const_one]
  | succ m ih =>
    rw [dualCauchySum_succ coeff hd, ih]
    simp only [Fin.prod_univ_castSucc, prod_mul_distrib]
    exact mul_comm _ _

/-- The polynomial identity in two independent finite alphabets. -/
theorem jackPolynomial_dual_Cauchy {n m : ℕ} {delta : ℝ} (hd : 0 < delta) :
    (∏ i : Fin n, ∏ j : Fin m,
      (1 + MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin n ⊕ Fin m) ℝ)) =
      ∑ lam : BoundedSignature n m,
        MvPolynomial.rename Sum.inl (jackPolynomial delta hd lam.val) *
          MvPolynomial.rename Sum.inr (jackPolynomial delta⁻¹ (inv_pos.mpr hd)
            (lam.val.conjugateIn m lam.property)) := by
  have h := finite_dual_Cauchy_eval₂
    (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n ⊕ Fin m) ℝ) hd
    (fun i => MvPolynomial.X (Sum.inl i)) (fun j => MvPolynomial.X (Sum.inr j))
  simpa only [dualCauchySum, MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def,
    MvPolynomial.algebraMap_eq, Function.comp_def] using h.symm

/-- Finite dual Cauchy for the original complex branching evaluation. -/
theorem jackEvaluation_dual_Cauchy {n m : ℕ} {delta : ℝ} (hd : 0 < delta)
    (x : Fin n → ℂ) (y : Fin m → ℂ) :
    (∏ i, ∏ j, (1 + x i * y j)) =
      ∑ lam : BoundedSignature n m, jackEvaluation delta hd lam.val x *
        jackEvaluation delta⁻¹ (inv_pos.mpr hd) (lam.val.conjugateIn m lam.property) y := by
  have h := finite_dual_Cauchy_eval₂ Complex.ofRealHom hd x y
  simpa only [dualCauchySum, eval₂_jackPolynomial] using h.symm

end CBetaE

end
