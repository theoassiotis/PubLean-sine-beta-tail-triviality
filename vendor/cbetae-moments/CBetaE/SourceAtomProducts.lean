/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SourceGapFamily
public import CBetaE.EdgeAtomProducts
public import CBetaE.RegularisedEdgeAtoms
public import CBetaE.DensityContinuity
public import CBetaE.PatternWeightLimit
public import CBetaE.PatternPowerBounds

/-! # Exact identification of the full source weight with the affine-gap family -/

@[expose] public section

namespace CBetaE.Continuous

theorem paired_gamma_powers (g : ℝ) (m : ℕ) :
    (∏ r : Fin m, g ^ r.val) * (∏ r : Fin m, g ^ (r.val + 1)) = g ^ (m ^ 2) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
  have h : (∑ r : Fin m, r.val) + (∑ r : Fin m, (r.val + 1)) = m ^ 2 := by
    exact_mod_cast sum_paired_edge_lengths m
  rw [h]

theorem sourceAtom_product_eq_density {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    affinePowerProduct (sourceGap k q) (sourcePower k q delta) x =
      Real.Gamma delta ^ ((k * q) ^ 2) * (arrayDensity k q delta hd x).toReal := by
  have hl (r : Fin (k * q)) :
      affinePowerProduct (edgeGap (leftAffineEntry r.val (by omega))
        (leftAffineEntry (r.val + 1) r.isLt)) (edgePower delta) x =
      Real.Gamma delta ^ r.val * branchingLimitProduct delta
        (leftRow (restore x) r.val (by omega)) (leftRow (restore x) (r.val + 1) r.isLt) := by
    have h := edgeAtom_product_eq_limit hd (leftAffineEntry r.val (by omega))
      (leftAffineEntry (r.val + 1) r.isLt) x
      (by simpa only [leftAffineEntry_apply] using leftRow_strictAnti hx r.val (by omega))
      (by simpa only [leftAffineEntry_apply] using hx.2.1 r.val r.isLt)
    simpa only [leftAffineEntry_apply] using h
  have hr (r : Fin (k * q)) :
      affinePowerProduct (edgeGap (rightAffineEntry (r.val + 1) r.isLt)
        (extendedRightAffineEntry r.val (by omega))) (edgePower delta) x =
      Real.Gamma delta ^ (r.val + 1) * branchingLimitProduct delta
        (rightRow (restore x) (r.val + 1) r.isLt)
        (edgeExtension (rightRow (restore x) r.val (by omega))) := by
    have h := edgeAtom_product_eq_limit hd (rightAffineEntry (r.val + 1) r.isLt)
      (extendedRightAffineEntry r.val (by omega)) x
      (by simpa only [rightAffineEntry_apply] using rightRow_strictAnti hx (r.val + 1) r.isLt)
      (by simpa only [rightAffineEntry_apply, extendedRightAffineEntry_apply] using
        rightRow_strictly_interlaces_extension hx r.val r.isLt)
    simpa only [rightAffineEntry_apply, extendedRightAffineEntry_apply] using h
  unfold affinePowerProduct
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, sourceGap, sourcePower,
    Real.rpow_zero, Finset.prod_const_one, mul_one]
  change (∏ r : Fin (k * q), affinePowerProduct (edgeGap (leftAffineEntry r.val (by omega))
      (leftAffineEntry (r.val + 1) r.isLt)) (edgePower delta) x) *
    (∏ r : Fin (k * q), affinePowerProduct (edgeGap (rightAffineEntry (r.val + 1) r.isLt)
      (extendedRightAffineEntry r.val (by omega))) (edgePower delta) x) = _
  simp_rw [hl, hr]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    arrayDensity_toReal_eq_realArrayDensity hd hx,
    ← paired_gamma_powers (Real.Gamma delta) (k * q)]
  unfold realArrayDensity
  ring

theorem edgeExtension_scaled_eq {r N : ℕ} (hN : 0 < N) (y : Fin r → ℕ)
    (i : Fin (r + 2)) :
    edgeExtension (fun j => (y j : ℝ) / N) i = (CBetaE.edgeExtension N y i : ℝ) / N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [edgeExtension, CBetaE.edgeExtension, Fin.cons_zero, div_self hN']
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [edgeExtension, CBetaE.edgeExtension, Fin.cons_succ, Fin.snoc_last,
        Nat.cast_zero, zero_div]
    · simp only [edgeExtension, CBetaE.edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]

theorem sourceAtom_regularised_eq_weight {N k q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (delta : ℝ) (a : IPattern N k q) :
    regularisedAffinePowerProduct (sourceGap k q) (sourcePower k q delta) (1 / N)
        (restrict (normalisedSquare a.val)) =
      a.val.regularisedWeight delta / (N : ℝ) ^ (((k * q : ℕ) : ℝ) ^ 2 * (delta - 1)) := by
  let x := restrict (normalisedSquare a.val)
  have hl (r : Fin (k * q)) := regularised_edgeAtom_product hN delta
    (a.val.left.row r.val (by omega)) (a.val.left.row (r.val + 1) r.isLt)
    (a.val.left.antitone_row _ _) (a.val.left.interlaces _ _)
    (leftAffineEntry r.val (by omega)) (leftAffineEntry (r.val + 1) r.isLt) x
    (by intro i; rw [leftAffineEntry_apply, restore_normalisedSquare hN hq, leftRow_normalisedSquare])
    (by intro i; rw [leftAffineEntry_apply, restore_normalisedSquare hN hq, leftRow_normalisedSquare])
  have hr (r : Fin (k * q)) := regularised_edgeAtom_product hN delta
    (a.val.right.row (r.val + 1) r.isLt)
    (CBetaE.edgeExtension N (a.val.right.row r.val (by omega)))
    (a.val.right.antitone_row _ _)
    (CBetaE.interlaces_edgeExtension (a.val.right.interlaces _ _) (a.val.right_le _ _))
    (rightAffineEntry (r.val + 1) r.isLt) (extendedRightAffineEntry r.val (by omega)) x
    (by intro i; rw [rightAffineEntry_apply, restore_normalisedSquare hN hq, rightRow_normalisedSquare])
    (by
      intro i
      rw [extendedRightAffineEntry_apply, restore_normalisedSquare hN hq]
      have he : rightRow (normalisedSquare a.val) r.val (by omega) =
          fun j => (a.val.right.row r.val (by omega) j : ℝ) / N :=
        funext (rightRow_normalisedSquare a.val r.val (by omega))
      rw [he, edgeExtension_scaled_eq hN])
  unfold regularisedAffinePowerProduct
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, sourceGap, sourcePower,
    Real.rpow_zero, Finset.prod_const_one, mul_one]
  change (∏ r : Fin (k * q), regularisedAffinePowerProduct
      (edgeGap (leftAffineEntry r.val (by omega)) (leftAffineEntry (r.val + 1) r.isLt))
        (edgePower delta) (1 / N) x) *
    (∏ r : Fin (k * q), regularisedAffinePowerProduct
      (edgeGap (rightAffineEntry (r.val + 1) r.isLt) (extendedRightAffineEntry r.val (by omega)))
        (edgePower delta) (1 / N) x) = _
  simp_rw [hl, hr]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm,
    denominator_pattern_degree delta (k * q) hN]
  rfl

end CBetaE.Continuous

end
