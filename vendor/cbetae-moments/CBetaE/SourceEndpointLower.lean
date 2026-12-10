/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingEndpointLower
public import CBetaE.PairedRowProducts
public import CBetaE.BlockFaceCoordinates
public import CBetaE.SourceDensityMass

/-! # A lower bound for the full source density by its off-block endpoint factors -/

@[expose] public section

open Finset
open scoped ENNReal

namespace CBetaE.Continuous

noncomputable def offEndpointProduct (k q : ℕ) (delta : ℝ) (x : FreeIndex k q → ℝ) : ℝ :=
  ∏ p : OffSquareIndex k q, (restore x p.val * (1 - restore x p.val)) ^ (delta - 1)

theorem sourceAtom_allEndpoints_lower {k q : ℕ} {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    (∏ p : SquareIndex (k * q), (restore x p * (1 - restore x p)) ^ (delta - 1)) ≤
      affinePowerProduct (sourceGap k q) (sourcePower k q delta) x := by
  have hL (r : Fin (k * q)) : endpointPowerProduct delta (leftRow (restore x) r.val (by omega)) ≤
      affinePowerProduct (edgeGap (leftAffineEntry r.val (by omega))
        (leftAffineEntry (r.val + 1) r.isLt)) (edgePower delta) x := by
    rw [edgeAtom_product_eq_limit hd _ _ x
      (by simpa only [leftAffineEntry_apply] using leftRow_strictAnti hx r.val (by omega))
      (by simpa only [leftAffineEntry_apply] using hx.2.1 r.val r.isLt)]
    simp only [leftAffineEntry_apply]
    exact branchingLimitProduct_endpoint_lower hd hd' (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)
      (fun _ => hx.1 _) (fun _ => ⟨(hx.1 _).1.le, (hx.1 _).2.le⟩)
  have hR (r : Fin (k * q)) : endpointPowerProduct delta (rightRow (restore x) (r.val + 1) r.isLt) ≤
      affinePowerProduct (edgeGap (rightAffineEntry (r.val + 1) r.isLt)
        (extendedRightAffineEntry r.val (by omega))) (edgePower delta) x := by
    rw [edgeAtom_product_eq_limit hd _ _ x
      (by simpa only [rightAffineEntry_apply] using rightRow_strictAnti hx (r.val + 1) r.isLt)
      (by simpa only [rightAffineEntry_apply, extendedRightAffineEntry_apply] using rightRow_strictly_interlaces_extension hx r.val r.isLt)]
    simp only [rightAffineEntry_apply, extendedRightAffineEntry_apply]
    apply branchingLimitProduct_endpoint_lower hd hd' (rightRow_strictAnti hx _ _)
      (rightRow_strictly_interlaces_extension hx r.val r.isLt) (fun _ => hx.1 _)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [edgeExtension]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · norm_num [edgeExtension]
      · simpa only [edgeExtension, Fin.cons_succ, Fin.snoc_castSucc] using
          (show 0 ≤ rightRow (restore x) r.val (by omega) j ∧ rightRow (restore x) r.val (by omega) j ≤ 1 from
            ⟨(hx.1 _).1.le, (hx.1 _).2.le⟩)
  have hLp : (∏ r : Fin (k * q), endpointPowerProduct delta (leftRow (restore x) r.val (by omega))) ≤
      ∏ r : Fin (k * q), affinePowerProduct (edgeGap (leftAffineEntry r.val (by omega))
        (leftAffineEntry (r.val + 1) r.isLt)) (edgePower delta) x :=
    Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun i _ =>
      (Real.rpow_pos_of_pos (mul_pos (hx.1 _).1 (sub_pos.mpr (hx.1 _).2)) _).le) (fun r _ => hL r)
  have hRp : (∏ r : Fin (k * q), endpointPowerProduct delta (rightRow (restore x) (r.val + 1) r.isLt)) ≤
      ∏ r : Fin (k * q), affinePowerProduct (edgeGap (rightAffineEntry (r.val + 1) r.isLt)
        (extendedRightAffineEntry r.val (by omega))) (edgePower delta) x :=
    Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun i _ =>
      (Real.rpow_pos_of_pos (mul_pos (hx.1 _).1 (sub_pos.mpr (hx.1 _).2)) _).le) (fun r _ => hR r)
  have hL0 : 0 ≤ ∏ r : Fin (k * q), endpointPowerProduct delta (leftRow (restore x) r.val (by omega)) :=
    Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun i _ =>
      (Real.rpow_pos_of_pos (mul_pos (hx.1 _).1 (sub_pos.mpr (hx.1 _).2)) _).le
  have hR0 : 0 ≤ ∏ r : Fin (k * q), endpointPowerProduct delta (rightRow (restore x) (r.val + 1) r.isLt) :=
    Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun i _ =>
      (Real.rpow_pos_of_pos (mul_pos (hx.1 _).1 (sub_pos.mpr (hx.1 _).2)) _).le
  rw [← paired_row_product (restore x) (fun t => (t * (1 - t)) ^ (delta - 1))]
  unfold affinePowerProduct
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, sourceGap, sourcePower,
    Real.rpow_zero, Finset.prod_const_one, mul_one]
  exact mul_le_mul hLp hRp hR0 (hL0.trans hLp)

/-- Every retained block factor is at least one for delta<=1, so it can be
removed from this lower bound without changing the singular normal variables. -/
theorem offEndpointProduct_le_sourceAtom {k q : ℕ} {delta : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    offEndpointProduct k q delta x ≤ affinePowerProduct (sourceGap k q) (sourcePower k q delta) x := by
  let f (p : SquareIndex (k * q)) := (restore x p * (1 - restore x p)) ^ (delta - 1)
  have hf (p) : 1 ≤ f p := by
    have hp : 0 < restore x p * (1 - restore x p) := mul_pos (hx.1 p).1 (sub_pos.mpr (hx.1 p).2)
    have hp1 : restore x p * (1 - restore x p) ≤ 1 := by nlinarith [(hx.1 p).1, (hx.1 p).2]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hp1 (by linarith)
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (IsDiagonalBlock q) f
  have hblock : 1 ≤ ∏ p : BlockSquareIndex k q, f p.val := Finset.one_le_prod₀ fun p _ => hf p.val
  have hoff : 0 ≤ ∏ p : OffSquareIndex k q, f p.val := Finset.prod_nonneg fun p _ => zero_le_one.trans (hf p.val)
  calc
    _ ≤ (∏ p : BlockSquareIndex k q, f p.val) * ∏ p : OffSquareIndex k q, f p.val :=
      le_mul_of_one_le_left hoff hblock
    _ = ∏ p, f p := hsplit
    _ ≤ _ := sourceAtom_allEndpoints_lower hd hd' hx

end CBetaE.Continuous

end
