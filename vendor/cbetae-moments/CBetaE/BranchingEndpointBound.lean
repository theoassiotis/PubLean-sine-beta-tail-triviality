/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingAffineBase

/-! # A sharp endpoint bound for the continuous branching base -/

@[expose] public section

open Finset
open scoped ENNReal

namespace CBetaE

/-- The positive delta=2 base is bounded by the product of the lower row's
endpoint variances. This bound retains the vanishing at every endpoint. -/
theorem branchingLimitProduct_two_le_endpoint (n : ℕ) :
    ∀ (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ), StrictAnti y →
      (∀ i, z i.succ < y i ∧ y i < z i.castSucc) →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      branchingLimitProduct 2 y z ≤ selbergEndpointProduct 2 2 y := by
  induction n with
  | zero => intro y z _ _ _; simp [branchingLimitProduct, selbergEndpointProduct]
  | succ n ih =>
    intro y z hy hi hz
    have hzS := strictly_interlacing_upper_strictAnti hi
    let A := z 0
    let B := z (Fin.last (n + 1))
    let L := A - B
    have hAB : B < A := hzS (by change (0 : ℕ) < n + 1; omega)
    have hL : 0 < L := sub_pos.mpr hAB
    have hyA (i : Fin (n + 1)) : y i < A :=
      (hi i).2.trans_le (hzS.antitone (Fin.zero_le _))
    have hyB (i : Fin (n + 1)) : B < y i :=
      (hzS.antitone (Fin.le_last _)).trans_lt (hi i).1
    let yn : Fin (n + 1) → ℝ := fun i => (y i - B) / L
    let zn : Fin (n + 2) → ℝ := fun i => (z i - B) / L
    have hiN : ∀ i, zn i.succ < yn i ∧ yn i < zn i.castSucc := by
      intro i
      exact ⟨(div_lt_div_iff_of_pos_right hL).mpr (sub_lt_sub_right (hi i).1 B),
        (div_lt_div_iff_of_pos_right hL).mpr (sub_lt_sub_right (hi i).2 B)⟩
    have hyN : StrictAnti yn := by
      intro i j hij
      exact (div_lt_div_iff_of_pos_right hL).mpr (sub_lt_sub_right (hy hij) B)
    have hyR : yn ∈ orderedUnitRegion (n + 1) := by
      refine ⟨hyN, fun i => ⟨div_pos (sub_pos.mpr (hyB i)) hL, ?_⟩⟩
      apply (div_lt_one hL).mpr
      change y i - B < A - B
      exact sub_lt_sub_right (hyA i) B
    let vn : Fin n → ℝ := fun i => zn i.succ.castSucc
    have hiV : ∀ i, yn i.succ < vn i ∧ vn i < yn i.castSucc := by
      intro i
      refine ⟨(hiN i.succ).2, ?_⟩
      simpa only [Fin.succ_castSucc] using (hiN i.castSucc).1
    have hvR := interlacingBox_mem_orderedUnitRegion hyR hiV
    have hI := ih vn yn hvR.1 hiV (fun i => ⟨(hyR.2 i).1.le, (hyR.2 i).2.le⟩)
    have hext : Continuous.edgeExtension vn = zn := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (1 : ℝ) = (A - B) / L
        exact (div_self hL.ne').symm
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Continuous.edgeExtension, Fin.cons_succ, Fin.snoc_last]
          change (0 : ℝ) = (B - B) / L
          simp
        · simp only [Continuous.edgeExtension, Fin.cons_succ, Fin.snoc_castSucc]
          rfl
    have hE := branchingDensity_endpoint_identity (by norm_num : (0 : ℝ) < 2) hyR hiV
    have hEReal := congrArg ENNReal.toReal hE
    have hratio : 0 < selbergEndpointProduct 2 2 yn / (Real.Gamma 2 * selbergEndpointProduct 2 2 vn) :=
      div_pos (selbergEndpointProduct_pos 2 2 hyR)
        (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (selbergEndpointProduct_pos 2 2 hvR))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio.le,
      branchingDensity_toReal_eq_limit (by norm_num) hyN (Continuous.strictly_interlaces_edgeExtension hiV hyR.2),
      branchingDensity_toReal_eq_limit (by norm_num) hvR.1 hiV, hext] at hEReal
    norm_num only [Real.Gamma_two, one_mul] at hEReal
    have hN : branchingLimitProduct 2 yn zn ≤ selbergEndpointProduct 2 2 yn := by
      rw [hEReal]
      calc
        _ ≤ (selbergEndpointProduct 2 2 yn / selbergEndpointProduct 2 2 vn) * selbergEndpointProduct 2 2 vn :=
          mul_le_mul_of_nonneg_left hI (by simpa only [Real.Gamma_two, one_mul] using hratio.le)
        _ = _ := div_mul_cancel₀ _ (selbergEndpointProduct_pos 2 2 hvR).ne'
    have hinvY : (fun i => B + L * yn i) = y := by
      funext i
      dsimp only [yn]
      field_simp [hL.ne']
      ring
    have hinvZ : (fun i => B + L * zn i) = z := by
      funext i
      dsimp only [zn]
      field_simp [hL.ne']
      ring
    have hscale := branchingLimitProduct_two_affine hL B hyN hiN
    rw [hinvY, hinvZ] at hscale
    rw [hscale]
    calc
      _ ≤ L ^ (n + 1) * selbergEndpointProduct 2 2 yn := mul_le_mul_of_nonneg_left hN (pow_pos hL _).le
      _ = ∏ i : Fin (n + 1), L * (yn i * (1 - yn i)) := by
        simp only [selbergEndpointProduct, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin (n + 1), y i * (1 - y i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact mul_nonneg hL.le (mul_nonneg (hyR.2 i).1.le (sub_pos.mpr (hyR.2 i).2).le)
        · intro i _
          have he : L * (yn i * (1 - yn i)) = (y i - B) * (A - y i) / (A - B) := by
            dsimp only [yn, L]
            field_simp [show A - B ≠ 0 from hL.ne']
            ring
          rw [he]
          exact endpoint_variance_le_unit (hz _).1 (hz _).2 (hyB i) (hyA i)
      _ = _ := by simp only [selbergEndpointProduct, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

end CBetaE

end
