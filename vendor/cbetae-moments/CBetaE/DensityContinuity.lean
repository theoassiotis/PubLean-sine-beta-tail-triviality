/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingDensityLimit
public import CBetaE.StrictRows
public import CBetaE.CoefficientMeasure

                                                                       

@[expose] public section

namespace CBetaE

theorem continuousAt_branchingLimitFactor {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) (i j : Fin n) :
    ContinuousAt (fun w : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      branchingLimitFactor delta w.1 w.2 i j) (y, z) := by
  have cy (a : Fin n) : Continuous (fun w : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => w.1 a) :=
    (continuous_apply a).comp continuous_fst
  have cz (a : Fin (n + 1)) : Continuous (fun w : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => w.2 a) :=
    (continuous_apply a).comp continuous_snd
  by_cases hij : i ≤ j
  · have hA : 0 < y i - z j.succ := sub_pos.mpr ((hi j).1.trans_le (hy.antitone hij))
    have hB : 0 < z i.castSucc - y j := sub_pos.mpr ((hy.antitone hij).trans_lt (hi i).2)
    have hE : 0 < z i.castSucc - z j.succ :=
      sub_pos.mpr (((hi j).1.trans_le (hy.antitone hij)).trans (hi i).2)
    have hnumA := ((cy i).sub (cz j.succ)).continuousAt (x := (y, z)) |>.rpow_const
      (p := delta - 1) (Or.inl hA.ne')
    have hnumB := ((cz i.castSucc).sub (cy j)).continuousAt (x := (y, z)) |>.rpow_const
      (p := delta - 1) (Or.inl hB.ne')
    have hdenE := ((cz i.castSucc).sub (cz j.succ)).continuousAt (x := (y, z)) |>.rpow_const
      (p := delta - 1) (Or.inl hE.ne')
    have hdenD : ContinuousAt (fun w : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
        if i = j then Real.Gamma delta else (w.1 i - w.1 j) ^ (delta - 1)) (y, z) := by
      by_cases he : i = j
      · simp only [ite_eq_left he]
        exact continuousAt_const
      · simp only [ite_eq_right he]
        exact ((cy i).sub (cy j)).continuousAt (x := (y, z)) |>.rpow_const
          (Or.inl (sub_pos.mpr (hy (lt_of_le_of_ne hij he))).ne')
    have hdenD0 : (if i = j then Real.Gamma delta else (y i - y j) ^ (delta - 1)) ≠ 0 := by
      split_ifs with he
      · exact (Real.Gamma_pos_of_pos hd).ne'
      · exact (Real.rpow_pos_of_pos (sub_pos.mpr (hy (lt_of_le_of_ne hij he))) _).ne'
    simp only [branchingLimitFactor, ite_eq_left hij]
    exact (hnumA.div hdenD hdenD0).mul
      (hnumB.div hdenE (Real.rpow_pos_of_pos hE _).ne')
  · simp only [branchingLimitFactor, ite_eq_right hij]
    exact continuousAt_const

theorem continuousAt_branchingLimitProduct {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {y : Fin n → ℝ} {z : Fin (n + 1) → ℝ} (hy : StrictAnti y)
    (hi : ∀ i, z i.succ < y i ∧ y i < z i.castSucc) :
    ContinuousAt (fun w : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      branchingLimitProduct delta w.1 w.2) (y, z) :=
  tendsto_finsetProd Finset.univ fun i _ =>
    tendsto_finsetProd Finset.univ fun j _ => continuousAt_branchingLimitFactor hd hy hi i j

namespace Continuous

noncomputable def realArrayDensity (k q : ℕ) (delta : ℝ) (x : FreeIndex k q → ℝ) : ℝ :=
  (∏ r : Fin (k * q), branchingLimitProduct delta
    (leftRow (restore x) r.val (by omega)) (leftRow (restore x) (r.val + 1) r.isLt)) *
  (∏ r : Fin (k * q), branchingLimitProduct delta (rightRow (restore x) (r.val + 1) r.isLt)
    (edgeExtension (rightRow (restore x) r.val (by omega))))

theorem arrayDensity_toReal_eq_realArrayDensity {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    (arrayDensity k q delta hd x).toReal = realArrayDensity k q delta x := by
  unfold arrayDensity realArrayDensity
  rw [ENNReal.toReal_mul]
  simp only [ENNReal.toReal_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    exact branchingDensity_toReal_eq_limit hd (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)
  · apply Finset.prod_congr rfl
    intro r _
    exact branchingDensity_toReal_eq_limit hd (rightRow_strictAnti hx _ _)
      (rightRow_strictly_interlaces_extension hx r.val r.isLt)

theorem continuousAt_realArrayDensity {k q : ℕ} {delta : ℝ} (hd : 0 < delta)
    {x : FreeIndex k q → ℝ} (hx : x ∈ strictRegion k q) :
    ContinuousAt (realArrayDensity k q delta) x := by
  have hl (r : Fin (k * q)) :=
    (continuousAt_branchingLimitProduct hd (leftRow_strictAnti hx _ _) (hx.2.1 r.val r.isLt)).comp (x := x)
      (f := fun w : FreeIndex k q → ℝ => (leftRow (restore w) r.val (by omega),
        leftRow (restore w) (r.val + 1) r.isLt))
      (((continuous_leftRow (k := k) (q := q) r.val (by omega)).prodMk
        (continuous_leftRow (k := k) (q := q) (r.val + 1) r.isLt)).continuousAt)
  have hr (r : Fin (k * q)) :=
    (continuousAt_branchingLimitProduct hd (rightRow_strictAnti hx _ _)
      (rightRow_strictly_interlaces_extension hx r.val r.isLt)).comp (x := x)
      (f := fun w : FreeIndex k q → ℝ => (rightRow (restore w) (r.val + 1) r.isLt,
        edgeExtension (rightRow (restore w) r.val (by omega))))
      (((continuous_rightRow (k := k) (q := q) (r.val + 1) r.isLt).prodMk
        ((continuous_edgeExtension r.val).comp
          (continuous_rightRow (k := k) (q := q) r.val (by omega)))).continuousAt)
  exact (tendsto_finsetProd Finset.univ (fun r _ => hl r)).mul
    (tendsto_finsetProd Finset.univ (fun r _ => hr r))

theorem continuousOn_arrayDensity_toReal (k q : ℕ) (delta : ℝ) (hd : 0 < delta) :
    ContinuousOn (fun x => (arrayDensity k q delta hd x).toReal) (strictRegion k q) := by
  have h : ContinuousOn (realArrayDensity k q delta) (strictRegion k q) :=
    fun _ hx => (continuousAt_realArrayDensity hd hx).continuousWithinAt
  apply h.congr
  intro x hx
  exact arrayDensity_toReal_eq_realArrayDensity hd hx

end Continuous
end CBetaE

end
