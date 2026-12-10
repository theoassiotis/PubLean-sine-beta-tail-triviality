module

public import SineBetaMom.CJGaussianArrayLaw
public import SineBetaMom.FiniteJacobiDiracLaw
public import SineBetaMom.CJGaussianProductFactors
public import SineBetaMom.CJGaussianProductMartingale
public import SineBetaMom.CJGaussianHorizontalWeights
public import SineBetaMom.BrownianWeightedIntegralMeshHyperbolic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SineBetaMom

/-- The Brownian-time width associated with one disk coefficient. -/
noncomputable def cjGaussianDiskClock (β : ℝ) {n : ℕ} (j : Fin n) : ℝ :=
  2 / finiteVerblunskyShape β j.castSucc

noncomputable def cjGaussianTrueHeight (β : ℝ) {n : ℕ} (v : Fin n → ℝ × ℝ) (k : ℕ) : ℝ :=
  cjGaussianPairedProduct
    (fun j z => cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) z.1) k v

noncomputable def cjGaussianIdealHeight (β δ : ℝ) {n : ℕ} (v : Fin n → ℝ × ℝ) (k : ℕ) : ℝ :=
  cjGaussianPairedProduct (fun j z =>
    Real.exp (Real.sqrt (cjGaussianDiskClock β j) * z.2 - (δ+1/2) * cjGaussianDiskClock β j)) k v

noncomputable def cjGaussianTrueWeight (β : ℝ) {n : ℕ} (v : Fin n → ℝ × ℝ) (j : Fin n) : ℝ :=
  cjGaussianHorizontalTrueWeight (cjGaussianTrueHeight β v j.val)
    (cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1)

noncomputable def cjGaussianTrueHorizontal (β : ℝ) {n : ℕ}
    (v h : Fin n → ℝ × ℝ) (k : ℕ) : ℝ :=
  cjHorizontalPartial (fun j => Real.sqrt (cjGaussianDiskClock β j) * cjGaussianTrueWeight β v j)
    k (fun j => (h j).1)

noncomputable def cjGaussianIdealHorizontal (β δ : ℝ) {n : ℕ}
    (v h : Fin n → ℝ × ℝ) (k : ℕ) : ℝ :=
  cjHorizontalPartial (fun j => Real.sqrt (cjGaussianDiskClock β j) * cjGaussianIdealHeight β δ v j.val)
    k (fun j => (h j).2)

theorem cjGaussianHorizontalDifference_eq_path_sub (β δ : ℝ) {n : ℕ}
    (v h : Fin n → ℝ × ℝ) (k : ℕ) :
    cjGaussianHorizontalDifference (cjGaussianDiskClock β) (cjGaussianTrueWeight β v)
        (fun j => cjGaussianIdealHeight β δ v j.val) k h =
      cjGaussianTrueHorizontal β v h k - cjGaussianIdealHorizontal β δ v h k := by
  rw [cjGaussianHorizontalDifference_eq_sub]
  rfl

theorem finiteJacobiCoordinateWalk_cjGaussianAuxRawRow {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (r : CJGaussianRowAux n) {k : ℕ} (hk : k ≤ n) :
    finiteJacobiCoordinateWalk (extendFiniteJacobiCoordinates (cjGaussianAuxRawRow β r)) k =
      (cjGaussianTrueHorizontal β r.1.1 r.1.2 k, cjGaussianTrueHeight β r.1.1 k) := by
  induction k with
  | zero => simp [finiteJacobiCoordinateWalk, cjGaussianTrueHorizontal, cjGaussianTrueHeight,
      cjHorizontalPartial, cjGaussianPairedProduct, cjVerticalPrefixIndices]
  | succ k ih =>
    have hk' : k < n := hk
    let j : Fin n := ⟨k, hk'⟩
    have hRaw : extendFiniteJacobiCoordinates (cjGaussianAuxRawRow β r) k =
        (cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.1 j).1,
          cjGaussianHorizontalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.2 j).1) := by
      rw [extendFiniteJacobiCoordinates, dite_eq_left (hk'.trans (Nat.lt_succ_self n))]
      exact cjGaussianAuxRawRow_castSucc β r j
    have hShape := finiteVerblunskyShape_pos_castSucc hβ j
    rw [finiteJacobiCoordinateWalk, ih hk'.le, hRaw]
    apply Prod.ext
    · let s := finiteVerblunskyShape β j.castSucc
      let y := cjGaussianVerticalUnscale s (r.1.1 j).1
      let z := (r.1.2 j).1
      let Y := cjGaussianTrueHeight β r.1.1 k
      change cjGaussianTrueHorizontal β r.1.1 r.1.2 k + ((1 + y) * (z / Real.sqrt (2*s))) * Y =
        cjHorizontalPartial (fun j => Real.sqrt (cjGaussianDiskClock β j) * cjGaussianTrueWeight β r.1.1 j)
          (k+1) (fun j => (r.1.2 j).1)
      rw [cjHorizontalPartial_succ hk']
      congr 1
      change ((1 + y) * (z / Real.sqrt (2*s))) * Y = Real.sqrt (2/s) *
        cjGaussianHorizontalTrueWeight Y y * z
      calc
        _ = Y * (1 + y) * (z / Real.sqrt (2*s)) := by ring
        _ = Real.sqrt (2/s) * (cjGaussianHorizontalTrueWeight Y y * z) :=
          cjGaussianHorizontal_true_increment_eq hShape Y y z
        _ = _ := by ring
    · change cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.1 j).1 *
        cjGaussianTrueHeight β r.1.1 k = cjGaussianPairedProduct
          (fun j z => cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) z.1) (k+1) r.1.1
      rw [cjGaussianPairedProduct_succ hk']
      exact mul_comm _ _

theorem ae_cjGaussianFiniteWalk_prefix {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {μB μW : Measure OneSidedRealPath} (C : CJGaussianArrayLaw β δ μB μW) :
    ∀ᵐ p ∂C.law, ∀ n, ∀ k ≤ n,
      finiteJacobiWalk (spectralRawModifiedVerblunsky (p.2 n)) k =
        (cjGaussianTrueHorizontal β (p.1.2 n).1.1 (p.1.2 n).1.2 k,
          cjGaussianTrueHeight β (p.1.2 n).1.1 k) := by
  have hWalk : ∀ᵐ p ∂C.law, ∀ n, ∀ k ≤ n+1,
      finiteJacobiWalk (spectralRawModifiedVerblunsky (p.2 n)) k =
        finiteJacobiCoordinateWalk (extendFiniteJacobiCoordinates (fun j : Fin (n+1) =>
          cjHyperbolicCoordinates (spectralRawModifiedVerblunsky (p.2 n) j.val))) k :=
    ae_all_iff.mpr fun n => (C.rawLaw n).quasiMeasurePreserving.ae
      (ae_jacobiGammaRaw_walk_eq_coordinateWalk hβ hδ n)
  filter_upwards [hWalk, C.rawAgreement] with p hw hr
  intro n k hk
  rw [hw n k (hk.trans (Nat.le_succ n)), ← funext (hr n)]
  exact finiteJacobiCoordinateWalk_cjGaussianAuxRawRow hβ (p.1.2 n) hk

theorem sqrt_cjGaussianDiskClock_mul_standardIncrement {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (w : OneSidedRealPath) (j : Fin n) :
    Real.sqrt (cjGaussianDiskClock β j) * brownianGridStandardIncrement (cjGaussianGrid β n) w j =
      brownianGridIncrement (cjGaussianGrid β n) w j := by
  rw [brownianGridStandardIncrement, coe_cjGaussianGrid_width hβ, ← mul_assoc]
  have hS := finiteVerblunskyShape_pos_castSucc hβ j
  have h : 0 < Real.sqrt (cjGaussianDiskClock β j) := by unfold cjGaussianDiskClock; positivity
  rw [show 2 / finiteVerblunskyShape β j.castSucc = cjGaussianDiskClock β j from rfl,
    mul_inv_cancel₀ h.ne', one_mul]

theorem cjGaussianIdealHeight_eq_grid {β : ℝ} (hβ : 0 < β) (δ : ℝ) {n : ℕ}
    (v : Fin n → ℝ × ℝ) {w : OneSidedRealPath} (hW : w 0 = 0)
    (hStd : ∀ j, brownianGridStandardIncrement (cjGaussianGrid β n) w j = (v j).2)
    {k : ℕ} (hk : k ≤ n) :
    cjGaussianIdealHeight β δ v k =
      Real.exp (w (cjGaussianGrid β n ⟨k, Nat.lt_succ_of_le hk⟩) - (δ+1/2) * cjGaussianClock β n k) := by
  induction k with
  | zero =>
    have hGrid : cjGaussianGrid β n 0 = 0 := by simp [cjGaussianGrid, cjGaussianClock_zero]
    simp [cjGaussianIdealHeight, cjGaussianPairedProduct, cjVerticalPrefixIndices,
      cjGaussianClock_zero, hGrid, hW]
  | succ k ih =>
    have hk' : k < n := hk
    let j : Fin n := ⟨k, hk'⟩
    rw [cjGaussianIdealHeight, cjGaussianPairedProduct_succ hk']
    change cjGaussianIdealHeight β δ v k *
      Real.exp (Real.sqrt (cjGaussianDiskClock β j) * (v j).2 - (δ+1/2) * cjGaussianDiskClock β j) = _
    rw [ih hk'.le, ← hStd j, sqrt_cjGaussianDiskClock_mul_standardIncrement hβ,
      ← Real.exp_add]
    have hClock := cjGaussianClock_succ_sub_eq_shape β j
    change cjGaussianClock β n (k+1) - cjGaussianClock β n k = cjGaussianDiskClock β j at hClock
    unfold brownianGridIncrement
    congr 1
    change w (cjGaussianGrid β n j.castSucc) - (δ+1/2) * cjGaussianClock β n k +
      (w (cjGaussianGrid β n j.succ) - w (cjGaussianGrid β n j.castSucc) -
        (δ+1/2) * cjGaussianDiskClock β j) =
      w (cjGaussianGrid β n j.succ) - (δ+1/2) * cjGaussianClock β n (k+1)
    rw [← hClock]
    ring

end SineBetaMom

end
