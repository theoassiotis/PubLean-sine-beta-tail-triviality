module

public import SineBetaMom.KNJacobianMatrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SineBetaMom

private theorem knCoordinateLine_fixed {n : ℕ} (x : KNChart n) {i j : KNChartIndex n}
    (h : j ≠ i) (t : ℝ) : knCoordinateLine x i t j = x j := by
  rw [knCoordinateLine_apply, ite_eq_right h, add_zero]

private theorem knCoordinateLine_disk_before {n : ℕ} (x : KNChart n) (i : Fin n)
    (a : Fin 2) (t : ℝ) {j : ℕ} (hj : j < i.val) :
    knChartCoefficient (knCoordinateLine x (knDiskIndex i a) t) j = knChartCoefficient x j := by
  have h : j < n := hj.trans i.isLt
  simp only [knChartCoefficient, dite_eq_left h]
  have hn (b : Fin 2) : knDiskIndex ⟨j,h⟩ b ≠ knDiskIndex i a := by
    intro he
    have hh : (⟨j,h⟩ : Fin n) = i := (by simpa [knDiskIndex] using he : (⟨j,h⟩ : Fin n) = i ∧ b = a).1
    exact (Nat.ne_of_lt hj) (congrArg Fin.val hh)
  rw [knCoordinateLine_fixed x (hn 0), knCoordinateLine_fixed x (hn 1)]

private theorem knCoordinateLine_terminal_before {n : ℕ} (x : KNChart n) (t : ℝ)
    {j : ℕ} (hj : j < n) :
    knChartCoefficient (knCoordinateLine x (knTerminalIndex n) t) j = knChartCoefficient x j := by
  simp only [knChartCoefficient, dite_eq_left hj]
  rw [knCoordinateLine_fixed x (show knDiskIndex ⟨j,hj⟩ 0 ≠ knTerminalIndex n by simp [knDiskIndex, knTerminalIndex]),
    knCoordinateLine_fixed x (show knDiskIndex ⟨j,hj⟩ 1 ≠ knTerminalIndex n by simp [knDiskIndex, knTerminalIndex])]

private def momentBlock (n : ℕ) : KNChartIndex n → Fin (n+2)
  | .inl _ => 0
  | .inr (.inl (j,_)) => ⟨j.val+1, by omega⟩
  | .inr (.inr _) => Fin.last (n+1)

private theorem knMomentDifferential_coeff_blockTriangular {n : ℕ} (x : KNChart n) :
    (knMomentDifferential knCoefficientLaurentMoments x).BlockTriangular (momentBlock n) := by
  intro i j hij
  apply knMomentDifferential_apply_of_hasDerivAt
    ((differentiable_knCoefficientLaurentMoments n).differentiableAt)
  rw [show (fun t => knCoefficientLaurentMoments (knCoordinateLine x i t) j) =
      fun _ => knCoefficientLaurentMoments x j from ?_]
  · exact hasDerivAt_const _ _
  funext t
  rcases i with u | ⟨⟨i,a⟩ | u⟩ <;> rcases j with v | ⟨⟨j,b⟩ | v⟩
  all_goals try cases u
  all_goals try cases v
  all_goals try {
    change (_ : Fin (n+2)) < _ at hij
    simp only [momentBlock, Fin.lt_def, Fin.val_zero, Fin.val_last] at hij
    omega }
  · change knCoefficientLaurentMoments (knCoordinateLine x (knDiskIndex i a) t) (knMassIndex n) =
      knCoefficientLaurentMoments x (knMassIndex n)
    simp only [knCoefficientLaurentMoments_mass]
    rw [knCoordinateLine_fixed x (show knMassIndex n ≠ knDiskIndex i a by simp [knMassIndex, knDiskIndex])]
  · have hji : j.val < i.val := by
      change j.val+1 < i.val+1 at hij
      omega
    change knCoefficientLaurentMoments (knCoordinateLine x (knDiskIndex i a) t) (knDiskIndex j b) =
      knCoefficientLaurentMoments x (knDiskIndex j b)
    simp only [knCoefficientLaurentMoments_disk]
    rw [knCoordinateLine_fixed x (show knMassIndex n ≠ knDiskIndex i a by simp [knMassIndex, knDiskIndex]),
      szegoMoment_agree fun k hk => knCoordinateLine_disk_before x i a t (hk.trans_le (Nat.succ_le_of_lt hji))]
  · change knCoefficientLaurentMoments (knCoordinateLine x (knTerminalIndex n) t) (knMassIndex n) =
      knCoefficientLaurentMoments x (knMassIndex n)
    simp only [knCoefficientLaurentMoments_mass]
    rw [knCoordinateLine_fixed x (show knMassIndex n ≠ knTerminalIndex n by simp [knMassIndex, knTerminalIndex])]
  · change knCoefficientLaurentMoments (knCoordinateLine x (knTerminalIndex n) t) (knDiskIndex j b) =
      knCoefficientLaurentMoments x (knDiskIndex j b)
    simp only [knCoefficientLaurentMoments_disk]
    rw [knCoordinateLine_fixed x (show knMassIndex n ≠ knTerminalIndex n by simp [knMassIndex, knTerminalIndex]),
      szegoMoment_agree fun k hk => knCoordinateLine_terminal_before x t (hk.trans_le j.isLt)]

private theorem knMomentDifferential_coeff_mass {n : ℕ} (x : KNChart n) :
    knMomentDifferential knCoefficientLaurentMoments x (knMassIndex n) (knMassIndex n) = 1 := by
  apply knMomentDifferential_apply_of_hasDerivAt
    ((differentiable_knCoefficientLaurentMoments n).differentiableAt)
  simpa only [knCoefficientLaurentMoments_mass, ite_true, Complex.ofReal_one] using
    (hasDerivAt_knCoordinateLine_apply x (knMassIndex n) (knMassIndex n)).ofReal_comp

private noncomputable def diskDiagonalSlope (a b : Fin 2) : ℂ :=
  if a = 0 then 1 else if b = 0 then -Complex.I else Complex.I

private theorem knMomentDifferential_coeff_disk {n : ℕ} (x : KNChart n)
    (j : Fin n) (a b : Fin 2) :
    knMomentDifferential knCoefficientLaurentMoments x (knDiskIndex j a) (knDiskIndex j b) =
      (x (knMassIndex n) : ℂ) * (szegoNormProduct (knChartCoefficient x) j.val : ℂ) *
        diskDiagonalSlope a b := by
  let l := knCoordinateLine x (knDiskIndex j a)
  let s := x (knMassIndex n)
  let h := szegoNormProduct (knChartCoefficient x) j.val
  let f := knCoefficientLaurentMoments x (knDiskIndex j b)
  have hMain (t : ℝ) : knCoefficientLaurentMoments (l t) (knDiskIndex j b) =
      f + (s : ℂ) * (h : ℂ) * diskDiagonalSlope a b * (t : ℂ) := by
    have hLower (k : ℕ) (hk : k < j.val) :=
      knCoordinateLine_disk_before x j a t hk
    have hm : l t (knMassIndex n) = s :=
      knCoordinateLine_fixed x
        (show knMassIndex n ≠ knDiskIndex j a by simp [knMassIndex, knDiskIndex]) t
    let d : ℂ := if a = 0 then 1 else -Complex.I
    have hα : star (knChartCoefficient (l t) j.val) - star (knChartCoefficient x j.val) =
        d * (t : ℂ) := by
      rw [knChartCoefficient_disk, knChartCoefficient_disk]
      simp only [l, knCoordinateLine_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, knDiskIndex, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl <;>
        simp [d, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
      ring
    have hδ : szegoMoment (knChartCoefficient (l t)) (j.val+1) =
        szegoMoment (knChartCoefficient x) (j.val+1) + (h : ℂ)*d*(t : ℂ) := by
      have he := szegoMoment_succ_sub hLower
      change szegoMoment (knChartCoefficient (l t)) (j.val+1) -
        szegoMoment (knChartCoefficient x) (j.val+1) = _ at he
      rw [szegoNormProduct_agree hLower, hα] at he
      change szegoMoment (knChartCoefficient (l t)) (j.val+1) -
        szegoMoment (knChartCoefficient x) (j.val+1) = (h : ℂ) * (d * (t : ℂ)) at he
      linear_combination he
    simp only [knCoefficientLaurentMoments_disk, f, hm, hδ]
    by_cases hb : b = 0
    · by_cases ha : a = 0 <;> simp only [hb, ha, d, diskDiagonalSlope, s, ite_true, ite_false] <;> ring
    · simp only [hb, ite_false, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hd : (starRingEnd ℂ) d = diskDiagonalSlope a b := by
        by_cases ha : a = 0 <;> simp [d, ha, hb, diskDiagonalSlope, Complex.conj_I]
      rw [hd]
      ring
  apply knMomentDifferential_apply_of_hasDerivAt
    ((differentiable_knCoefficientLaurentMoments n).differentiableAt)
  change HasDerivAt (fun t => knCoefficientLaurentMoments (l t) (knDiskIndex j b)) _ 0
  simp_rw [hMain]
  simpa only [Complex.ofReal_one, mul_one, id_eq] using
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
      ((s : ℂ) * (h : ℂ) * diskDiagonalSlope a b)).const_add f)

private theorem conj_unitPoint_eq_exp (t : ℝ) :
    star (unitPoint t) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [unitPoint, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private theorem knMomentDifferential_coeff_terminal {n : ℕ} (x : KNChart n) :
    knMomentDifferential knCoefficientLaurentMoments x (knTerminalIndex n) (knTerminalIndex n) =
      (x (knMassIndex n) : ℂ) * (szegoNormProduct (knChartCoefficient x) n : ℂ) *
        (-Complex.I * star (knChartCoefficient x n)) := by
  let l := knCoordinateLine x (knTerminalIndex n)
  let s := x (knMassIndex n)
  let h := szegoNormProduct (knChartCoefficient x) n
  let f := knCoefficientLaurentMoments x (knTerminalIndex n)
  let φ := x (knTerminalIndex n)
  have H (t : ℝ) : knCoefficientLaurentMoments (l t) (knTerminalIndex n) =
      (f - (s : ℂ)*(h : ℂ)*Complex.exp (-Complex.I*(φ : ℂ))) +
        (s : ℂ)*(h : ℂ)*Complex.exp (-Complex.I*((φ+t:ℝ):ℂ)) := by
    have hLower (k : ℕ) (hk : k < n) := knCoordinateLine_terminal_before x t hk
    have hM := szegoMoment_succ_sub hLower
    rw [szegoNormProduct_agree hLower, knChartCoefficient_terminal, knChartCoefficient_terminal,
      knCoordinateLine_apply, ite_eq_left rfl, conj_unitPoint_eq_exp, conj_unitPoint_eq_exp] at hM
    simp only [knCoefficientLaurentMoments_terminal, f]
    have hm : knCoordinateLine x (knTerminalIndex n) t (knMassIndex n) = s :=
      knCoordinateLine_fixed x (show knMassIndex n ≠ knTerminalIndex n by simp [knMassIndex, knTerminalIndex]) t
    change (knCoordinateLine x (knTerminalIndex n) t (knMassIndex n) : ℂ) *
      szegoMoment (knChartCoefficient (l t)) (n+1) = _
    rw [hm]
    linear_combination (s : ℂ) * hM
  apply knMomentDifferential_apply_of_hasDerivAt
    ((differentiable_knCoefficientLaurentMoments n).differentiableAt)
  change HasDerivAt (fun t => knCoefficientLaurentMoments (l t) (knTerminalIndex n)) _ 0
  simp_rw [H]
  rw [knChartCoefficient_terminal, conj_unitPoint_eq_exp]
  have hD := (((hasDerivAt_id (0 : ℝ)).const_add φ).ofReal_comp.const_mul (-Complex.I)).cexp
  simpa [mul_assoc, mul_left_comm, mul_comm, φ] using
    ((hD.const_mul ((s : ℂ)*(h : ℂ))).const_add
      (f - (s : ℂ)*(h : ℂ)*Complex.exp (-Complex.I*(φ : ℂ))))

private theorem momentBlock_mass_fiber {n : ℕ} (i : KNChartIndex n)
    (hi : momentBlock n i = 0) : i = knMassIndex n := by
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · cases u; rfl
  · have h := congrArg Fin.val hi
    simp [momentBlock] at h
  · have h := congrArg Fin.val hi
    simp [momentBlock] at h

private theorem momentBlock_terminal_fiber {n : ℕ} (i : KNChartIndex n)
    (hi : momentBlock n i = Fin.last (n+1)) : i = knTerminalIndex n := by
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · have h := congrArg Fin.val hi
    simp [momentBlock] at h
  · have h := congrArg Fin.val hi
    simp only [momentBlock, Fin.val_mk, Fin.val_last] at h
    omega
  · cases u; rfl

private theorem momentBlock_disk_fiber {n : ℕ} (j : Fin n) (i : KNChartIndex n)
    (hi : momentBlock n i = j.castSucc.succ) : ∃ a : Fin 2, i = knDiskIndex j a := by
  have h := congrArg Fin.val hi
  rcases i with u | ⟨⟨i,a⟩ | u⟩
  · simp [momentBlock] at h
  · simp only [momentBlock, Fin.val_mk, Fin.val_succ, Fin.val_castSucc] at h
    have he : i = j := Fin.ext (by omega)
    subst i
    exact ⟨a,rfl⟩
  · simp only [momentBlock, Fin.val_last, Fin.val_succ, Fin.val_castSucc] at h
    omega

private theorem norm_det_knMomentDifferential_coeff_massBlock {n : ℕ} (x : KNChart n) :
    ‖((knMomentDifferential knCoefficientLaurentMoments x).toSquareBlock (momentBlock n) 0).det‖ = 1 := by
  let e : Unit ≃ {i : KNChartIndex n // momentBlock n i = 0} :=
    Equiv.ofBijective (fun _ => ⟨knMassIndex n,rfl⟩)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun ⟨i,hi⟩ =>
        ⟨(), Subtype.ext (momentBlock_mass_fiber i hi).symm⟩⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  change ‖knMomentDifferential knCoefficientLaurentMoments x (knMassIndex n) (knMassIndex n)‖ = _
  rw [knMomentDifferential_coeff_mass, norm_one]

private theorem norm_det_knMomentDifferential_coeff_terminalBlock {n : ℕ} (x : KNChart n) :
    ‖((knMomentDifferential knCoefficientLaurentMoments x).toSquareBlock
        (momentBlock n) (Fin.last (n+1))).det‖ =
      |x (knMassIndex n)| * |szegoNormProduct (knChartCoefficient x) n| := by
  let e : Unit ≃ {i : KNChartIndex n // momentBlock n i = Fin.last (n+1)} :=
    Equiv.ofBijective (fun _ => ⟨knTerminalIndex n,rfl⟩)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun ⟨i,hi⟩ =>
        ⟨(), Subtype.ext (momentBlock_terminal_fiber i hi).symm⟩⟩
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  change ‖knMomentDifferential knCoefficientLaurentMoments x (knTerminalIndex n) (knTerminalIndex n)‖ = _
  rw [knMomentDifferential_coeff_terminal]
  simp [Complex.norm_real, Real.norm_eq_abs, knChartCoefficient_terminal, norm_unitPoint]

private theorem norm_det_knMomentDifferential_coeff_diskBlock {n : ℕ} (x : KNChart n) (j : Fin n) :
    ‖((knMomentDifferential knCoefficientLaurentMoments x).toSquareBlock
        (momentBlock n) j.castSucc.succ).det‖ =
      2 * (x (knMassIndex n) * szegoNormProduct (knChartCoefficient x) j.val)^2 := by
  let e : Fin 2 ≃ {i : KNChartIndex n // momentBlock n i = j.castSucc.succ} :=
    Equiv.ofBijective (fun a => ⟨knDiskIndex j a,rfl⟩) (by
      constructor
      · intro a b h
        have he := congrArg Subtype.val h
        simpa [knDiskIndex] using he
      · rintro ⟨i,hi⟩
        obtain ⟨a,he⟩ := momentBlock_disk_fiber j i hi
        exact ⟨a,Subtype.ext he.symm⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  change ‖(Matrix.of fun a b : Fin 2 =>
    knMomentDifferential knCoefficientLaurentMoments x (knDiskIndex j a) (knDiskIndex j b)).det‖ = _
  rw [Matrix.det_fin_two]
  let t : ℝ := x (knMassIndex n) * szegoNormProduct (knChartCoefficient x) j.val
  simp only [Matrix.of_apply, knMomentDifferential_coeff_disk, diskDiagonalSlope,
    show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]
  have hcast : (x (knMassIndex n) : ℂ) * (szegoNormProduct (knChartCoefficient x) j.val : ℂ) =
      (t : ℂ) := by simp [t]
  rw [hcast]
  have hIdentity :
      ((t : ℂ) * 1) * ((t : ℂ) * Complex.I) - ((t : ℂ) * 1) * ((t : ℂ) * -Complex.I) =
        ((2*t^2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hIdentity, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2*t^2)]

/-- The absolute complex determinant in the coefficient chart, including mass.
The two real coordinates at each disk coefficient give the factor of two. -/
theorem norm_det_knMomentDifferential_coefficient {n : ℕ} (x : KNChart n)
    (hs : 0 ≤ x (knMassIndex n)) (hNorm : 0 ≤ szegoNormProduct (knChartCoefficient x) n) :
    ‖(knMomentDifferential knCoefficientLaurentMoments x).det‖ =
      (2 : ℝ)^n * (x (knMassIndex n))^(2*n+1) *
        szegoNormProduct (knChartCoefficient x) n *
        (∏ j : Fin n, (szegoNormProduct (knChartCoefficient x) j.val)^2) := by
  rw [(knMomentDifferential_coeff_blockTriangular x).det_fintype, norm_prod,
    Fin.prod_univ_succ, norm_det_knMomentDifferential_coeff_massBlock, one_mul,
    Fin.prod_univ_castSucc]
  have hlast : (Fin.last n).succ = Fin.last (n+1) := by ext; simp
  rw [hlast, norm_det_knMomentDifferential_coeff_terminalBlock, abs_of_nonneg hs, abs_of_nonneg hNorm]
  simp_rw [norm_det_knMomentDifferential_coeff_diskBlock, mul_pow]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [pow_succ, Nat.mul_comm 2 n]
  ring

end SineBetaMom

end
