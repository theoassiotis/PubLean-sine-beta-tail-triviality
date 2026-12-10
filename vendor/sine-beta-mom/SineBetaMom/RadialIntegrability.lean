module

public import SineBetaMom.ChordGeometry
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The Euclidean envelope in Lemma 2.18 of arXiv:2602.08739v1. -/
noncomputable def euclideanEnvelope {m : ℕ} (a b : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ j, (1 + |x j| ^ a)⁻¹) * pairProduct fun i j => (1 + |x i - x j| ^ b)⁻¹

private theorem decay_pos {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : 0 < (1 + t ^ r)⁻¹ :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg ht _))

private theorem pairProduct_nonneg_of_nonneg {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ pairProduct f := by
  unfold pairProduct
  apply Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact hf i j
  · exact zero_le_one

theorem euclideanEnvelope_nonneg {m : ℕ} (a b : ℝ) (x : Fin m → ℝ) :
    0 ≤ euclideanEnvelope a b x := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun _ _ => (decay_pos (abs_nonneg _) _).le
  · exact pairProduct_nonneg_of_nonneg _ fun _ _ => (decay_pos (abs_nonneg _) _).le

theorem continuous_euclideanEnvelope {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous (euclideanEnvelope (m := m) a b) := by
  unfold euclideanEnvelope pairProduct
  refine Continuous.mul (continuous_finsetProd _ fun j _ => ?_)
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_)
  · apply Continuous.inv₀
    · exact continuous_const.add ((continuous_apply j).abs.rpow_const (fun _ => Or.inr ha))
    · exact fun x => (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg (x j)) a)).ne'
  · by_cases hij : i < j
    · simp only [ite_eq_left hij]
      apply Continuous.inv₀
      · exact continuous_const.add
          (((continuous_apply i).sub (continuous_apply j)).abs.rpow_const (fun _ => Or.inr hb))
      · exact fun x => (add_pos_of_pos_of_nonneg zero_lt_one
          (Real.rpow_nonneg (abs_nonneg (x i - x j)) b)).ne'
    · simpa only [ite_eq_right hij] using continuous_const

/-- Splitting a decay exponent between any two endpoints at most `1+t`.
The factor `2^(p+q)` compares `1+t^(p+q)` with a power of `1+t`. -/
private theorem decay_split {t u v p q : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 1 + t) (hv' : v ≤ 1 + t) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 + t ^ (p + q))⁻¹ ≤ 2 ^ (p + q) * (u ^ (-p) * v ^ (-q)) := by
  have hm : 0 ≤ max 1 t := zero_le_one.trans (le_max_left ..)
  have hmax : 1 + t ≤ 2 * max 1 t := by linarith [le_max_left 1 t, le_max_right 1 t]
  have hpow₀ : (max 1 t) ^ (p + q) ≤ 1 + t ^ (p + q) := by
    rcases le_total t 1 with ht' | ht'
    · rw [max_eq_left ht', Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg ht _)
    · rw [max_eq_right ht']
      exact le_add_of_nonneg_left zero_le_one
  have hpow : u ^ p * v ^ q ≤ 2 ^ (p + q) * (1 + t ^ (p + q)) := calc
    _ ≤ (2 * max 1 t) ^ p * (2 * max 1 t) ^ q :=
      mul_le_mul (Real.rpow_le_rpow hu.le (hu'.trans hmax) hp)
        (Real.rpow_le_rpow hv.le (hv'.trans hmax) hq)
        (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg (by positivity) _)
    _ = (2 * max 1 t) ^ (p + q) := (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hm]
      exact mul_le_mul_of_nonneg_left hpow₀ (by positivity)
  rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le, ← mul_inv, le_mul_inv_iff₀ (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hpow)

/-- The shift assigned to the first spacing in each anchored decay factor. -/
private noncomputable def anchorSplit (a b : ℝ) : ℝ := min a (b / 2)

private theorem anchorSplit_first_tail_gt_one (n : ℕ) {a b : ℝ}
    (h₁ : 1 < a + (n : ℝ) * b / 2) (h₂ : 1 < ((n : ℝ) + 1) * a) :
    1 < a + (n : ℝ) * anchorSplit a b := by
  unfold anchorSplit
  rcases le_total a (b / 2) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

private theorem anchorSplit_other_tail_gt_one (n : ℕ) {a b : ℝ}
    (h₁ : 1 < a + (n : ℝ) * b / 2) :
    1 < a - anchorSplit a b + ((n : ℝ) + 1) * (b / 2) := by
  have h := min_le_right a (b / 2)
  dsimp [anchorSplit]
  linarith

private theorem pairProduct_eq_spacing_pairs {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    pairProduct f = ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then f i.castSucc j.succ else 1 := by
  unfold pairProduct
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1), if Fin.last n < j then f (Fin.last n) j else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp [not_lt_of_ge (Fin.le_last j)]
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  rw [ite_eq_right (not_lt_of_ge (Fin.zero_le i.castSucc)), one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.castSucc_lt_succ_iff]

private theorem triangular_product_endpoints {n : ℕ} (f : Fin n → ℝ) :
    (∏ i, ∏ j, if i ≤ j then f i * f j else 1) = ∏ i, (f i) ^ (n + 1) := by
  have hsplit (i j : Fin n) : (if i ≤ j then f i * f j else 1) =
      (if i ≤ j then f i else 1) * (if i ≤ j then f j else 1) := by split_ifs <;> simp
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [show (∏ i, ∏ j, if i ≤ j then f j else 1) =
    (∏ i, ∏ j, if j ≤ i then f i else 1) by rw [Finset.prod_comm]]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hend (j : Fin n) :
      (if i ≤ j then f i else 1) * (if j ≤ i then f i else 1) =
      f i * (if j = i then f i else 1) := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.le, not_le_of_gt hij, hij.ne']
    · simp
    · simp [hij.le, not_le_of_gt hij, hij.ne, one_mul, mul_one]
  simp_rw [hend, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Finset.prod_ite_eq', pow_succ]

/-- Prefix sums turn nonnegative spacings into ordered nonnegative points. -/
private def spacingMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private noncomputable def spacingPrefix (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ :=
  Matrix.toLin' (spacingMatrix m)

private theorem spacingPrefix_apply (m : ℕ) (y : Fin m → ℝ) (i : Fin m) :
    spacingPrefix m y i = ∑ j ∈ Finset.Iic i, y j := by
  simp only [spacingPrefix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, spacingMatrix]
  rw [show Finset.Iic i = Finset.univ.filter (· ≤ i) by ext j; simp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private theorem spacingPrefix_sub {m : ℕ} (y : Fin m → ℝ) {i j : Fin m} (hij : i ≤ j) :
    spacingPrefix m y j - spacingPrefix m y i = ∑ k ∈ Finset.Ioc i j, y k := by
  have hsub : Finset.Ioc i j ⊆ Finset.Iic j := fun k hk => Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hk).2
  simp only [spacingPrefix_apply]
  have h := Finset.sum_sdiff (f := y) hsub
  rw [Finset.Iic_sdiff_Ioc_self_of_le hij] at h
  linarith

private theorem spacingPrefix_det (m : ℕ) : LinearMap.det (spacingPrefix m) = 1 := by
  rw [spacingPrefix, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular]
  · simp [spacingMatrix]
  · intro i j hij
    change i < j at hij
    simp [spacingMatrix, not_le.mpr hij]

private theorem spacingPrefix_measurePreserving (m : ℕ) :
    MeasurePreserving (spacingPrefix m) volume volume := by
  refine ⟨(LinearMap.continuous_on_pi _).measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (show LinearMap.det (spacingPrefix m) ≠ 0 by
    rw [spacingPrefix_det]; norm_num), spacingPrefix_det]
  simp

private theorem spacingPrefix_measurableEmbedding (m : ℕ) :
    MeasurableEmbedding (spacingPrefix m) := by
  let e := ((spacingPrefix m).equivOfDetNeZero (by rw [spacingPrefix_det]; norm_num)).toContinuousLinearEquiv
  exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private def positiveOrthant (m : ℕ) : Set (Fin m → ℝ) := univ.pi (fun _ => Ici 0)

private def orderedOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ Monotone x }

private theorem mem_positiveOrthant {m : ℕ} {y : Fin m → ℝ} :
    y ∈ positiveOrthant m ↔ ∀ i, 0 ≤ y i := by simp only [positiveOrthant, mem_pi, mem_univ, true_implies, mem_Ici]

private theorem spacingPrefix_preimage_orderedOrthant (m : ℕ) :
    spacingPrefix m ⁻¹' orderedOrthant m = positiveOrthant m := by
  ext y
  simp only [mem_preimage, orderedOrthant, mem_ofPred_eq, mem_positiveOrthant]
  constructor
  · intro h j
    cases m with
    | zero => exact Fin.elim0 j
    | succ n =>
      refine Fin.cases ?_ (fun i => ?_) j
      · have hz := h.1 (0 : Fin (n + 1))
        have hzero : Finset.Iic (0 : Fin (n + 1)) = {0} := by
          ext k
          simp
        simpa only [spacingPrefix_apply, hzero, Finset.sum_singleton] using hz
      · have hd : spacingPrefix (n + 1) y i.castSucc ≤ spacingPrefix (n + 1) y i.succ :=
          h.2 (by simp [Fin.le_def])
        have hioc : Finset.Ioc i.castSucc i.succ = {i.succ} := by
          ext k
          simp only [Finset.mem_Ioc, Finset.mem_singleton]
          constructor
          · intro h
            apply Fin.ext
            simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h ⊢
            omega
          · rintro rfl
            simp [Fin.lt_def]
        rw [← sub_nonneg, spacingPrefix_sub y (by simp [Fin.le_def]), hioc, Finset.sum_singleton]
          at hd
        exact hd
  · intro h
    constructor
    · intro j
      rw [spacingPrefix_apply]
      exact Finset.sum_nonneg fun i _ => h i
    · intro i j hij
      rw [← sub_nonneg, spacingPrefix_sub y hij]
      exact Finset.sum_nonneg fun k _ => h k

private noncomputable def spacingExponent (n : ℕ) (a b : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (a + (n : ℝ) * anchorSplit a b)
    (fun _ => a - anchorSplit a b + ((n : ℝ) + 1) * (b / 2))

private theorem spacingExponent_gt_one (n : ℕ) {a b : ℝ}
    (h₁ : 1 < a + (n : ℝ) * b / 2) (h₂ : 1 < ((n : ℝ) + 1) * a) (j : Fin (n + 1)) :
    1 < spacingExponent n a b j := by
  refine Fin.cases ?_ (fun _ => ?_) j
  · simpa only [spacingExponent, Fin.cons_zero] using anchorSplit_first_tail_gt_one n h₁ h₂
  · simpa only [spacingExponent, Fin.cons_succ] using anchorSplit_other_tail_gt_one n h₁

private theorem separated_spacing_bound (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (y : Fin (n + 1) → ℝ) (hy : ∀ i, 0 ≤ y i) :
    euclideanEnvelope a b (spacingPrefix (n + 1) y) ≤
      ((2 ^ a) ^ (n + 1) * pairProduct (n := n + 1) (fun _ _ => 2 ^ b)) *
        ∏ j, (1 + y j) ^ (-spacingExponent n a b j) := by
  let c := anchorSplit a b
  let z (j : Fin (n + 1)) := 1 + y j
  let x := spacingPrefix (n + 1) y
  have horth : x ∈ orderedOrthant (n + 1) := by
    change y ∈ spacingPrefix (n + 1) ⁻¹' orderedOrthant (n + 1)
    rw [spacingPrefix_preimage_orderedOrthant]
    exact mem_positiveOrthant.mpr hy
  have hc : 0 ≤ c := le_min ha (by positivity)
  have hac : 0 ≤ a - c := sub_nonneg.mpr (min_le_left _ _)
  have hz (j : Fin (n + 1)) : 0 < z j := add_pos_of_pos_of_nonneg zero_lt_one (hy j)
  have hanchor_le (i j : Fin (n + 1)) (hij : i ≤ j) : z i ≤ 1 + x j := by
    dsimp [z, x]
    rw [spacingPrefix_apply]
    exact add_le_add_right
      (Finset.single_le_sum (f := y) (fun k _ => hy k) (Finset.mem_Iic.mpr hij)) _
  have hanchor :
      (∏ j, (1 + |x j| ^ a)⁻¹) ≤
        (2 ^ a) ^ (n + 1) * (z 0 ^ (-(a + (n : ℝ) * c)) *
          ∏ j : Fin n, z j.succ ^ (-(a - c))) := calc
    _ ≤ ∏ j, 2 ^ a * (z 0 ^ (-c) * z j ^ (-(a - c))) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (decay_pos (abs_nonneg _) _).le) fun j _ => ?_
      rw [abs_of_nonneg (horth.1 j)]
      simpa only [show c + (a - c) = a by ring] using
        decay_split (horth.1 j) (hz 0) (hz j) (hanchor_le 0 j (Fin.zero_le _))
          (hanchor_le j j le_rfl) hc hac
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib]
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_mul_natCast (hz 0).le, Fin.prod_univ_succ, ← mul_assoc (z 0 ^ _),
        ← Real.rpow_add (hz 0)]
      congr 3
      push_cast
      ring
  have hpairTerm (i j : Fin n) (hij : i ≤ j) :
      (1 + |x i.castSucc - x j.succ| ^ b)⁻¹ ≤
        2 ^ b * (z i.succ ^ (-(b / 2)) * z j.succ ^ (-(b / 2))) := by
    have hij' : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
    have hdiff : |x i.castSucc - x j.succ| = ∑ k ∈ Finset.Ioc i.castSucc j.succ, y k := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (horth.2 hij'.le))]
      exact spacingPrefix_sub y hij'.le
    rw [hdiff]
    have hleft : i.succ ∈ Finset.Ioc i.castSucc j.succ :=
      Finset.mem_Ioc.mpr ⟨Fin.castSucc_lt_succ_iff.mpr le_rfl,
        Fin.succ_le_succ_iff.mpr hij⟩
    have hright : j.succ ∈ Finset.Ioc i.castSucc j.succ := Finset.mem_Ioc.mpr ⟨hij', le_rfl⟩
    simpa only [add_halves] using decay_split (Finset.sum_nonneg (fun k _ => hy k))
      (hz i.succ) (hz j.succ)
      (add_le_add_right (Finset.single_le_sum (f := y) (fun k _ => hy k) hleft) 1)
      (add_le_add_right (Finset.single_le_sum (f := y) (fun k _ => hy k) hright) 1)
      (div_nonneg hb (by norm_num : 0 ≤ (2 : ℝ))) (div_nonneg hb (by norm_num : 0 ≤ (2 : ℝ)))
  let w (j : Fin n) := z j.succ ^ (-(b / 2))
  have hpair :
      pairProduct (fun i j => (1 + |x i - x j| ^ b)⁻¹) ≤
        pairProduct (n := n + 1) (fun _ _ => 2 ^ b) *
          ∏ j : Fin n, z j.succ ^ (-(((n : ℝ) + 1) * (b / 2))) := calc
    _ = ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then (1 + |x i.castSucc - x j.succ| ^ b)⁻¹ else 1 :=
      pairProduct_eq_spacing_pairs _
    _ ≤ ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then 2 ^ b * (w i * w j) else 1 := by
      have hnonneg (i j : Fin n) :
          0 ≤ (if i ≤ j then (1 + |x i.castSucc - x j.succ| ^ b)⁻¹ else 1) := by
        split_ifs
        · exact (decay_pos (abs_nonneg _) _).le
        · exact zero_le_one
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun j _ => hnonneg i j)) ?_
      intro i _
      refine Finset.prod_le_prod₀ (fun j _ => hnonneg i j) fun j _ => ?_
      split_ifs with hij
      · exact hpairTerm i j hij
      · exact le_rfl
    _ = _ := by
      have hsplit (i j : Fin n) : (if i ≤ j then 2 ^ b * (w i * w j) else 1) =
          (if i ≤ j then 2 ^ b else 1) * (if i ≤ j then w i * w j else 1) := by
        split_ifs <;> simp
      simp_rw [pairProduct_eq_spacing_pairs (fun _ _ => (2 : ℝ) ^ b), hsplit, Finset.prod_mul_distrib,
        triangular_product_endpoints w]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [w]
      rw [← Real.rpow_mul_natCast (hz j.succ).le]
      congr 1
      push_cast
      ring
  have hanchor_nonneg : 0 ≤ (2 ^ a) ^ (n + 1) * (z 0 ^ (-(a + (n : ℝ) * c)) *
      ∏ j : Fin n, z j.succ ^ (-(a - c))) :=
    mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (hz 0).le _)
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz j.succ).le _))
  have hbound := mul_le_mul hanchor hpair
    (pairProduct_nonneg_of_nonneg _ fun _ _ => (decay_pos (abs_nonneg _) _).le) hanchor_nonneg
  unfold euclideanEnvelope
  change _ ≤ ((2 ^ a) ^ (n + 1) * pairProduct (n := n + 1) (fun _ _ => 2 ^ b)) *
    ∏ j, z j ^ (-spacingExponent n a b j)
  refine hbound.trans_eq ?_
  rw [Fin.prod_univ_succ (f := fun j => z j ^ (-spacingExponent n a b j))]
  simp only [spacingExponent, Fin.cons_zero, Fin.cons_succ]
  calc
    _ = ((2 ^ a) ^ (n + 1) * pairProduct (n := n + 1) (fun _ _ => 2 ^ b)) *
        (z 0 ^ (-(a + (n : ℝ) * c)) *
          ∏ j : Fin n, z j.succ ^ (-(a - c)) * z j.succ ^ (-(((n : ℝ) + 1) * (b / 2)))) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_add (hz j.succ)]
      congr 1
      ring

private theorem integrableOn_orderedOrthant (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 1 < a + (n : ℝ) * b / 2) (h₂ : 1 < ((n : ℝ) + 1) * a) :
    IntegrableOn (euclideanEnvelope a b) (orderedOrthant (n + 1)) := by
  let f := fun y : Fin (n + 1) → ℝ => ∏ j, (1 + y j) ^ (-spacingExponent n a b j)
  have hf : IntegrableOn f (positiveOrthant (n + 1)) := by
    unfold IntegrableOn positiveOrthant
    rw [volume_pi, Measure.restrict_pi_pi]
    refine Integrable.fintype_prod (μ := fun _ : Fin (n + 1) =>
      (volume : Measure ℝ).restrict (Ici 0)) (f := fun j t =>
        (1 + t) ^ (-spacingExponent n a b j)) fun j => ?_
    have h := integrableOn_add_rpow_Ioi_of_lt (c := 0) (m := 1)
      (neg_lt_neg (spacingExponent_gt_one n h₁ h₂ j)) (by norm_num)
    exact (by simpa only [add_comm] using h.congr_set_ae Ioi_ae_eq_Ici.symm :
      IntegrableOn (fun t : ℝ => (1 + t) ^ (-spacingExponent n a b j)) (Ici 0))
  have hmeas : MeasurableSet (positiveOrthant (n + 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ici
  rw [← (spacingPrefix_measurePreserving _).integrableOn_comp_preimage
    (spacingPrefix_measurableEmbedding _), spacingPrefix_preimage_orderedOrthant]
  refine (hf.const_mul ((2 ^ a) ^ (n + 1) * pairProduct (n := n + 1) (fun _ _ => 2 ^ b))).mono_nonneg
    ((continuous_euclideanEnvelope ha hb).comp
      (LinearMap.continuous_on_pi (spacingPrefix _))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => euclideanEnvelope_nonneg a b (spacingPrefix _ y)) ?_
  filter_upwards [ae_restrict_mem hmeas] with y hy
  exact separated_spacing_bound n ha hb y (mem_positiveOrthant.mp hy)

private theorem pairProduct_mul_self_eq_offDiagonal {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    pairProduct f * pairProduct f = ∏ i, ∏ j, if i ≠ j then f i j else 1 := by
  have htranspose : pairProduct f = ∏ i, ∏ j, if j < i then f i j else 1 := calc
    _ = ∏ j, ∏ i, if i < j then f i j else 1 := Finset.prod_comm
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [hsymm j i]
  nth_rw 2 [htranspose]
  simp only [pairProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le, hij.ne]
  · simp
  · simp [hji, not_lt.mpr hji.le, hji.ne.symm]

private theorem pairProduct_comp_perm {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hnonneg : ∀ i j, 0 ≤ f i j)
    (σ : Equiv.Perm (Fin m)) : pairProduct (fun i j => f (σ i) (σ j)) = pairProduct f := by
  apply (mul_self_inj_of_nonneg (pairProduct_nonneg_of_nonneg _ fun i j => hnonneg (σ i) (σ j))
    (pairProduct_nonneg_of_nonneg f hnonneg)).mp
  rw [pairProduct_mul_self_eq_offDiagonal _ (fun i j => hsymm (σ i) (σ j)),
    pairProduct_mul_self_eq_offDiagonal f hsymm]
  calc
    _ = ∏ i, ∏ j, if σ i ≠ σ j then f (σ i) (σ j) else 1 := by
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    _ = _ := by
      have hinner (i : Fin m) :
          (∏ j, if σ i ≠ σ j then f (σ i) (σ j) else 1) =
            ∏ j, if σ i ≠ j then f (σ i) j else 1 :=
        Equiv.prod_comp σ (fun j => if σ i ≠ j then f (σ i) j else 1)
      simp_rw [hinner]
      exact Equiv.prod_comp σ (fun i => ∏ j, if i ≠ j then f i j else 1)

private theorem euclideanEnvelope_comp_perm {m : ℕ} (a b : ℝ) (x : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : euclideanEnvelope a b (x ∘ σ) = euclideanEnvelope a b x := by
  simp only [euclideanEnvelope, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun j => (1 + |x j| ^ a)⁻¹),
    pairProduct_comp_perm (fun i j => (1 + |x i - x j| ^ b)⁻¹)
      (fun i j => by rw [abs_sub_comm]) (fun i j => (decay_pos (abs_nonneg _) _).le) σ]

private theorem euclideanEnvelope_le_radial {m : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin m → ℝ) : euclideanEnvelope a b x ≤ euclideanEnvelope a b (fun j => |x j|) := by
  simp only [euclideanEnvelope, abs_abs]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => (decay_pos (abs_nonneg _) _).le)
  unfold pairProduct
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun j _ => ?_)) ?_
  · split_ifs <;> first | exact (decay_pos (abs_nonneg _) _).le | positivity
  · intro i _
    refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · split_ifs <;> first | exact (decay_pos (abs_nonneg _) _).le | positivity
    · split_ifs
      · have hdiff : |(|x i| - |x j|)| ≤ |x i - x j| := by
          simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (x i) (x j)
        exact inv_anti₀ (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg _) _))
          (add_le_add_right (Real.rpow_le_rpow (abs_nonneg _) hdiff hb) 1)
      · exact le_rfl

private theorem measurableSet_orderedOrthant (m : ℕ) : MeasurableSet (orderedOrthant m) := by
  rw [show orderedOrthant m = (⋂ i : Fin m, {x | 0 ≤ x i}) ∩
      (⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≤ j, {x : Fin m → ℝ | x i ≤ x j}) by
    ext x
    simp [orderedOrthant, Monotone]]
  refine (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

private def signEquiv (neg : Bool) : ℝ ≃ᵐ ℝ :=
  if neg then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

private theorem signEquiv_apply (neg : Bool) (t : ℝ) :
    signEquiv neg t = if neg then -t else t := by cases neg <;> rfl

private theorem signEquiv_measurePreserving (neg : Bool) :
    MeasurePreserving (signEquiv neg) volume volume := by
  cases neg
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_neg _

private def signedPerm {m : ℕ} (signs : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.piCongrRight fun i => signEquiv (signs i)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm)

private theorem signedPerm_apply {m : ℕ} (signs : Fin m → Bool) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) (i : Fin m) : signedPerm signs σ x i = signEquiv (signs (σ i)) (x (σ i)) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
    (fun i => signEquiv (signs i) (x i)) i = _
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

private theorem signedPerm_measurePreserving {m : ℕ} (signs : Fin m → Bool)
    (σ : Equiv.Perm (Fin m)) : MeasurePreserving (signedPerm signs σ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ.symm).comp
    (volume_preserving_pi (fun i => signEquiv_measurePreserving (signs i)))

private theorem signedPerm_apply_eq_abs_of_nonneg {m : ℕ} {signs : Fin m → Bool}
    {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} {i : Fin m} (hi : 0 ≤ signedPerm signs σ x i) :
    signedPerm signs σ x i = |x (σ i)| := by
  rw [signedPerm_apply, signEquiv_apply] at hi ⊢
  split_ifs at hi ⊢
  · exact (abs_of_nonpos (neg_nonneg.mp hi)).symm
  · exact (abs_of_nonneg hi).symm

private theorem signedPerm_sort_mem_orderedOrthant {m : ℕ} (x : Fin m → ℝ) :
    signedPerm (fun i => decide (x i < 0)) (Tuple.sort fun i => |x i|) x ∈ orderedOrthant m := by
  have heq : signedPerm (fun i => decide (x i < 0)) (Tuple.sort fun i => |x i|) x =
      (fun i => |x i|) ∘ Tuple.sort (fun i => |x i|) := by
    ext i
    simp only [signedPerm_apply, signEquiv_apply, Function.comp_apply, decide_eq_true_eq]
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (not_lt.mp h)).symm
  rw [heq]
  exact ⟨fun _ => abs_nonneg _, Tuple.monotone_sort _⟩

/-- Radial form of Lemma 2.18, used for the principal circular chart in Proposition 2.17. -/
theorem integrable_radialEuclideanEnvelope {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 1 < a + ((m : ℝ) - 1) * b / 2) (h₂ : 1 < (m : ℝ) * a) :
    Integrable (fun x : Fin m → ℝ => euclideanEnvelope a b (fun i => |x i|)) := by
  cases m with
  | zero => norm_num at h₂
  | succ n =>
    have hordered : IntegrableOn (euclideanEnvelope a b) (orderedOrthant (n + 1)) :=
      integrableOn_orderedOrthant n ha hb (by simpa using h₁) (by simpa using h₂)
    let sector (p : (Fin (n + 1) → Bool) × Equiv.Perm (Fin (n + 1))) :=
      signedPerm p.1 p.2 ⁻¹' orderedOrthant (n + 1)
    have hcover : (⋃ p, sector p) = univ := by
      apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr ⟨⟨fun i => decide (x i < 0), Tuple.sort (fun i => |x i|)⟩,
        signedPerm_sort_mem_orderedOrthant x⟩
    apply (integrableOn_univ).mp
    rw [← hcover, integrableOn_finite_iUnion]
    intro p
    have hsector := ((signedPerm_measurePreserving p.1 p.2).integrableOn_comp_preimage
      (signedPerm p.1 p.2).measurableEmbedding).mpr hordered
    refine hsector.congr_fun (fun x hx => ?_)
      ((signedPerm p.1 p.2).measurable (measurableSet_orderedOrthant _))
    have hx' : signedPerm p.1 p.2 x ∈ orderedOrthant (n + 1) := hx
    have habs : signedPerm p.1 p.2 x = (fun i => |x i|) ∘ p.2 := by
      funext i
      exact signedPerm_apply_eq_abs_of_nonneg (hx'.1 i)
    change euclideanEnvelope a b (signedPerm p.1 p.2 x) = euclideanEnvelope a b (fun i => |x i|)
    rw [habs, euclideanEnvelope_comp_perm]

/-- Lemma 2.18 of arXiv:2602.08739v1 with the two strict tail conditions from the source. -/
theorem lemma2_18 {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : 1 < a + ((m : ℝ) - 1) * b / 2) (h₂ : 1 < (m : ℝ) * a) :
    Integrable (euclideanEnvelope (m := m) a b) :=
  (integrable_radialEuclideanEnvelope ha hb h₁ h₂).mono_nonneg
    (continuous_euclideanEnvelope ha hb).aestronglyMeasurable
    (Filter.Eventually.of_forall (euclideanEnvelope_nonneg a b))
    (Filter.Eventually.of_forall (euclideanEnvelope_le_radial a hb))

private theorem const_exponent_sum (m : ℕ) (s : ℝ) :
    (∑ _ : Fin m, 2 * s) = (m : ℝ) * (2 * s) := by
  simp [nsmul_eq_mul]

private theorem euclidean_multipointBound_const {m : ℕ} (β δ s : ℝ) (x : Fin m → ℝ) :
    multipointBound (fun u v => |u - v|) β δ (fun _ => 2 * s) x =
      euclideanEnvelope (4 * (δ - (m : ℝ) * s) * s / β) (4 * s ^ 2 / β) x := by
  rw [multipointBound, euclideanEnvelope, const_exponent_sum]
  simp only [sub_zero, show (2 * δ - (m : ℝ) * (2 * s)) * (2 * s) =
    4 * (δ - (m : ℝ) * s) * s by ring, show 2 * s * (2 * s) = 4 * s ^ 2 by ring]

private theorem prop2_17_sub_pos {m : ℕ} {β δ s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) : 0 < δ - (m : ℝ) * s := by
  by_contra! hnonpos
  have : 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos) hs.le
  linarith

/-- The radially reflected real-line multipoint bound is integrable under the two
strict tail inequalities in Proposition 2.17 of arXiv:2602.08739v1. -/
theorem integrable_radial_multipointBound_const {m : ℕ} {β δ s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) :
    Integrable (fun x : Fin m → ℝ =>
      multipointBound (fun u v => |u - v|) β δ (fun _ => 2 * s) (fun j => |x j|)) := by
  let a := 4 * (δ - (m : ℝ) * s) * s / β
  let b := 4 * s ^ 2 / β
  have hadd := prop2_17_sub_pos hβ hs h₂
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ht₁ : 1 < a + ((m : ℝ) - 1) * b / 2 := by
    rw [show a + ((m : ℝ) - 1) * b / 2 = 2 * s * (2 * δ - ((m : ℝ) + 1) * s) / β by
      dsimp [a, b]; ring]
    exact (lt_div_iff₀ hβ).mpr (by simpa only [one_mul] using h₁)
  have ht₂ : 1 < (m : ℝ) * a := by
    rw [show (m : ℝ) * a = (4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) / β by
      dsimp [a]; ring]
    exact (lt_div_iff₀ hβ).mpr (by simpa only [one_mul] using h₂)
  simp_rw [euclidean_multipointBound_const]
  exact integrable_radialEuclideanEnvelope ha hb ht₁ ht₂

/-- An integrable majorant independent of `N` for the circular bound in Proposition 2.17. -/
theorem exists_integrable_radial_multipointBound_majorant {m : ℕ} {β δ s : ℝ}
    (hβ : 0 < β) (hs : 0 < s)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) :
    ∃ C : ℝ, 0 < C ∧
      Integrable (fun x : Fin m → ℝ =>
        C * multipointBound (fun u v => |u - v|) β δ (fun _ => 2 * s) (fun j => |x j|)) ∧
      ∀ {N : ℕ}, 0 < N → ∀ x : Fin m → ℝ, (∀ j, x j ∈ spatialInterval N) →
        multipointBound (scaledChord N) β δ (fun _ => 2 * s) x ≤
          C * multipointBound (fun u v => |u - v|) β δ (fun _ => 2 * s) (fun j => |x j|) := by
  have hsum : (∑ _ : Fin m, 2 * s) ≤ 2 * δ := by
    rw [const_exponent_sum]
    linarith [prop2_17_sub_pos hβ hs h₂]
  obtain ⟨C, hC, hbound⟩ := exists_multipointBound_scaledChord_le_radial β δ
    (fun _ : Fin m => 2 * s) hβ (fun _ => by positivity) hsum
  exact ⟨C, hC, (integrable_radial_multipointBound_const hβ hs h₁ h₂).const_mul C, hbound⟩

end SineBetaMom

end
