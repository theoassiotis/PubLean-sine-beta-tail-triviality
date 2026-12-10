module

public import SineBetaMom.MomentIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

theorem pairProduct_add {m n : ℕ} (f : Fin (m + n) → Fin (m + n) → ℝ) :
    pairProduct f = pairProduct (fun i j => f (i.castAdd n) (j.castAdd n)) *
      pairProduct (fun i j => f (i.natAdd m) (j.natAdd m)) *
      (∏ i : Fin m, ∏ j : Fin n, f (i.castAdd n) (j.natAdd m)) := by
  have hcross (i : Fin m) (j : Fin n) : i.castAdd n < j.natAdd m := by
    change i.val < m + j.val
    omega
  have hleft (i j : Fin m) : i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl
  have hright (i j : Fin n) : i.natAdd m < j.natAdd m ↔ i < j := by
    change m + i.val < m + j.val ↔ i.val < j.val
    omega
  have hreverse (i : Fin n) (j : Fin m) : ¬i.natAdd m < j.castAdd n :=
    not_lt_of_gt (hcross j i)
  simp only [pairProduct, Fin.prod_univ_add, hleft, hright, ite_eq_left (hcross _ _),
    ite_eq_right (hreverse _ _), Finset.prod_const_one, Finset.prod_mul_distrib]
  ac_rfl

theorem prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (hf i (Finset.mem_insert_self i s))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem norm_sub_unitPoint (x y : ℝ) :
    ‖unitPoint x - unitPoint y‖ = ‖1 - unitPoint x * unitPoint (-y)‖ := by
  rw [unitPoint_neg, ← div_eq_mul_inv, ← norm_neg (unitPoint x - unitPoint y), neg_sub]
  have hy : unitPoint y ≠ 0 := Complex.exp_ne_zero _
  have heq : 1 - unitPoint x / unitPoint y = (unitPoint y - unitPoint x) / unitPoint y := by
    field_simp
  rw [heq, norm_div, norm_unitPoint, div_one]

theorem circularWeight_addCases {m n : ℕ} (β : ℝ) (x : Angles m) (θ : Angles n) :
    circularWeight β (Fin.addCases x θ : Angles (m+n)) =
      circularWeight β x * circularWeight β θ *
        (∏ j : Fin m, ‖characteristic θ (unitPoint (x j))‖ ^ β) := by
  unfold circularWeight
  rw [pairProduct_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold characteristic
  simp_rw [norm_sub_unitPoint, norm_prod]
  exact (prod_rpow_nonneg _ _ (fun _ _ => norm_nonneg _) _).symm

private theorem anchored_product {m n : ℕ} (hm : 0 < m) (β : ℝ)
    (x : Angles m) {θ : Angles n} (hθ : characteristic θ 1 ≠ 0) :
    (∏ j : Fin m, ‖characteristic θ (unitPoint (x j - x ⟨0, hm⟩))‖ ^ β) =
      ‖characteristic θ 1‖ ^ (2 * ((m : ℝ) * β / 2)) *
        (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          ‖q θ (unitPoint (x j - x ⟨0, hm⟩))‖ ^ β) := by
  have hnorm : 0 < ‖characteristic θ 1‖ := norm_pos_iff.mpr hθ
  have hf (z : ℂ) :
      ‖characteristic θ z‖ ^ β = ‖characteristic θ 1‖ ^ β * ‖q θ z‖ ^ β := by
    rw [q_eq_characteristic_div hθ, norm_div, Real.div_rpow (norm_nonneg _) hnorm.le]
    field_simp [(Real.rpow_pos_of_pos hnorm β).ne']
  have hprod :
      (∏ j : Fin m, ‖characteristic θ (unitPoint (x j - x ⟨0, hm⟩))‖ ^ β) =
        ∏ j : Fin m, ‖characteristic θ 1‖ ^ β * ‖q θ (unitPoint (x j - x ⟨0, hm⟩))‖ ^ β :=
    Finset.prod_congr rfl fun j _ => hf (unitPoint (x j - x ⟨0, hm⟩))
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul hnorm.le]
  rw [show β * (m : ℝ) = 2 * ((m : ℝ) * β / 2) by ring]
  have hanchor : ‖q θ (unitPoint (x ⟨0, hm⟩ - x ⟨0, hm⟩))‖ ^ β = 1 := by
    rw [sub_self, unitPoint_zero, q_eq_characteristic_div hθ, div_self hθ,
      norm_one, Real.one_rpow]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)), hanchor, mul_one]

/-- Proposition 2.5 for the periodic extension of the finite factorial marginal. -/
theorem prove_proposition2_5 : proposition2_5 := by
  intro β N m hm hβ hN x
  let t := x ⟨0, hm⟩
  let F (θ : Angles (N-m)) :=
    circularWeight β θ * (∏ j : Fin m, ‖characteristic θ (unitPoint (x j))‖ ^ β)
  have hF : Measurable F := by
    apply Continuous.measurable
    refine (continuous_circularWeight hβ.le _).mul (continuous_finsetProd _ fun j _ => ?_)
    exact ((continuous_characteristic (N - m)).comp
      (continuous_id.prodMk continuous_const)).norm.rpow_const (fun _ => Or.inr hβ.le)
  have hrot :
      (∫ θ, F θ ∂anglesVolume (N-m)) =
        ∫ θ, circularWeight β θ *
          (∏ j, ‖characteristic θ (unitPoint (x j - t))‖ ^ β) ∂anglesVolume (N-m) := by
    rw [← integral_rotateAngles (N-m) t hF]
    simp [F, circularWeight_rotate, characteristic_rotate]
  unfold finiteCorrelationPeriodic
  simp_rw [circularWeight_addCases]
  have hfac :
      (∫ θ, circularWeight β x * circularWeight β θ *
        (∏ j, ‖characteristic θ (unitPoint (x j))‖ ^ β) ∂anglesVolume (N-m)) =
        circularWeight β x * ∫ θ, F θ ∂anglesVolume (N-m) := by
    simp_rw [mul_assoc, integral_const_mul]
    rfl
  rw [hfac, hrot, onePointMoment_eq_normalizerRatio hβ.le,
    integral_jacobiLaw hβ.le (by positivity)]
  have htilt :
      (∫ θ, circularWeight β θ * (∏ j, ‖characteristic θ (unitPoint (x j - t))‖ ^ β)
        ∂anglesVolume (N-m)) =
      ∫ θ, jacobiWeight β ((m : ℝ) * β / 2) θ *
        (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          ‖q θ (unitPoint (x j - t))‖ ^ β) ∂anglesVolume (N-m) := by
    apply integral_congr_ae
    filter_upwards [characteristic_one_ne_zero_ae (N-m)] with θ hθ
    rw [show t = x ⟨0, hm⟩ from rfl, anchored_product hm β x hθ, jacobiWeight, mul_assoc]
  rw [htilt]
  have hZ := (jacobiZ_pos hβ.le (δ := (m : ℝ) * β / 2) (by positivity) (N-m)).ne'
  have hC := (circularZ_pos hβ.le (N-m)).ne'
  field_simp [hZ, hC, (circularZ_pos hβ.le N).ne']
  ring

end SineBetaMom

end
