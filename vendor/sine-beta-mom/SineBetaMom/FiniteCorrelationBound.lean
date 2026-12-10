module

public import SineBetaMom.FiniteCorrelation
public import SineBetaMom.CorrelationPrefactor
import SineBetaMom.ChordGeometry
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private theorem pairProduct_mul {m : ℕ} (f g : Fin m → Fin m → ℝ) :
    pairProduct (fun i j => f i j * g i j) = pairProduct f * pairProduct g := by
  unfold pairProduct
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split <;> simp_all

private theorem pairProduct_const {m : ℕ} (c : ℝ) :
    pairProduct (fun _ _ : Fin m => c) = c ^ m.choose 2 := by
  classical
  unfold pairProduct
  rw [← Finset.prod_product Finset.univ Finset.univ
    (fun p : Fin m × Fin m => if p.1 < p.2 then c else 1)]
  simp only [← Finset.prod_filter, Finset.prod_const, Finset.card_product_filter_lt,
    Finset.card_univ, Fintype.card_fin]

private theorem pairProduct_le {m : ℕ} (f g : Fin m → Fin m → ℝ)
    (hf : ∀ i j, i < j → 0 ≤ f i j) (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairProduct f ≤ pairProduct g := by
  unfold pairProduct
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.prod_nonneg fun j _ => by split <;> simp_all
  · intro i _
    exact Finset.prod_le_prod₀ (fun j _ => by split <;> simp_all)
      (fun j _ => by split <;> simp_all)

private theorem pairProduct_succ {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → ℝ) :
    pairProduct f = (∏ j : Fin m, f 0 j.succ) *
      pairProduct (fun i j => f i.succ j.succ) := by
  unfold pairProduct
  have hpos (j : Fin m) : 0 < j.succ := Fin.pos_iff_ne_zero.mpr j.succ_ne_zero
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ (fun j => ite ((0 : Fin (m + 1)) < j) (f 0 j) 1),
    Fin.prod_univ_succ (fun j => ite (Fin.succ _ < j) (f (Fin.succ _) j) 1),
    lt_self_iff_false, hpos, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
    ite_true, ite_false, one_mul]

private theorem scaledChord_sub_sub (N : ℕ) (x y t : ℝ) :
    scaledChord N (x - t) (y - t) = scaledChord N x y := by
  rw [scaledChord_eq_two_mul_abs_sin, scaledChord_eq_two_mul_abs_sin, sub_sub_sub_cancel_right]

private theorem scaledChord_symm (N : ℕ) (x y : ℝ) :
    scaledChord N x y = scaledChord N y x := by
  simp [scaledChord, norm_sub_rev]

/-- Multiplying by one power of the rank per unordered pair gives the
Vandermonde product in the rescaled chord distances. -/
theorem circularWeight_rescale {m N : ℕ} (β : ℝ) (x : Angles m) :
    (N : ℝ) ^ (β * (m.choose 2 : ℝ)) * circularWeight β (fun i => x i / (N : ℝ)) =
      pairProduct (fun i j => scaledChord N (x i) (x j) ^ β) := by
  simp only [scaledChord, Real.mul_rpow (Nat.cast_nonneg N) (norm_nonneg _),
    pairProduct_mul]
  unfold circularWeight
  rw [pairProduct_const, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]

private def anchorExponents (β : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  if j = 0 then 0 else β

private theorem anchorExponents_sum (β : ℝ) (m : ℕ) :
    (∑ j, anchorExponents β m j) = (m : ℝ) * β := by
  simp [anchorExponents, Fin.sum_univ_succ]

private theorem anchored_multipointBound_le {m n : ℕ} {β : ℝ} (hβ : 0 < β)
    (y : Angles (m + 1)) (hy : y 0 = 0) :
    multipointBound (scaledChord n) β ((↑(m + 1) : ℝ) * β / 2)
        (anchorExponents β m) y ≤
      pairProduct (fun i j => (1 + scaledChord n (y i) (y j) ^ β)⁻¹) := by
  have h₁ : (2 * ((↑(m + 1) : ℝ) * β / 2) - (m : ℝ) * β) * β / β = β := by
    push_cast
    field_simp
    ring
  have h₂ : β * β / β = β := mul_div_cancel_right₀ β hβ.ne'
  let F (i j : Fin (m + 1)) : ℝ := (1 + scaledChord n (y i) (y j) ^ β)⁻¹
  have hF (i j : Fin (m + 1)) : 0 ≤ F i j :=
    inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg (scaledChord_nonneg n _ _) _))
  let A := ∏ j : Fin m, F 0 j.succ
  let B := pairProduct fun i j : Fin m => F i.succ j.succ
  have hA : 0 ≤ A := Finset.prod_nonneg fun j _ => hF 0 j.succ
  have hB : 0 ≤ B := pairProduct_nonneg (fun i j _ => hF i.succ j.succ)
  have hleft : (∏ j, (1 + scaledChord n (y j) 0 ^
      ((2 * ((↑(m + 1) : ℝ) * β / 2) - ∑ i, anchorExponents β m i) *
        anchorExponents β m j / β))⁻¹) = 2⁻¹ * A := by
    rw [anchorExponents_sum, Fin.prod_univ_succ]
    simp only [anchorExponents, ite_true, Fin.succ_ne_zero, ite_false, mul_zero, zero_div,
      Real.rpow_zero, one_add_one_eq_two, h₁]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp [F, hy, scaledChord_symm n (y j.succ) 0]
  have hright : pairProduct (fun i j =>
      (1 + scaledChord n (y i) (y j) ^ (anchorExponents β m i * anchorExponents β m j / β))⁻¹) =
        ((2 : ℝ)⁻¹) ^ m * B := by
    rw [pairProduct_succ]
    simp [anchorExponents, h₂, F, B, one_add_one_eq_two]
  have hOne : ((2 : ℝ)⁻¹) ≤ 1 := by norm_num
  have hPow : ((2 : ℝ)⁻¹) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) hOne
  unfold multipointBound
  rw [hleft, hright, pairProduct_succ]
  change (2⁻¹ * A) * (((2 : ℝ)⁻¹) ^ m * B) ≤ A * B
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hOne hA)
    (by simpa using mul_le_mul_of_nonneg_right hPow hB) (by positivity) hA

private theorem integral_anchored_le {m n N : ℕ} {β C : ℝ} (hβ : 0 < β)
    (hC : 0 ≤ C) (hn : 0 < n) (hN : 0 < N) (x : Angles (m + 1))
    (h : ∀ y : Angles (m + 1),
      multipointMoment β ((↑(m + 1) : ℝ) * β / 2) n (anchorExponents β m) y ≤
        ENNReal.ofReal (C * multipointBound (scaledChord n) β ((↑(m + 1) : ℝ) * β / 2)
          (anchorExponents β m) y)) :
    (∫ θ, (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ‖q θ (unitPoint (x j / (N : ℝ) - x 0 / (N : ℝ)))‖ ^ β)
      ∂jacobiLaw β ((↑(m + 1) : ℝ) * β / 2) n) ≤
      C * pairProduct (fun i j =>
        (1 + scaledChord n ((n : ℝ) / N * (x i - x 0)) ((n : ℝ) / N * (x j - x 0)) ^ β)⁻¹) := by
  let y : Angles (m + 1) := fun i => (n : ℝ) / N * (x i - x 0)
  let F (i j : Fin (m + 1)) : ℝ := (1 + scaledChord n (y i) (y j) ^ β)⁻¹
  let f (θ : Angles n) (j : Fin (m + 1)) : ℝ :=
    ‖q θ (unitPoint (x j / (N : ℝ) - x 0 / (N : ℝ)))‖ ^ β
  have hF : 0 ≤ C * pairProduct F := mul_nonneg hC
    (pairProduct_nonneg fun i j _ => inv_nonneg.mpr
      (add_nonneg zero_le_one (Real.rpow_nonneg (scaledChord_nonneg n _ _) _)))
  have hy : y 0 = 0 := by simp [y]
  have hq (θ : Angles n) (j : Fin (m + 1)) :
      scaledQ θ (y j : ℂ) = q θ (unitPoint (x j / (N : ℝ) - x 0 / (N : ℝ))) := by
    have hangle : y j / (n : ℝ) = x j / (N : ℝ) - x 0 / (N : ℝ) := by
      dsimp [y]
      rw [← sub_div]
      field_simp [show (n : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity]
    unfold scaledQ unitPoint
    rw [mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, hangle]
  have hp (θ : Angles n) :
      (∏ j, ‖scaledQ θ (y j : ℂ)‖ ^ anchorExponents β m j) =
        ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), f θ j := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp only [anchorExponents, ite_true, Real.rpow_zero, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    rw [hq, ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hf_meas : Measurable (fun θ : Angles n => ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), f θ j) := by
    apply Finset.measurable_prod
    intro j _
    unfold f q
    refine Measurable.pow ?_ measurable_const
    apply Measurable.norm
    apply Finset.measurable_prod
    intro i _
    have hu : Measurable (fun θ : Angles n => unitPoint (θ i)) :=
      continuous_unitPoint.measurable.comp (measurable_pi_apply i)
    exact (measurable_const.sub hu).div (measurable_const.sub hu)
  have hf_nonneg θ : 0 ≤ ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), f θ j :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hbound := (h y).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (anchored_multipointBound_le hβ y hy) hC))
  change (∫ θ, (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), f θ j)
      ∂jacobiLaw β ((↑(m + 1) : ℝ) * β / 2) n) ≤ C * pairProduct F
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
    hf_meas.aestronglyMeasurable, ← ENNReal.toReal_ofReal hF]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  simpa only [multipointMoment, hp] using hbound

private theorem chordProduct_bound {m n N : ℕ} (β : ℝ)
    (hn : 0 < n) (hN : 0 < N) (x : Angles m) (t : ℝ) :
    pairProduct (fun i j => scaledChord N (x i) (x j) ^ β) *
      pairProduct (fun i j =>
        (1 + scaledChord n ((n : ℝ) / N * (x i - t)) ((n : ℝ) / N * (x j - t)) ^ β)⁻¹) ≤
    ((N : ℝ) / n) ^ (β * (m.choose 2 : ℝ)) := by
  rw [← pairProduct_mul, Real.rpow_mul (by positivity : 0 ≤ (N : ℝ) / n), Real.rpow_natCast,
    ← pairProduct_const (m := m)]
  apply pairProduct_le
  · intro i j _
    exact mul_nonneg (Real.rpow_nonneg (scaledChord_nonneg N _ _) _)
      (inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg (scaledChord_nonneg n _ _) _)))
  · intro i j _
    set d := scaledChord n ((n : ℝ) / N * (x i - t)) ((n : ℝ) / N * (x j - t))
    have hd : 0 ≤ d := scaledChord_nonneg n _ _
    have hscale : scaledChord N (x i) (x j) = ((N : ℝ) / n) * d := by
      dsimp [d]
      rw [scaledChord_rescale hn hN, scaledChord_sub_sub, ← mul_assoc]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have hN' : (N : ℝ) ≠ 0 := by positivity
      rw [show (N : ℝ) / n * ((n : ℝ) / N) = 1 by field_simp, one_mul]
    rw [hscale, Real.mul_rpow (by positivity) hd, mul_assoc]
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one

private theorem correlation_prefactor_nonneg {β : ℝ} (hβ : 0 < β) (N m : ℕ) :
    0 ≤ correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
      onePointMoment β ((m : ℝ) * β / 2) (N - m) := by
  rw [onePointMoment_eq_normalizerRatio hβ.le]
  exact mul_nonneg (mul_nonneg (by unfold correlationCombinatorialFactor; positivity)
    (div_nonneg (circularZ_pos hβ.le (N - m)).le (circularZ_pos hβ.le N).le))
    (div_nonneg (jacobiZ_pos hβ.le (by positivity) (N - m)).le
      (circularZ_pos hβ.le (N - m)).le)

/-- Equation (21) follows from the checked finite correlation identity, the
one-point asymptotic in Lemma 2.6, and the corrected periodic Theorem 2.11. -/
theorem finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11
    (hOnePoint : lemma2_6) (hMulti : theorem2_11) : finiteScaledCorrelationUniform := by
  intro β m hβ hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let δ : ℝ := (↑(m + 1) : ℝ) * β / 2
  let e : ℝ := β * ((m + 1).choose 2 : ℝ)
  let p (N : ℕ) : ℝ := correlationCombinatorialFactor N (m + 1) *
    (circularZ β (N - (m + 1)) / circularZ β N) * onePointMoment β δ (N - (m + 1))
  have he : e = β * (↑(m + 1) : ℝ) / 2 * ((↑(m + 1) : ℝ) - 1) := by
    dsimp [e]
    rw [Nat.cast_choose_two]
    ring
  have hp := tendsto_correlationPrefactor_of_onePoint hβ (m + 1)
    (hOnePoint β δ hβ (by positivity))
  obtain ⟨A, hA⟩ := hp.bddAbove_range
  obtain ⟨B, hB, hMulti⟩ := hMulti β δ hβ (by positivity) (m + 1) (anchorExponents β m)
    (fun j => by unfold anchorExponents; split <;> positivity)
    (by rw [anchorExponents_sum]; dsimp [δ]; push_cast; nlinarith)
  refine ⟨max 1 A * B * (↑(m + 1) + 1 : ℝ) ^ e, ?_, ?_⟩
  · exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hB)
      (Real.rpow_pos_of_pos (by positivity) _)
  intro N hN x
  let n := N - (m + 1)
  have hn : 0 < n := Nat.sub_pos_of_lt hN
  have hN' : 0 < N := by omega
  have hnRel : n + (m + 1) = N := Nat.sub_add_cancel hN.le
  have hratio : (N : ℝ) / n ≤ ↑(m + 1) + 1 := by
    rw [div_le_iff₀ (show 0 < (n : ℝ) by positivity), ← hnRel]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  let V := pairProduct (fun i j => scaledChord N (x i) (x j) ^ β)
  let Q := pairProduct (fun i j =>
    (1 + scaledChord n ((n : ℝ) / N * (x i - x 0)) ((n : ℝ) / N * (x j - x 0)) ^ β)⁻¹)
  let I := ∫ θ, (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ‖q θ (unitPoint (x j / (N : ℝ) - x 0 / (N : ℝ)))‖ ^ β) ∂jacobiLaw β δ n
  have hI : I ≤ B * Q := integral_anchored_le hβ hB.le hn hN' x (hMulti n hn)
  have hV : 0 ≤ V := pairProduct_nonneg (fun i j _ =>
    Real.rpow_nonneg (scaledChord_nonneg N _ _) _)
  have hVQ : V * Q ≤ (↑(m + 1) + 1 : ℝ) ^ e :=
    (chordProduct_bound β hn hN' x (x 0)).trans
      (Real.rpow_le_rpow (by positivity) hratio (by positivity))
  have hpN : 0 ≤ p N / (N : ℝ) ^ (e + ↑(m + 1)) :=
    div_nonneg (correlation_prefactor_nonneg hβ N _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hpA : p N / (N : ℝ) ^ (e + ↑(m + 1)) ≤ max 1 A := by
    rw [he]
    exact (hA (mem_range_self N)).trans (le_max_right _ _)
  unfold finiteScaledCorrelation
  by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin (m + 1) => spatialInterval N)
  · rw [indicator_of_mem hx, prove_proposition2_5 β N (m + 1) hm hβ hN]
    change (N : ℝ) ^ (-(↑(m + 1) : ℝ)) *
      (correlationCombinatorialFactor N (m + 1) * (circularZ β n / circularZ β N) *
        circularWeight β (fun j => x j / (N : ℝ)) * onePointMoment β δ n * I) ≤ _
    have hNreal : 0 < (N : ℝ) := by positivity
    calc
      _ = (p N / (N : ℝ) ^ (e + ↑(m + 1))) * (V * I) := by
        change _ = (p N / (N : ℝ) ^ (e + ↑(m + 1))) *
          (pairProduct (fun i j => scaledChord N (x i) (x j) ^ β) * I)
        rw [← circularWeight_rescale β x, Real.rpow_add hNreal, Real.rpow_neg hNreal.le]
        have hpow : (N : ℝ) ^ e ≠ 0 := (Real.rpow_pos_of_pos hNreal _).ne'
        have hpow' : (N : ℝ) ^ (↑(m + 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNreal _).ne'
        dsimp [p]
        field_simp [hpow, hpow']
        ring
      _ ≤ (p N / (N : ℝ) ^ (e + ↑(m + 1))) * (V * (B * Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hV) hpN
      _ = (p N / (N : ℝ) ^ (e + ↑(m + 1))) * B * (V * Q) := by ring
      _ ≤ (p N / (N : ℝ) ^ (e + ↑(m + 1))) * B * (↑(m + 1) + 1 : ℝ) ^ e :=
        mul_le_mul_of_nonneg_left hVQ (mul_nonneg hpN hB.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpA hB.le)
        (Real.rpow_nonneg (by positivity) _)
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) hB.le)
      (Real.rpow_nonneg (by positivity) _)

end SineBetaMom

end
