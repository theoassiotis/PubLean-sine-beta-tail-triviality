module

public import SineBetaMom.MultipointTilt
public import SineBetaMom.ChordGeometry
public import SineBetaMom.OnePointBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The joint characteristic-polynomial estimate in §1.4, obtained from
Proposition 3.5 and the Killip–Nenciu representation in the source proof. -/
def CircularCharacteristicEstimate : Prop :=
  ∀ β : ℝ, 0 < β → ∀ (n : ℕ) (r : Fin n → ℝ), (∀ j, 0 ≤ r j) →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin n → ℝ,
      circularJointMoment β N r x ≤
        C * (N : ℝ) ^ ((∑ j, (r j)^2) / (2*β)) *
          pairProduct (fun i j =>
            truncatedReciprocal N ‖unitPoint (x i) - unitPoint (x j)‖ ^ (r i*r j/β))

/-- The anchor term and the pair term of the sharp bound use the same
two-point envelope after adjoining the anchor as the first coordinate. -/
noncomputable def chordEnvelope {n : ℕ} (β : ℝ) (N : ℕ) (r x : Fin n → ℝ) : ℝ :=
  pairProduct fun i j =>
    (1 + ((N : ℝ) * ‖unitPoint (x i) - unitPoint (x j)‖) ^ (r i * r j / β))⁻¹

private theorem pairProduct_succ {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    pairProduct f = (∏ j : Fin n, f 0 j.succ) *
      pairProduct (fun i j => f i.succ j.succ) := by
  simp [pairProduct, Fin.prod_univ_succ, Fin.succ_lt_succ_iff]

private noncomputable def pairSum {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private theorem pairSum_succ {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    pairSum f = (∑ j : Fin n, f 0 j.succ) + pairSum (fun i j => f i.succ j.succ) := by
  simp [pairSum, Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

private theorem sq_sum_eq_diag_add_pairs {n : ℕ} (r : Fin n → ℝ) :
    (∑ j, r j)^2 = (∑ j, (r j)^2) + 2 * pairSum (fun i j => r i * r j) := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ (fun j => r j), Fin.sum_univ_succ (fun j => (r j)^2),
      pairSum_succ, ← Finset.mul_sum, add_pow_two, ih (fun j => r j.succ)]
    ring

private theorem pairSum_div {n : ℕ} (f : Fin n → Fin n → ℝ) (a : ℝ) :
    pairSum (fun i j => f i j / a) = pairSum f / a := by
  simp only [pairSum, Finset.sum_div, apply_ite (· / a), zero_div]

private theorem pairProduct_mul {n : ℕ} (f g : Fin n → Fin n → ℝ) :
    pairProduct (fun i j => f i j * g i j) = pairProduct f * pairProduct g := by
  unfold pairProduct
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split <;> simp [*]

theorem pairProduct_le_of_nonneg {n : ℕ} {f g : Fin n → Fin n → ℝ}
    (hf : ∀ i j, i < j → 0 ≤ f i j) (hfg : ∀ i j, i < j → f i j ≤ g i j) :
    pairProduct f ≤ pairProduct g := by
  unfold pairProduct
  apply Finset.prod_le_prod₀
  · intro i _
    apply Finset.prod_nonneg
    intro j _
    split <;> first | exact hf i j (by assumption) | exact zero_le_one
  · intro i _
    apply Finset.prod_le_prod₀
    · intro j _
      split <;> first | exact hf i j (by assumption) | exact zero_le_one
    · intro j _
      split <;> first | exact hfg i j (by assumption) | exact le_rfl

private theorem pairProduct_rpow_eq {n : ℕ} {a : ℝ} (ha : 0 < a)
    (e : Fin n → Fin n → ℝ) :
    pairProduct (fun i j => a ^ (e i j)) = a ^ pairSum e := by
  unfold pairProduct pairSum
  rw [Real.rpow_sum_of_pos ha]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_sum_of_pos ha]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> simp [*]

theorem chordEnvelope_nonneg {n : ℕ} (β : ℝ) (N : ℕ) (r x : Fin n → ℝ) :
    0 ≤ chordEnvelope β N r x := by
  apply pairProduct_nonneg
  intro i j hij
  exact inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) _))

/-- Convert the cutoff powers in the source to the scaled-chord envelope,
with the rank power collected into the square of the total exponent. -/
theorem normalized_circularJointMoment_of_cutoff (h : CircularCharacteristicEstimate)
    (β : ℝ) (hβ : 0 < β) {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin n → ℝ,
      circularJointMoment β N r x ≤
        C * (N : ℝ)^((∑ j, r j)^2/(2*β)) * chordEnvelope β N r x := by
  obtain ⟨C, hC, hx⟩ := h β hβ n r hr
  let D := pairProduct (n := n) fun _ _ => (2 : ℝ)
  have hD : 0 < D := pairProduct_pos (fun _ _ _ => zero_lt_two)
  refine ⟨C * D, mul_pos hC hD, fun N hN x => ?_⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let e (i j : Fin n) := r i*r j/β
  let d (i j : Fin n) := ‖unitPoint (x i) - unitPoint (x j)‖
  let b (i j : Fin n) := (1 + ((N : ℝ) * d i j) ^ (e i j))⁻¹
  have he (i j : Fin n) : 0 ≤ e i j := div_nonneg (mul_nonneg (hr i) (hr j)) hβ.le
  have hb :
      pairProduct (fun i j => truncatedReciprocal N (d i j) ^ (e i j)) ≤
        D * (N : ℝ) ^ pairSum e * chordEnvelope β N r x := by
    calc
      _ ≤ pairProduct (fun i j => (2 : ℝ) * (N : ℝ) ^ (e i j) * b i j) := by
        apply pairProduct_le_of_nonneg
        · intro i j _
          exact Real.rpow_nonneg (div_nonneg hNr.le (by positivity)) _
        · intro i j _
          exact truncatedReciprocal_rpow_le N (norm_nonneg _) (he i j)
      _ = _ := by
        rw [pairProduct_mul, pairProduct_mul, pairProduct_rpow_eq hNr]
        rfl
  have hexp :
      (∑ j, (r j)^2) / (2*β) + pairSum e = (∑ j, r j)^2 / (2*β) := by
    dsimp [e]
    rw [pairSum_div, sq_sum_eq_diag_add_pairs]
    field_simp [hβ.ne']
  calc
    _ ≤ C * (N : ℝ)^((∑ j, (r j)^2)/(2*β)) *
        pairProduct (fun i j => truncatedReciprocal N (d i j) ^ (e i j)) := hx N hN x
    _ ≤ C * (N : ℝ)^((∑ j, (r j)^2)/(2*β)) *
        (D * (N : ℝ)^pairSum e * chordEnvelope β N r x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [← hexp, Real.rpow_add hNr]
      ring

private theorem chordEnvelope_anchor {ℓ : ℕ} (β δ : ℝ) (N : ℕ) (r x : Fin ℓ → ℝ) :
    chordEnvelope β N (Fin.cons (2 * δ - ∑ j, r j) r)
      (Fin.cons 0 (fun j => x j / (N : ℝ))) =
      multipointBound (scaledChord N) β δ r x := by
  unfold chordEnvelope multipointBound scaledChord
  rw [pairProduct_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_div, norm_sub_rev (unitPoint 0)]

/-- The normalized lower bound at the anchor that follows from Lemma 2.6. -/
def AnchorLowerBound : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      c * (N : ℝ) ^ (2 * δ^2 / β) ≤ onePointMoment β δ N

/-- The end of the paper's §3 proof. The two named hypotheses are the sources
of the estimates for the circular numerator and the anchor denominator. -/
theorem theorem2_11_of_circularEstimate_and_anchor
    (hCircular : CircularCharacteristicEstimate) (hAnchor : AnchorLowerBound) :
    theorem2_11 := by
  intro β δ hβ hδ ℓ r hr hsum
  let R : Fin (ℓ+1) → ℝ := Fin.cons (2*δ - ∑ j, r j) r
  have hR (j : Fin (ℓ+1)) : 0 ≤ R j := Fin.cases (sub_nonneg.mpr hsum) hr j
  have hRsum : (∑ j, R j) = 2*δ := by simp [R, Fin.sum_univ_succ]
  obtain ⟨C, hC, hJoint⟩ := normalized_circularJointMoment_of_cutoff hCircular β hβ R hR
  obtain ⟨c, hc, hL⟩ := hAnchor β δ hβ hδ
  refine ⟨C/c, div_pos hC hc, ?_⟩
  intro N hN x
  let p := (N : ℝ) ^ (2 * δ^2/β)
  let E := multipointBound (scaledChord N) β δ r x
  have hpn : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hEn : 0 ≤ E := by
    change 0 ≤ multipointBound (scaledChord N) β δ r x
    rw [← chordEnvelope_anchor]
    exact chordEnvelope_nonneg _ _ _ _
  have hD := hL N hN
  have hDpos : 0 < onePointMoment β δ N := (mul_pos hc hpn).trans_le hD
  have hNum := hJoint N hN (Fin.cons 0 (fun j => x j / (N : ℝ)))
  rw [hRsum, show (2 * δ)^2/(2*β) = 2 * δ^2/β by ring] at hNum
  have hNum' :
      circularJointMoment β N R (Fin.cons 0 (fun j => x j / (N : ℝ))) ≤ C * p * E := by
    dsimp only [R] at hNum
    rw [chordEnvelope_anchor] at hNum
    exact hNum
  rw [multipointMoment_eq_ofReal_circularJointMoment_div β δ hβ.le hδ.le N r x hr hsum]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hDpos).mpr
  calc
    _ ≤ C * p * E := hNum'
    _ = (C / c * E) * (c * p) := by field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (mul_nonneg (div_nonneg hC.le hc.le) hEn)

/-- Lemma 2.6 supplies the lower bound in the last step of §3. -/
theorem theorem2_11_of_circularEstimate_and_lemma2_6
    (hCircular : CircularCharacteristicEstimate) (hOnePoint : lemma2_6) :
    theorem2_11 :=
  theorem2_11_of_circularEstimate_and_anchor hCircular fun _ _ hβ hδ =>
    exists_onePointMoment_lower_bound hOnePoint hβ hδ.le

end SineBetaMom

end
