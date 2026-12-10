module

public import SineBetaMom.SzegoBlockTail
public import SineBetaMom.SzegoBlockGeometry
public import SineBetaMom.SzegoSeed
public import SineBetaMom.SzegoDyadicBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- Directions with phases frozen at the start of the block and translated by the drift. -/
noncomputable def frozenDirections {p : ℕ} (α : ℕ → ℂ) (x : Fin p → ℝ)
    (j k : ℕ) : Fin p → ℂ :=
  fun i => unitPoint (szegoPhase α (x i) j + (k : ℝ) * x i)

private theorem norm_unitPoint_sub_le_abs (a b : ℝ) : ‖unitPoint a - unitPoint b‖ ≤ |a-b| := by
  have h := scaledChord_eq_two_mul_abs_sin 1 a b
  simp only [scaledChord, Nat.cast_one, mul_one, one_mul, div_one] at h
  rw [h]
  calc
    _ ≤ 2 * |(a-b)/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
    _ = _ := by rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_nonneg two_pos.le]; ring

private theorem norm_phaseAmplitude_sub_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    (u v : Fin p → ℂ) {d : ℝ} (hd : ∀ i, ‖u i-v i‖ ≤ d) :
    ‖phaseAmplitude r u - phaseAmplitude r v‖ ≤ (∑ i, r i)*d := by
  unfold phaseAmplitude
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr i)]
  exact mul_le_mul_of_nonneg_left (hd i) (hr i)

private theorem phaseAmplitude_norm_sq_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    (u v : Fin p → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    {d : ℝ} (hd : ∀ i, ‖u i-v i‖ ≤ d) :
    ‖phaseAmplitude r u‖^2 ≤ ‖phaseAmplitude r v‖^2 + 2 * (∑ i, r i)^2 * d := by
  let S := ∑ i, r i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hr i
  have hU := norm_phaseAmplitude_le hr hu
  have hV := norm_phaseAmplitude_le hr hv
  have hD := norm_phaseAmplitude_sub_le hr u v hd
  by_cases h : ‖phaseAmplitude r u‖ ≤ ‖phaseAmplitude r v‖
  · have hd' : 0 ≤ S*d := (norm_nonneg _).trans hD
    calc
      _ ≤ ‖phaseAmplitude r v‖^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := by
        change _ ≤ _ + 2*S^2*d
        rw [show 2*S^2*d = 2*S*(S*d) by ring]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) hd')
  · have hDiff : ‖phaseAmplitude r u‖ - ‖phaseAmplitude r v‖ ≤ S*d :=
      (norm_sub_norm_le _ _).trans hD
    have hSum : ‖phaseAmplitude r u‖ + ‖phaseAmplitude r v‖ ≤ 2*S := by
      change ‖phaseAmplitude r u‖ ≤ S at hU
      change ‖phaseAmplitude r v‖ ≤ S at hV
      linarith only [hU, hV]
    have hg := mul_le_mul hDiff hSum (add_nonneg (norm_nonneg _) (norm_nonneg _))
      ((norm_nonneg _).trans hD)
    change _ ≤ _ + 2*S^2*d
    nlinarith only [hg]

/-- Freeze the phases at the beginning of a block. The deviation estimate
has a small deterministic part and a bounded exceptional event. -/
private theorem szegoAmplitude_frozen_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    (α : ℕ → ℂ) (x : Fin p → ℝ) (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖phaseAmplitude r (szegoDirections α (j+k) x)‖^2 ≤
      ‖phaseAmplitude r (frozenDirections α x j k)‖^2 +
        4*(∑ i, r i)^2 * (t + phaseBadIndicator α x j k t) := by
  let u := szegoDirections α (j+k) x
  let v := frozenDirections α x j k
  let I := phaseBadIndicator α x j k t
  have huv : ∀ i, ‖u i-v i‖ ≤ 2*(t+I) := by
    intro i
    by_cases he : ∃ i, t ≤ |prueferFluctuation α (x i) j k|
    · have h1 : I = 1 := by simp [I, phaseBadIndicator, he]
      rw [h1]
      have h2 := norm_sub_le (u i) (v i)
      change ‖u i-v i‖ ≤ 2*(t+1)
      have hu : ‖u i‖ = 1 := norm_unitPoint _
      have hv : ‖v i‖ = 1 := norm_unitPoint _
      rw [hu, hv] at h2
      linarith only [h2, ht]
    · have h0 : I = 0 := by simp [I, phaseBadIndicator, he]
      have hi : |prueferFluctuation α (x i) j k| ≤ t := (lt_of_not_ge fun h => he ⟨i,h⟩).le
      have hsub : szegoPhase α (x i) (j+k) - (szegoPhase α (x i) j + (k : ℝ)*x i) =
          prueferFluctuation α (x i) j k := by unfold prueferFluctuation; ring
      rw [h0]
      change ‖unitPoint _ - unitPoint _‖ ≤ _
      exact (norm_unitPoint_sub_le_abs _ _).trans (by rw [hsub]; linarith only [hi, ht])
  have h := phaseAmplitude_norm_sq_le hr u v (fun _ => (norm_unitPoint _).le)
    (fun _ => (norm_unitPoint _).le) huv
  change ‖phaseAmplitude r u‖^2 ≤ ‖phaseAmplitude r v‖^2 + 4*(∑ i, r i)^2 * (t+I)
  convert h using 1
  ring

private theorem measurable_frozenAmplitude_past {p : ℕ} (r x : Fin p → ℝ) (j k : ℕ) :
    @Measurable (ℕ → ℂ) ℂ (verblunskyPast j) _
      (fun α => phaseAmplitude r (frozenDirections α x j k)) := by
  let : MeasurableSpace (ℕ → ℂ) := verblunskyPast j
  unfold phaseAmplitude frozenDirections
  apply Finset.measurable_sum
  intro i _
  exact (continuous_unitPoint.measurable.comp
    ((measurable_szegoPhase_past j (x i)).add_const ((k : ℝ)*x i))).const_mul _

private theorem exists_condExp_frozen_step {p : ℕ} (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ)
    (hr : ∀ i, 0 ≤ r i) : ∃ K : ℝ, 0 < K ∧ ∀ (j k : ℕ) (x : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      let P := verblunskySequence β hβ
      let m := verblunskyPast j
      let J := (j : ℝ)+1
      let F (n : ℕ) (α : ℕ → ℂ) := szegoJointPower α n r x
      P[F (j+k+1) | m] ≤ᵐ[P] fun α =>
        (1 + ‖phaseAmplitude r (frozenDirections α x j k)‖^2/(2*β*J) + K*t/J + K/J^2) *
          P[F (j+k) | m] α + (K/J) *
            P[(fun α => F (j+k) α * phaseBadIndicator α x j k t) | m] α := by
  obtain ⟨K₀, hK₀, hStep⟩ := exists_szegoConditionalStep β hβ r hr
  let S := ∑ i, r i
  let L := 4*S^2/(2*β)
  let K := max K₀ L
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  refine ⟨K, hK, fun j k x t ht => ?_⟩
  let P := verblunskySequence β hβ
  let m := verblunskyPast j
  let J := (j : ℝ)+1
  let F (α : ℕ → ℂ) := szegoJointPower α (j+k) r x
  let I (α : ℕ → ℂ) := phaseBadIndicator α x j k t
  let U (α : ℕ → ℂ) := ‖phaseAmplitude r (frozenDirections α x j k)‖^2
  let A (α : ℕ → ℂ) := 1 + U α/(2*β*J) + K*t/J + K/J^2
  let b := K/J
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJle : J ≤ (((j+k : ℕ) : ℝ)+1) :=
    add_le_add (Nat.cast_le.mpr (Nat.le_add_right j k)) le_rfl
  have hA : ∀ α, 0 ≤ A α := fun α => by dsimp [A,U]; positivity
  have hAM : @Measurable (ℕ → ℂ) ℝ m _ A := by
    let : MeasurableSpace (ℕ → ℂ) := m
    have hm : Measurable U := (measurable_frozenAmplitude_past r x j k).norm.pow_const _
    exact (((hm.div_const (2*β*J)).const_add 1).add_const (K*t/J)).add_const (K/J^2)
  have hAint : Integrable (A*F) P := by
    apply (integrable_szegoJointPower β hβ (j+k) hr x).bdd_mul
      ((hAM.mono (verblunskyPast_le j) le_rfl).aestronglyMeasurable)
      (c := 1 + S^2/(2*β*J) + K*t/J + K/J^2)
    exact ae_of_all _ fun α => by
      rw [Real.norm_of_nonneg (hA α)]
      dsimp [A, U]
      have hAmp := norm_phaseAmplitude_le hr (u := frozenDirections α x j k)
        (fun i => (norm_unitPoint _).le)
      have hAmp2 := pow_le_pow_left₀ (norm_nonneg _) hAmp 2
      gcongr
  have hIint : Integrable (F*I) P :=
    (integrable_szegoJointPower β hβ (j+k) hr x).mul_bdd
      (measurable_phaseBadIndicator x j k t).aestronglyMeasurable (c := 1)
        (ae_of_all _ fun α => by
          have hi : 0 ≤ I α := phaseBadIndicator_nonneg ..
          rw [Real.norm_of_nonneg hi]
          exact phaseBadIndicator_le_one ..)
  have hStep' : P[(fun α => szegoJointPower α (j+k+1) r x) | verblunskyPast (j+k)] ≤ᵐ[P]
      A*F + b • (F*I) := by
    filter_upwards [hStep (j+k) x] with α hα
    refine hα.trans ?_
    have hIN : 0 ≤ I α := phaseBadIndicator_nonneg ..
    have hF : 0 ≤ F α := szegoJointPower_nonneg ..
    have hdiag : ‖phaseAmplitude r (szegoDirections α (j+k) x)‖^2 /
        (2*β*((((j+k : ℕ) : ℝ))+1)) ≤ U α/(2*β*J) + K*(t+I α)/J := by
      calc
        _ ≤ ‖phaseAmplitude r (szegoDirections α (j+k) x)‖^2/(2*β*J) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
        _ ≤ (U α + 4*S^2 * (t+I α))/(2*β*J) :=
          div_le_div_of_nonneg_right (szegoAmplitude_frozen_le hr α x j k ht) (by positivity)
        _ = U α/(2*β*J) + L*(t+I α)/J := by
          dsimp [L]
          field_simp
        _ ≤ _ := by
          gcongr
          exact le_max_right _ _
    have herr : K₀ / (((j+k : ℕ) : ℝ)+1)^2 ≤ K/J^2 :=
      (div_le_div_of_nonneg_left hK₀.le (by positivity)
        (pow_le_pow_left₀ hJ.le hJle 2)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hCoeff : 1 + ‖phaseAmplitude r (szegoDirections α (j+k) x)‖^2 /
        (2*β*((((j+k : ℕ) : ℝ))+1)) + K₀ / (((j+k : ℕ) : ℝ)+1)^2 ≤ A α + b*I α := by
      dsimp [A, b]
      linarith only [hdiag, herr, show K*(t+I α)/J = K*t/J + K/J*I α by ring]
    change _ ≤ A α*F α + b*(F α*I α)
    exact (mul_le_mul_of_nonneg_right hCoeff hF).trans_eq (by ring)
  have htower := condExp_condExp_of_le (μ := P) (f := fun α => szegoJointPower α (j+k+1) r x)
    (verblunskyPast_mono (Nat.le_add_right j k)) (verblunskyPast_le (j+k))
  have hMono := condExp_mono (m := m) integrable_condExp (hAint.add (hIint.smul b)) hStep'
  have hadd := condExp_add hAint (hIint.smul b) m
  have hPull := condExp_mul_of_stronglyMeasurable_left (show StronglyMeasurable[m] A from
    hAM.stronglyMeasurable) hAint (integrable_szegoJointPower β hβ (j+k) hr x)
  have hsmul := condExp_smul (μ := P) b (F*I) m
  filter_upwards [htower, hMono, hadd, hPull, hsmul] with α htower hMono hadd hPull hsmul
  change P[(fun α => szegoJointPower α (j+k+1) r x) | m] α ≤ _
  rw [← htower]
  refine hMono.trans ?_
  rw [hadd]
  change P[A*F | m] α + P[b • (F*I) | m] α ≤ _
  rw [hPull, hsmul]
  exact le_rfl

/-- Conditional short-block estimate before the geometric sum and the choice
of fluctuation threshold. Its exponent is the bound preceding (3.3). -/
theorem exists_condExp_szego_frozen_block (hCMN : VerblunskyImaginaryMGF) {p : ℕ}
    (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (j l : ℕ), 0 < l → l ≤ j → ∀ (x : Fin p → ℝ) (t : ℝ), 0 < t →
      let P := verblunskySequence β hβ
      let J := (j : ℝ)+1
      P[(fun α => szegoJointPower α (j+l) r x) | verblunskyPast j] ≤ᵐ[P] fun α =>
        Real.exp ((∑ k ∈ Finset.range l, ‖phaseAmplitude r (frozenDirections α x j k)‖^2)/(2*β*J) +
          K * ((l : ℝ)/J*(t + Real.exp (-(t^2*β*(j : ℝ)/(16*(l : ℝ))))) + (l : ℝ)/J^2)) *
          szegoJointPower α j r x := by
  obtain ⟨K, hK, hstep⟩ := exists_condExp_frozen_step β hβ r hr
  obtain ⟨B, hB, htail⟩ := exists_condExp_szego_bad_le hCMN β hβ r hr
  let C := K*(1+B)
  have hC : 0 < C := by dsimp [C]; positivity
  have hKC : K ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hK.le hB.le]
  have hBC : K*B ≤ C := by dsimp [C]; linarith only [hK]
  refine ⟨C, hC, fun j l hl hlj x t ht => ?_⟩
  let P := verblunskySequence β hβ
  let m := verblunskyPast j
  let J := (j : ℝ)+1
  let e := Real.exp (-(t^2*β*(j : ℝ)/(16*(l : ℝ))))
  let Q (k : ℕ) (α : ℕ → ℂ) := ‖phaseAmplitude r (frozenDirections α x j k)‖^2/(2*β*J)
  let a (k : ℕ) (α : ℕ → ℂ) := 1 + Q k α + K*t/J + K/J^2
  let b := K*B*e/J
  let d (k : ℕ) (α : ℕ → ℂ) := Q k α + C*(t+e)/J + C/J^2
  let F (n : ℕ) (α : ℕ → ℂ) := szegoJointPower α (j+n) r x
  let H (n : ℕ) := P[F n | m]
  have hJ : 0 < J := by dsimp [J]; positivity
  have hj : 0 < j := hl.trans_le hlj
  have he : 0 < e := Real.exp_pos _
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA (k : ℕ) (α : ℕ → ℂ) : 0 ≤ a k α := by dsimp [a,Q]; positivity
  have hD (k : ℕ) (α : ℕ → ℂ) : 0 ≤ d k α := by dsimp [d,Q]; positivity
  have hCoeff (k : ℕ) (α : ℕ → ℂ) : a k α + b ≤ (1 + d k α) := by
    have hJM := div_le_div_of_nonneg_right hKC (sq_nonneg J)
    have htM := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKC ht.le) hJ.le
    have hbM := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBC he.le) hJ.le
    dsimp [a, b, d]
    linarith only [hJM, htM, hbM, show C*(t+e)/J = C*t/J + C*e/J by ring]
  have hRec (k : ℕ) (hk : k < l) : H (k+1) ≤ᵐ[P] fun α => a k α * H k α + b * F 0 α := by
    have htE : Real.exp (-(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1))) ≤ e := by
      apply Real.exp_le_exp.mpr
      have hh : (k : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
      have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ t^2*β*(j : ℝ))
        (show 0 < 16*((k : ℝ)+1) by positivity) (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 16))
      change -(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1)) ≤ -(t^2*β*(j : ℝ)/(16*(l : ℝ)))
      rw [neg_mul, neg_mul, neg_div]
      exact neg_le_neg h
    have hbTa := htail j k hj (hk.le.trans hlj) x t ht
    filter_upwards [hstep j k x t ht.le, hbTa] with α hS hTa
    refine hS.trans ?_
    apply add_le_add le_rfl
    have hF0 : 0 ≤ F 0 α := szegoJointPower_nonneg ..
    calc
      _ ≤ (K/J) * (B * Real.exp (-(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1))) * F 0 α) :=
        mul_le_mul_of_nonneg_left hTa (div_nonneg hK.le hJ.le)
      _ ≤ (K/J)*(B*e*F 0 α) := by gcongr
      _ = _ := by dsimp [b]; ring
  have hStart : H 0 = F 0 := by
    have hMeas : StronglyMeasurable[m] (F 0) := (measurable_szegoJointPower_past j r x).stronglyMeasurable
    exact condExp_of_stronglyMeasurable (verblunskyPast_le j) hMeas
      (integrable_szegoJointPower β hβ j hr x)
  have hAll (k : ℕ) (hk : k ≤ l) : H k ≤ᵐ[P] fun α =>
      Real.exp (∑ i ∈ Finset.range k, d i α) * F 0 α := by
    induction k with
    | zero => rw [hStart]; exact ae_of_all _ fun α => by simp
    | succ k ih =>
      have hlt : k < l := hk
      filter_upwards [ih hlt.le, hRec k hlt] with α hI hR
      let s := ∑ i ∈ Finset.range k, d i α
      have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hD i α
      have hs1 : 1 ≤ Real.exp s := Real.one_le_exp_iff.mpr hs
      have hF0 : 0 ≤ F 0 α := szegoJointPower_nonneg ..
      have hExp : 1 + d k α ≤ Real.exp (d k α) := by
        rw [add_comm 1]
        exact Real.add_one_le_exp _
      calc
        _ ≤ a k α * H k α + b * F 0 α := hR
        _ ≤ a k α * (Real.exp s * F 0 α) + b * (Real.exp s * F 0 α) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hI (hA k α))
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hF0 hs1) hb
        _ = (a k α + b) * (Real.exp s * F 0 α) := by ring
        _ ≤ Real.exp (d k α) * (Real.exp s * F 0 α) := mul_le_mul_of_nonneg_right
          ((hCoeff k α).trans hExp) (by positivity)
        _ = _ := by
          dsimp only [s]
          rw [Finset.sum_range_succ, Real.exp_add (∑ i ∈ Finset.range k, d i α) (d k α)]
          ring
  filter_upwards [hAll l le_rfl] with α hα
  change H l α ≤ _
  refine hα.trans_eq ?_
  change Real.exp (∑ i ∈ Finset.range l, d i α) * F 0 α =
    Real.exp ((∑ i ∈ Finset.range l, ‖phaseAmplitude r (frozenDirections α x j i)‖^2)/(2*β*J) +
      C*((l : ℝ)/J*(t+e)+(l : ℝ)/J^2)) * F 0 α
  congr 2
  simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Q, ← Finset.sum_div]
  ring

/-- The conditional estimate of Proposition 3.2, with the paper's three
exponent terms and the circular separation cutoff. -/
theorem proposition3_2_of_coefficientMGF (hCMN : VerblunskyImaginaryMGF) {p : ℕ}
    (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j l : ℕ), l ≤ j → ∀ (x : Fin p → ℝ) (d : ℝ),
      IsMinimumArcSeparation x d →
      let P := verblunskySequence β hβ
      P[(fun α => szegoJointPower α (j+l) r x) | verblunskyPast j] ≤ᵐ[P] fun α =>
        Real.exp ((l : ℝ) / ((j : ℝ) + 1) * szegoMomentGrowthExponent β r +
          C / ((j : ℝ) + 1) * truncatedReciprocal l d +
          C * ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
            (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1))))) *
          szegoJointPower α j r x := by
  obtain ⟨K, hK, hBlock⟩ := exists_condExp_szego_frozen_block hCMN β hβ r hr
  obtain ⟨C, hC, hGeom⟩ := exists_szegoBlock_exponent_bound hβ r hK.le
  refine ⟨C, hC, fun j l hl x d hd => ?_⟩
  dsimp only
  by_cases hl0 : l = 0
  · subst l
    rw [Nat.add_zero]
    have hMeas : StronglyMeasurable[verblunskyPast j] (fun α => szegoJointPower α j r x) :=
      (measurable_szegoJointPower_past j r x).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (verblunskyPast_le j) hMeas
      (integrable_szegoJointPower β hβ j hr x)]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, truncatedReciprocal,
      mul_zero, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0), Real.exp_zero, one_mul]
    exact ae_of_all _ fun _ => le_rfl
  have hlp : 0 < l := Nat.pos_of_ne_zero hl0
  obtain ⟨t, ht, hthreshold⟩ := hGeom j l hlp hl
  filter_upwards [hBlock j l hlp hl x t ht] with α hα
  refine hα.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (szegoJointPower_nonneg ..))
  exact hthreshold x d hd (fun i => szegoPhase α (x i) j)

/-- The unconditional expectation consequence of Proposition 3.2 consumed by
Propositions 3.3–3.5. -/
theorem szegoMomentBlockEstimate32_of_coefficientMGF (hCMN : VerblunskyImaginaryMGF)
    (β : ℝ) (hβ : 0 < β) : SzegoMomentBlockEstimate32 (verblunskySequence β hβ) id β := by
  intro p r _ hr
  obtain ⟨K, hK, hBlock⟩ := proposition3_2_of_coefficientMGF hCMN β hβ r hr
  refine ⟨K, hK, fun j l _ hl x d hd => ?_⟩
  let P := verblunskySequence β hβ
  let f (α : ℕ → ℂ) := szegoJointPower α (j+l) r x
  let g (α : ℕ → ℂ) := szegoJointPower α j r x
  let C := Real.exp ((l : ℝ) / ((j : ℝ) + 1) * szegoMomentGrowthExponent β r +
          K / ((j : ℝ) + 1) * truncatedReciprocal l d +
          K * ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
            (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1)))))
  change (∫ α, f α ∂P) ≤ C * (∫ α, g α ∂P)
  rw [← integral_condExp (verblunskyPast_le j), ← integral_const_mul]
  exact integral_mono_ae integrable_condExp ((integrable_szegoJointPower β hβ j hr x).const_mul C)
    (hBlock j l hl x d hd)

/-- The full Section 3 route to Theorem 2.11. The named external inputs are
Killip–Nenciu's joint law, the two CMN coefficient moments, and Lemma 2.6. -/
theorem theorem2_11_of_section3_inputs (hKN : KillipNenciuFiniteEvaluations)
    (hImag : VerblunskyImaginaryMGF) (hReal : VerblunskyRealMoment) (hOnePoint : lemma2_6) :
    theorem2_11 := by
  apply theorem2_11_of_circularEstimate_and_lemma2_6 _ hOnePoint
  apply circularEstimate_of_szegoSharpMoment hKN
  intro β hβ
  have hα : ∀ᵐ α ∂verblunskySequence β hβ, ∀ i, ‖α i‖ ≤ 1 := by
    filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
    exact fun i => (hα i).le
  exact szegoSharpMomentEstimate_of_seed_blockEstimate32 measurable_id hα hβ
    (szegoMomentSeed_of_coefficientMoment hReal β hβ) (szegoMomentBlockEstimate32_of_coefficientMGF hImag β hβ)

end SineBetaMom

end
