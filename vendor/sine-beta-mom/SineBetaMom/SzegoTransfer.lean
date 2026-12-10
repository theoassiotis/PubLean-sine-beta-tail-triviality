module

public import SineBetaMom.ClosestPair
public import SineBetaMom.MultipointEndgame
public import SineBetaMom.SzegoFiltration
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SineBetaMom

noncomputable def szegoJointPower {p : ℕ} (α : ℕ → ℂ) (N : ℕ) (r x : Fin p → ℝ) : ℝ :=
  ∏ i, ‖szegoRev α N (unitPoint (x i))‖ ^ r i

noncomputable def szegoJointMoment {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (α : Ω → ℕ → ℂ) (N : ℕ) (r x : Fin p → ℝ) : ℝ :=
  ∫ ω, szegoJointPower (α ω) N r x ∂P

theorem measurable_szegoJointPower_past {p : ℕ} (N : ℕ) (r x : Fin p → ℝ) :
    @Measurable (ℕ → ℂ) ℝ (verblunskyPast N) _ (fun α => szegoJointPower α N r x) := by
  let : MeasurableSpace (ℕ → ℂ) := verblunskyPast N
  apply Finset.measurable_prod
  intro i _
  exact (measurable_szegoPair_past N (unitPoint (x i))).snd.norm.pow measurable_const

theorem integrable_szegoJointPower {p : ℕ} (β : ℝ) (hβ : 0 < β) (N : ℕ)
    {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i) (x : Fin p → ℝ) :
    Integrable (fun α => szegoJointPower α N r x) (verblunskySequence β hβ) := by
  refine Integrable.of_bound ((measurable_szegoJointPower_past N r x).mono
    (verblunskyPast_le N) le_rfl).aestronglyMeasurable (∏ i, ((2 : ℝ)^N) ^ r i) ?_
  filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
  unfold szegoJointPower
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_szegoRev_le_pow (fun j => (hα j).le) _ _) (hr i))

/-- The joint evaluation law needed from the Killip–Nenciu representation.
The circular characteristic polynomial and the paraorthogonal polynomial
are evaluated at the same finite list of circle points. -/
def KillipNenciuFiniteEvaluations : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β) (N : ℕ), 0 < N → ∀ (p : ℕ) (x : Fin p → ℝ),
    IdentDistrib (fun θ : Angles N => fun i => characteristic θ (unitPoint (x i)))
      (fun s : (ℕ → ℂ) × ℂ => fun i => paraorthogonal s.1 (N-1) s.2 (unitPoint (x i)))
      (circularLaw β N) (szegoLaw β hβ)

private theorem integrable_szegoJointPower_fst {p : ℕ} (β : ℝ) (hβ : 0 < β) (N : ℕ)
    {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i) (x : Fin p → ℝ) :
    Integrable (fun s : (ℕ → ℂ) × ℂ => szegoJointPower s.1 N r x) (szegoLaw β hβ) := by
  have h := integrable_szegoJointPower β hβ N hr x
  have hP : MeasurePreserving Prod.fst (szegoLaw β hβ) (verblunskySequence β hβ) :=
    measurePreserving_fst
  exact (hP.integrable_comp h.aestronglyMeasurable).mpr h

/-- In the terminal step, each norm costs a factor of at most two. -/
theorem circularJointMoment_le_szegoJointMoment (hKN : KillipNenciuFiniteEvaluations)
    (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) {p : ℕ}
    {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i) (x : Fin p → ℝ) :
    circularJointMoment β N r x ≤ (∏ i, (2 : ℝ)^r i) *
      szegoJointMoment (verblunskySequence β hβ) id (N-1) r x := by
  let D := ∏ i, (2 : ℝ)^r i
  let f (z : Fin p → ℂ) := ∏ i, ‖z i‖ ^ r i
  let g (s : (ℕ → ℂ) × ℂ) := f (fun i => paraorthogonal s.1 (N-1) s.2 (unitPoint (x i)))
  have hf : Measurable f := Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply i).norm.pow measurable_const
  have hID := (hKN β hβ N hN p x).comp hf
  have hle : g ≤ᵐ[szegoLaw β hβ] fun s => D * szegoJointPower s.1 (N-1) r x := by
    filter_upwards [ae_szegoLaw_terminal_norm β hβ] with s hs
    unfold g f D szegoJointPower
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    intro i _
    rw [← Real.mul_rpow two_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_paraorthogonal_le s.1 (N-1) hs (norm_unitPoint (x i))) (hr i)
  have hR := (integrable_szegoJointPower_fst β hβ (N-1) hr x).const_mul D
  have hg : Integrable g (szegoLaw β hβ) := hR.mono_nonneg hID.aemeasurable_snd.aestronglyMeasurable
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hle
  have hInt := integral_mono_ae hg hR hle
  have hFst : MeasurePreserving Prod.fst (szegoLaw β hβ) (verblunskySequence β hβ) :=
    measurePreserving_fst
  have hMap : (∫ s : (ℕ → ℂ) × ℂ, szegoJointPower s.1 (N-1) r x ∂szegoLaw β hβ) =
      szegoJointMoment (verblunskySequence β hβ) id (N-1) r x := by
    rw [szegoJointMoment, ← hFst.map_eq]
    exact (integral_map hFst.measurable.aemeasurable (f := fun α => szegoJointPower α (N-1) r x)
      (hFst.map_eq ▸ ((measurable_szegoJointPower_past (N-1) r x).mono
        (verblunskyPast_le _) le_rfl).aestronglyMeasurable)).symm
  rw [integral_const_mul, hMap] at hInt
  exact hID.integral_eq.le.trans hInt

/-- Transfer Proposition 3.5 to the circular ensemble at the same finite
angles. The terminal rank shift preserves the uniform chord cutoffs. -/
theorem circularEstimate_of_szegoSharpMoment (hKN : KillipNenciuFiniteEvaluations)
    (hSharp : ∀ (β : ℝ) (hβ : 0 < β), SzegoSharpMomentEstimate (verblunskySequence β hβ) id β) :
    CircularCharacteristicEstimate := by
  intro β hβ p r hr
  let D := ∏ i, (2 : ℝ)^r i
  let e (i j : Fin p) := r i * r j / β
  let L := pairProduct (fun i j => (2⁻¹ : ℝ) ^ e i j)
  have hL : 0 < L := pairProduct_pos (fun _ _ _ => Real.rpow_pos_of_pos (inv_pos.mpr two_pos) _)
  have hD : 0 < D := Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _)
  obtain ⟨K, hK, hbound⟩ := hSharp β hβ p r hr
  let C := D * max K L⁻¹
  have hC : 0 < C := mul_pos hD (hK.trans_le (le_max_left _ _))
  refine ⟨C, hC, fun N hN x => ?_⟩
  let a := (∑ i, (r i)^2) / (2 * β)
  let cutoff (n : ℕ) (i j : Fin p) := truncatedReciprocal n ‖unitPoint (x i) - unitPoint (x j)‖
  let E (n : ℕ) := pairProduct (fun i j => cutoff n i j ^ e i j)
  have hCutPos {n : ℕ} (hn : 0 < n) (i j : Fin p) : 0 < cutoff n i j :=
    div_pos (Nat.cast_pos.mpr hn) (zero_lt_one.trans_le (le_max_left _ _))
  have hE {n : ℕ} (hn : 0 < n) : 0 ≤ E n :=
    pairProduct_nonneg (fun i j _ => Real.rpow_nonneg (hCutPos hn i j).le _)
  have he (i j : Fin p) : 0 ≤ e i j := div_nonneg (mul_nonneg (hr i) (hr j)) hβ.le
  have hterm : circularJointMoment β N r x ≤ D *
      szegoJointMoment (verblunskySequence β hβ) id (N-1) r x :=
    circularJointMoment_le_szegoJointMoment hKN β hβ N hN hr x
  change circularJointMoment β N r x ≤ C * (N : ℝ)^a * E N
  by_cases hN' : 0 < N-1
  · have hEcompare : E (N-1) ≤ E N :=
      pairProduct_le_of_nonneg (fun i j _ => Real.rpow_nonneg (hCutPos hN' i j).le _)
        (fun i j _ => Real.rpow_le_rpow (hCutPos hN' i j).le
          (truncatedReciprocal_mono_rank hN' (Nat.sub_le N 1) _) (he _ _))
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hpow : ((N-1 : ℕ) : ℝ)^a ≤ (N : ℝ)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le ..)) ha
    have hS : szegoJointMoment (verblunskySequence β hβ) id (N-1) r x ≤
        K * ((N-1 : ℕ) : ℝ)^a * E (N-1) := hbound (N-1) hN' x
    calc
      _ ≤ D * (K * ((N-1 : ℕ) : ℝ)^a * E (N-1)) := hterm.trans
        (mul_le_mul_of_nonneg_left hS hD.le)
      _ ≤ _ := by
        have hDK : D*K ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul (mul_le_mul hDK hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC.le)
          hEcompare (hE hN') (by positivity)
  · have hN1 : N = 1 := by omega
    subst N
    have h1 : szegoJointMoment (verblunskySequence β hβ) id (1-1) r x = 1 := by
      simp [szegoJointMoment, szegoJointPower]
    have hLE : L ≤ E 1 := by
      apply pairProduct_le_of_nonneg
      · exact fun _ _ _ => Real.rpow_nonneg (by norm_num) _
      · intro i j _
        apply Real.rpow_le_rpow (by norm_num) _ (he _ _)
        have hd : ‖unitPoint (x i) - unitPoint (x j)‖ ≤ 2 := by
          simpa [one_add_one_eq_two] using norm_sub_le (unitPoint (x i)) (unitPoint (x j))
        change (2 : ℝ)⁻¹ ≤ (1 : ℕ) / max 1 ((1 : ℕ) * ‖unitPoint (x i) - unitPoint (x j)‖)
        norm_cast
        rw [one_mul, ← inv_eq_one_div]
        exact inv_anti₀ (zero_lt_one.trans_le (le_max_left _ _)) (max_le (by norm_num) hd)
    have hDC : D * L⁻¹ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le
    rw [h1, mul_one] at hterm
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    calc
      _ ≤ D := hterm
      _ = (D * L⁻¹) * L := by rw [mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
      _ ≤ _ := mul_le_mul hDC hLE hL.le hC.le

/-- Theorem 2.11 from the specific remaining inputs to Section 3 and Lemma 2.6. -/
theorem theorem2_11_of_killipNenciu_seed_growth (hKN : KillipNenciuFiniteEvaluations)
    (hSeed : ∀ (β : ℝ) (hβ : 0 < β), SzegoMomentSeed (verblunskySequence β hβ) id β)
    (hGrowth : ∀ (β : ℝ) (hβ : 0 < β), SzegoMomentGrowth (verblunskySequence β hβ) id β)
    (hOnePoint : lemma2_6) : theorem2_11 := by
  apply theorem2_11_of_circularEstimate_and_lemma2_6 _ hOnePoint
  apply circularEstimate_of_szegoSharpMoment hKN
  intro β hβ
  have hα : ∀ᵐ α ∂verblunskySequence β hβ, ∀ n, ‖α n‖ ≤ 1 := by
    filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
    exact fun j => (hα j).le
  exact szegoSharpMomentEstimate_of_seed_growth measurable_id hα hβ (hSeed β hβ) (hGrowth β hβ)

end SineBetaMom

end
