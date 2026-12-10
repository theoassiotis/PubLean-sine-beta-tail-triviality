module

public import SineBetaMom.SzegoStepGrowth
public import SineBetaMom.PrueferFluctuation
public import SineBetaMom.ConditionalCauchySchwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

noncomputable def phaseBadIndicator {p : ℕ} (α : ℕ → ℂ) (x : Fin p → ℝ)
    (j k : ℕ) (t : ℝ) : ℝ :=
  if ∃ i, t ≤ |prueferFluctuation α (x i) j k| then 1 else 0

theorem phaseBadIndicator_nonneg {p : ℕ} (α : ℕ → ℂ) (x : Fin p → ℝ)
    (j k : ℕ) (t : ℝ) : 0 ≤ phaseBadIndicator α x j k t := by
  unfold phaseBadIndicator
  split <;> norm_num

theorem phaseBadIndicator_le_one {p : ℕ} (α : ℕ → ℂ) (x : Fin p → ℝ)
    (j k : ℕ) (t : ℝ) : phaseBadIndicator α x j k t ≤ 1 := by
  unfold phaseBadIndicator
  split <;> norm_num

private theorem measurable_fluctuation {p : ℕ} (x : Fin p → ℝ) (j k : ℕ) (i : Fin p) :
    Measurable (fun α => prueferFluctuation α (x i) j k) :=
  (measurable_prueferFluctuation_past (x i) j k).mono (verblunskyPast_le _) le_rfl

private theorem measurable_phaseBadIndex {p : ℕ} (x : Fin p → ℝ) (j k : ℕ) (i : Fin p) (t : ℝ) :
    Measurable (fun α => if t ≤ |prueferFluctuation α (x i) j k| then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (by have := measurable_fluctuation x j k i; fun_prop))
    measurable_const measurable_const

theorem measurable_phaseBadIndicator {p : ℕ} (x : Fin p → ℝ) (j k : ℕ) (t : ℝ) :
    Measurable (fun α => phaseBadIndicator α x j k t) := by
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {α : ℕ → ℂ | ∃ i, t ≤ |prueferFluctuation α (x i) j k|}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    (by have := measurable_fluctuation x j k i; fun_prop)

theorem integrable_phaseBadIndicator {P : Measure (ℕ → ℂ)} [IsFiniteMeasure P]
    {p : ℕ} (x : Fin p → ℝ) (j k : ℕ) (t : ℝ) :
    Integrable (fun α => phaseBadIndicator α x j k t) P := by
  refine Integrable.of_bound (measurable_phaseBadIndicator x j k t).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun α => by
    rw [Real.norm_of_nonneg (phaseBadIndicator_nonneg ..)]
    exact phaseBadIndicator_le_one ..

private theorem fluctuation_chernoff_exponent_le {β : ℝ} (hβ : 0 < β) {j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) (t : ℝ) :
    -(t^2)*β / (8 * Real.log (1 + β * (k : ℝ) / (1 + β * (j : ℝ)))) ≤
      -(t^2)*β*(j : ℝ) / (8 * ((k : ℝ)+1)) := by
  let L := Real.log (1 + β * (k : ℝ) / (1 + β * (j : ℝ)))
  have hJ : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hL : 0 < L := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hb : L ≤ ((k : ℝ)+1) / (j : ℝ) := by
    calc
      _ ≤ β*(k : ℝ)/(1+β*(j : ℝ)) := by
        dsimp [L]
        linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + β * (k : ℝ) / (1 + β * (j : ℝ)) by positivity)]
      _ ≤ β*(k : ℝ)/(β*(j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hβ hJ) (le_add_of_nonneg_left zero_le_one)
      _ = (k : ℝ)/(j : ℝ) := mul_div_mul_left _ _ hβ.ne'
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hJ.le
  have hD : t^2*β/(8*(((k : ℝ)+1)/(j : ℝ))) ≤ t^2*β/(8*L) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hb (by norm_num))
  calc
    _ = -(t^2*β/(8*L)) := by ring
    _ ≤ -(t^2*β/(8*(((k : ℝ)+1)/(j : ℝ)))) := neg_le_neg hD
    _ = _ := by field_simp

/-- The union-bound version of Proposition 3.1 used on a short block. -/
theorem condExp_phaseBadIndicator_le (hCMN : VerblunskyImaginaryMGF) (β : ℝ) (hβ : 0 < β)
    {p : ℕ} (x : Fin p → ℝ) (j k : ℕ) (hj : 0 < j) (t : ℝ) (ht : 0 < t) :
    let P := verblunskySequence β hβ
    P[(fun α => phaseBadIndicator α x j k t) | verblunskyPast j] ≤ᵐ[P] fun _ =>
      (2*(p : ℝ)) * Real.exp (-(t^2)*β*(j : ℝ)/(8*((k : ℝ)+1))) := by
  let P := verblunskySequence β hβ
  let m := verblunskyPast j
  by_cases hk : k = 0
  · subst k
    have h0 : (fun α => phaseBadIndicator α x j 0 t) = (0 : (ℕ → ℂ) → ℝ) := by
      funext α
      simp [phaseBadIndicator, ht.not_ge]
    change P[(fun α => phaseBadIndicator α x j 0 t) | m] ≤ᵐ[P] _
    rw [h0, condExp_zero]
    exact ae_of_all _ (fun _ => by positivity)
  let I (i : Fin p) (α : ℕ → ℂ) := if t ≤ |prueferFluctuation α (x i) j k| then (1 : ℝ) else 0
  let a := 2 * Real.exp (-(t^2)*β*(j : ℝ)/(8*((k : ℝ)+1)))
  have hi (i : Fin p) : Integrable (I i) P := by
    refine Integrable.of_bound (measurable_phaseBadIndex x j k i t).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun α => by dsimp [I]; split <;> norm_num
  have hA : (fun α => phaseBadIndicator α x j k t) ≤ᵐ[P] (∑ i, I i) := by
    refine ae_of_all _ fun α => ?_
    change phaseBadIndicator α x j k t ≤ (∑ i, I i) α
    rw [Finset.sum_apply]
    unfold phaseBadIndicator
    split
    · rename_i he
      obtain ⟨i, hE⟩ := he
      have hI : I i α = 1 := by simp [I, hE]
      simpa only [hI] using Finset.single_le_sum (s := Finset.univ) (f := fun i => I i α)
        (fun k _ => by dsimp [I]; split <;> norm_num) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun i _ => by dsimp [I]; split <;> norm_num
  have hall (i : Fin p) : P[I i | m] ≤ᵐ[P] fun _ => a := by
    have h := proposition3_1_of_coefficientMGF hCMN β hβ j k (x i) t ht
    exact h.trans (ae_of_all _ fun _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (fluctuation_chernoff_exponent_le hβ hj (Nat.pos_of_ne_zero hk) t)) two_pos.le)
  have h1 := condExp_mono (m := m) (integrable_phaseBadIndicator x j k t)
    (integrable_finsetSum' _ fun i _ => hi i) hA
  have h2 := condExp_finsetSum (fun i (_ : i ∈ Finset.univ) => hi i) m
  filter_upwards [h1, h2, ae_all_iff.mpr hall] with α h1 h2 ha
  rw [h2] at h1
  refine h1.trans ?_
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ _ : Fin p, a := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by simp [a]; ring

/-- The weighted exceptional-event bound in §3.2. The square root of the
conditional tail comes from conditional Cauchy–Schwarz. -/
theorem exists_condExp_szego_bad_le (hCMN : VerblunskyImaginaryMGF) {p : ℕ}
    (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ B : ℝ, 0 < B ∧ ∀ (j k : ℕ), 0 < j → k ≤ j → ∀ (x : Fin p → ℝ) (t : ℝ), 0 < t →
      let P := verblunskySequence β hβ
      P[(fun α => szegoJointPower α (j+k) r x * phaseBadIndicator α x j k t) | verblunskyPast j]
        ≤ᵐ[P] fun α =>
          B * Real.exp (-(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1))) * szegoJointPower α j r x := by
  obtain ⟨D, hD, hcoarse⟩ := exists_condExp_szego_coarse β hβ (fun i => 2*r i)
    (fun i => mul_nonneg zero_le_two (hr i))
  let B := max 1 (Real.sqrt D * Real.sqrt (2*(p : ℝ)))
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), fun j k hj hk x t ht => ?_⟩
  let P := verblunskySequence β hβ
  let m := verblunskyPast j
  let f (α : ℕ → ℂ) := szegoJointPower α (j+k) r x
  let g (α : ℕ → ℂ) := phaseBadIndicator α x j k t
  let F (α : ℕ → ℂ) := szegoJointPower α j r x
  let E := Real.exp (-(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1)))
  have hf : Integrable f P := integrable_szegoJointPower β hβ (j+k) hr x
  have hg := integrable_phaseBadIndicator (P := P) x j k t
  have hgM : @Measurable (ℕ → ℂ) ℝ MeasurableSpace.pi _ g :=
    measurable_phaseBadIndicator x j k t
  have hfg : Integrable (f*g) P := by
    refine hf.mono' (hf.aestronglyMeasurable.mul hgM.aestronglyMeasurable) ?_
    refine ae_of_all _ (fun α => ?_)
    change ‖f α * g α‖ ≤ f α
    have hfn : 0 ≤ f α := szegoJointPower_nonneg ..
    have hgn : 0 ≤ g α := phaseBadIndicator_nonneg ..
    rw [norm_mul, Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
    exact mul_le_of_le_one_right hfn (phaseBadIndicator_le_one ..)
  have hf2 : (fun α => (f α)^2) = fun α => szegoJointPower α (j+k) (fun i => 2*r i) x :=
    funext fun α => szegoJointPower_double α (j+k) r x
  have hg2 : (fun α => (g α)^2) = g := by
    funext α
    dsimp [g, phaseBadIndicator]
    split <;> norm_num
  have hfi2 : Integrable (fun α => (f α)^2) P :=
    hf2 ▸ integrable_szegoJointPower β hβ (j+k) (fun i => mul_nonneg zero_le_two (hr i)) x
  have hgi2 : Integrable (fun α => (g α)^2) P := by rw [hg2]; exact hg
  have hCS := @condExp_mul_le_sqrt_sq (ℕ → ℂ) MeasurableSpace.pi P m f g hfi2 hgi2 hfg
  rw [hf2, hg2] at hCS
  have htail := condExp_phaseBadIndicator_le hCMN β hβ x j k hj t ht
  have hE : Real.exp (-(t^2)*β*(j : ℝ)/(8*((k : ℝ)+1))) = E^2 := by
    let e := -(t^2)*β*(j : ℝ)/(16*((k : ℝ)+1))
    change _ = (Real.exp e)^2
    rw [pow_two (Real.exp e), ← Real.exp_add]
    congr 1
    dsimp [e]
    field_simp; ring
  filter_upwards [hCS, hcoarse j k hk x, htail] with α hCS hCo hTa
  have hFn : 0 ≤ F α := szegoJointPower_nonneg ..
  have hCo' : P[(fun α => szegoJointPower α (j+k) (fun i => 2*r i) x) | m] α ≤ D * (F α)^2 := by
    dsimp only [F]
    rw [szegoJointPower_double]
    exact hCo
  change P[g | m] α ≤ _ at hTa
  rw [hE] at hTa
  change P[f*g | m] α ≤ B * E * F α
  refine hCS.trans ?_
  calc
    _ ≤ Real.sqrt (D * (F α)^2) * Real.sqrt ((2*(p : ℝ))*E^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hCo') (Real.sqrt_le_sqrt hTa) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt D * Real.sqrt (2*(p : ℝ))) * E * F α := by
      rw [Real.sqrt_mul hD.le, Real.sqrt_mul (show (0 : ℝ) ≤ 2*(p : ℝ) by positivity),
        Real.sqrt_sq hFn, Real.sqrt_sq (Real.exp_pos _).le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le) hFn

end SineBetaMom

end
