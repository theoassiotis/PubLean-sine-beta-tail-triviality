module

public import SineBetaMom.FiniteFactorial
public import SineBetaMom.FiniteCorrelationBound
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Number of scaled labels lying in a Borel test set. -/
noncomputable def finiteLabelCount {N : ℕ} (θ : Angles N) (A : Set ℝ) : ℕ :=
  open Classical in (Finset.univ.filter (fun i : Fin N => (N : ℝ)*θ i ∈ A)).card

noncomputable def labelBoxIndicator (m : ℕ) (A : Set ℝ) (x : Angles m) : ℝ :=
  (Set.pi Set.univ (fun _ : Fin m => A)).indicator (fun _ => (1 : ℝ)) x

theorem finiteLabelCount_le {N : ℕ} (θ : Angles N) (A : Set ℝ) : finiteLabelCount θ A ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem measurable_labelBoxIndicator {A : Set ℝ} (hA : MeasurableSet A) (m : ℕ) :
    Measurable (labelBoxIndicator m A) :=
  measurable_const.indicator (MeasurableSet.pi (to_countable _) fun _ _ => hA)

theorem labelBoxIndicator_nonneg (m : ℕ) (A : Set ℝ) (x : Angles m) : 0 ≤ labelBoxIndicator m A x := by
  classical
  rw [labelBoxIndicator, Set.indicator_apply]
  split <;> norm_num

theorem labelBoxIndicator_le_one (m : ℕ) (A : Set ℝ) (x : Angles m) : labelBoxIndicator m A x ≤ 1 := by
  classical
  rw [labelBoxIndicator, Set.indicator_apply]
  split <;> norm_num

/-- The ordered factorial test on a box equals the falling factorial of the count. -/
theorem finiteFactorialSum_labelBoxIndicator {N m : ℕ} (θ : Angles N) (A : Set ℝ) :
    finiteFactorialSum θ (labelBoxIndicator m A) = ((finiteLabelCount θ A).descFactorial m : ℝ) := by
  classical
  let q : Set (Fin N) := {j | (N : ℝ)*θ j ∈ A}
  let p (e : Fin m ↪ Fin N) := ∀ i, e i ∈ q
  have hCount : Fintype.card q = finiteLabelCount θ A :=
    Fintype.card_subtype (· ∈ q)
  let e : {e : Fin m ↪ Fin N // p e} ≃ (Fin m ↪ q) := {
    toFun g := Function.Embedding.codRestrict q g.val g.property
    invFun g := ⟨g.trans (Function.Embedding.subtype (· ∈ q)), fun i => (g i).property⟩
    left_inv g := Subtype.ext (Function.Embedding.ext fun _ => rfl)
    right_inv g := Function.Embedding.ext fun _ => rfl }
  have hCard : Fintype.card {e : Fin m ↪ Fin N // p e} = (finiteLabelCount θ A).descFactorial m := by
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, hCount, Fintype.card_fin]
  unfold finiteFactorialSum
  calc
    _ = ∑ g : Fin m ↪ Fin N, if p g then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      simp [labelBoxIndicator, Set.indicator, Set.mem_pi, p, q]
    _ = (Fintype.card {g : Fin m ↪ Fin N // p g} : ℝ) := by
      rw [Fintype.card_subtype]
      norm_cast
      simp
    _ = _ := by rw [hCard]

private theorem integrable_factorialSummand_of_bound {β : ℝ} (hβ : 0 ≤ β) {N m : ℕ}
    {f : Angles m → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (e : Fin m ↪ Fin N) :
    Integrable (fun θ : Angles N => f (fun i => (N : ℝ)*θ (e i))) (circularLaw β N) := by
  let := circularLaw_isProbabilityMeasure hβ N
  have hg : Measurable (fun θ : Angles N => (fun i : Fin m => (N : ℝ)*θ (e i))) :=
    Measurable.of_eval fun i => (measurable_pi_apply (e i)).const_mul _
  exact Integrable.of_bound (hf.comp hg).aestronglyMeasurable B (ae_of_all _ fun _ => hB _)

theorem integrable_finiteFactorialSum_of_bound {β : ℝ} (hβ : 0 ≤ β) {N m : ℕ}
    {f : Angles m → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun θ : Angles N => finiteFactorialSum θ f) (circularLaw β N) :=
  integrable_finsetSum _ (fun e _ => integrable_factorialSummand_of_bound hβ hf hB e)

private theorem integrable_descFactorial_count {β : ℝ} (hβ : 0 ≤ β) (N k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Integrable (fun θ : Angles N => ((finiteLabelCount θ A).descFactorial k : ℝ)) (circularLaw β N) := by
  simp_rw [← finiteFactorialSum_labelBoxIndicator]
  exact integrable_finiteFactorialSum_of_bound hβ (measurable_labelBoxIndicator hA k) (fun _ => by
    rw [Real.norm_of_nonneg (labelBoxIndicator_nonneg ..)]
    exact labelBoxIndicator_le_one ..)

private theorem measurable_scaledDensity {β : ℝ} (hβ : 0 ≤ β) (N k : ℕ) :
    Measurable (finiteScaledCorrelation β N k) := by
  have hm : Measurable (fun x : Angles k => fun i => x i/(N : ℝ)) :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).div_const _
  exact (((measurable_finiteCorrelationPeriodic hβ N k).comp hm).const_mul _).indicator
    (MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico)

private theorem finiteScaledDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (N k : ℕ) (x : Angles k) :
    0 ≤ finiteScaledCorrelation β N k x := by
  apply Set.indicator_nonneg
  intro y _
  apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold finiteCorrelationPeriodic
  have hK : 0 ≤ correlationCombinatorialFactor N k := by unfold correlationCombinatorialFactor; positivity
  exact mul_nonneg (div_nonneg hK (circularZ_pos hβ _).le) (integral_nonneg (fun _ => circularWeight_nonneg ..))

private theorem exists_integral_descFactorial_bound (hUniform : finiteScaledCorrelationUniform)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∫ θ, ((finiteLabelCount θ (Icc (-R) R)).descFactorial k : ℝ) ∂circularLaw β N) ≤ C := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, zero_le_one, fun N => ?_⟩
    let := circularLaw_isProbabilityMeasure hβ.le N
    simp
  obtain ⟨D, hD, hbound⟩ := hUniform β k hβ (Nat.pos_of_ne_zero hk)
  let A := Icc (-R) R
  let B := Set.pi univ (fun _ : Fin k => A)
  let C := max ((k : ℝ)^k) (D * (volume : Measure (Angles k)).real B)
  have hC : 0 ≤ C := (pow_nonneg (Nat.cast_nonneg _) _).trans (le_max_left _ _)
  refine ⟨C, hC, fun N => ?_⟩
  let := circularLaw_isProbabilityMeasure hβ.le N
  by_cases hn : k < N
  · let f := labelBoxIndicator k A
    have hA : MeasurableSet A := measurableSet_Icc
    have hf : Measurable f := measurable_labelBoxIndicator hA k
    have hB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun _ _ => hA
    have hBC : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    let : IsFiniteMeasure ((volume : Measure (Angles k)).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBC.measure_lt_top⟩
    have hfi (e : Fin k ↪ Fin N) : Integrable (fun θ : Angles N => f (fun i => (N : ℝ)*θ (e i)))
        (circularLaw β N) := by
      apply integrable_factorialSummand_of_bound hβ.le hf (B := 1) _ e
      intro x
      rw [Real.norm_of_nonneg (show 0 ≤ f x from labelBoxIndicator_nonneg ..)]
      exact labelBoxIndicator_le_one ..
    simp_rw [← finiteFactorialSum_labelBoxIndicator]
    change (∫ θ, finiteFactorialSum θ f ∂circularLaw β N) ≤ C
    rw [integral_finiteFactorialSum hf hfi, finiteFactorialMeasure_eq_withDensity hβ.le
      (Nat.zero_lt_of_lt hn) hn.le, integral_withDensity_eq_integral_toReal_smul
      (measurable_scaledDensity hβ.le N k).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun x : Angles k => (ENNReal.ofReal (finiteScaledCorrelation β N k x)).toReal • f x) =
        B.indicator (finiteScaledCorrelation β N k) := by
      funext x
      rw [ENNReal.toReal_ofReal (finiteScaledDensity_nonneg hβ.le N k x)]
      change finiteScaledCorrelation β N k x • B.indicator (fun _ => (1 : ℝ)) x =
        B.indicator (finiteScaledCorrelation β N k) x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      · simp only [Set.indicator_of_notMem hx, smul_zero]
    rw [heq, integral_indicator hB]
    have hρ : Integrable (finiteScaledCorrelation β N k) ((volume : Measure (Angles k)).restrict B) := by
      refine Integrable.of_bound (measurable_scaledDensity hβ.le N k).aestronglyMeasurable D ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (finiteScaledDensity_nonneg hβ.le N k x)]
        exact hbound N hn x
    calc
      _ ≤ ∫ _ : Angles k in B, D := integral_mono hρ (integrable_const _) (hbound N hn)
      _ = D * (volume : Measure (Angles k)).real B := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := le_max_right _ _
  · have hn' : N ≤ k := Nat.le_of_not_gt hn
    have hI := integrable_descFactorial_count hβ.le N k (A := A) measurableSet_Icc
    have hbound' (θ : Angles N) : ((finiteLabelCount θ A).descFactorial k : ℝ) ≤ (k : ℝ)^k := by
      exact_mod_cast ((finiteLabelCount θ A).descFactorial_le_pow k).trans
        (Nat.pow_le_pow_left ((finiteLabelCount_le θ A).trans hn') _)
    calc
      _ ≤ ∫ _ : Angles N, (k : ℝ)^k ∂circularLaw β N := integral_mono hI (integrable_const _) hbound'
      _ = (k : ℝ)^k := by simp
      _ ≤ _ := le_max_left _ _

/-- Uniform finite count moments follow from the factorial densities and the
Stirling expansion used in the proof of Proposition 2.15. -/
theorem exists_integral_finiteLabelCount_pow_bound (hUniform : finiteScaledCorrelationUniform)
    {β : ℝ} (hβ : 0 < β) (p : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Integrable (fun θ : Angles N => (finiteLabelCount θ (Icc (-R) R) : ℝ)^p) (circularLaw β N) ∧
      (∫ θ, (finiteLabelCount θ (Icc (-R) R) : ℝ)^p ∂circularLaw β N) ≤ C := by
  choose C hCn hC using (fun k => exists_integral_descFactorial_bound hUniform hβ k R)
  let A := Icc (-R) R
  let D := ∑ j ∈ Finset.range (p+1), (Nat.stirlingSecond p j : ℝ)*C j
  refine ⟨D, Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hCn j)), fun N => ?_⟩
  have hP (θ : Angles N) : (finiteLabelCount θ A : ℝ)^p =
      ∑ j ∈ Finset.range (p+1), (Nat.stirlingSecond p j : ℝ)*((finiteLabelCount θ A).descFactorial j : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (finiteLabelCount θ A) p
  have hi (j : ℕ) : Integrable (fun θ : Angles N => (Nat.stirlingSecond p j : ℝ)*
      ((finiteLabelCount θ A).descFactorial j : ℝ)) (circularLaw β N) :=
    (integrable_descFactorial_count hβ.le N j measurableSet_Icc).const_mul _
  change Integrable (fun θ : Angles N => (finiteLabelCount θ A : ℝ)^p) (circularLaw β N) ∧
    (∫ θ, (finiteLabelCount θ A : ℝ)^p ∂circularLaw β N) ≤ D
  simp_rw [hP]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hC j N) (Nat.cast_nonneg _)

/-- The square-moment estimate for compact factorial tests in Proposition 2.15. -/
theorem exists_integral_finiteFactorialSum_sq_bound (hUniform : finiteScaledCorrelationUniform)
    {β : ℝ} (hβ : 0 < β) {m : ℕ} {f : Angles m → ℝ} (hf : Continuous f)
    {R B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, |f x| ≤ B)
    (hout : ∀ x ∉ Set.pi univ (fun _ : Fin m => Icc (-R) R), f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Integrable (fun θ : Angles N => (finiteFactorialSum θ f)^2) (circularLaw β N) ∧
      (∫ θ, (finiteFactorialSum θ f)^2 ∂circularLaw β N) ≤ C := by
  obtain ⟨D, hD, hD'⟩ := exists_integral_finiteLabelCount_pow_bound hUniform hβ (2*m) R
  refine ⟨B^2*D, mul_nonneg (sq_nonneg _) hD, fun N => ?_⟩
  let A := Icc (-R) R
  let box := Set.pi univ (fun _ : Fin m => A)
  have htest (x : Angles m) : |f x| ≤ B * labelBoxIndicator m A x := by
    change |f x| ≤ B * box.indicator (fun _ => (1 : ℝ)) x
    by_cases hx : x ∈ box
    · simpa only [Set.indicator_of_mem hx, mul_one] using hfb x
    · simp only [Set.indicator_of_notMem hx, mul_zero, hout x hx, abs_zero, le_refl]
  have hcnt (θ : Angles N) : |finiteFactorialSum θ f| ≤ B*(finiteLabelCount θ A : ℝ)^m := by
    calc
      _ ≤ ∑ e : Fin m ↪ Fin N, |f (fun i => (N : ℝ)*θ (e i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin m ↪ Fin N, B*labelBoxIndicator m A (fun i => (N : ℝ)*θ (e i)) :=
        Finset.sum_le_sum fun _ _ => htest _
      _ = B*((finiteLabelCount θ A).descFactorial m : ℝ) := by
        rw [← Finset.mul_sum, ← finiteFactorialSum_labelBoxIndicator]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow _ _) hB
  have hineq (θ : Angles N) : (finiteFactorialSum θ f)^2 ≤ B^2*(finiteLabelCount θ A : ℝ)^(2*m) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hcnt θ) 2
    rwa [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm m] at hs
  have hMajor := ((hD' N).1.const_mul (B^2))
  have hMeas : Measurable (fun θ : Angles N => (finiteFactorialSum θ f)^2) :=
    ((continuous_finiteFactorialSum hf).pow 2).measurable
  have hi : Integrable (fun θ : Angles N => (finiteFactorialSum θ f)^2) (circularLaw β N) :=
    hMajor.mono_nonneg hMeas.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hineq)
  refine ⟨hi, (integral_mono hi hMajor hineq).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hD' N).2 (sq_nonneg _)

end SineBetaMom

end
