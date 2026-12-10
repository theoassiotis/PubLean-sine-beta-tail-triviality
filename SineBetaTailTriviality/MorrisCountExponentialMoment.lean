module

public import SineBetaTailTriviality.CountExponentialMoment
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem one_add_pow_eq_tsum_descFactorial (d : ℝ≥0∞) (n : ℕ) :
    (1 + d)^n = ∑' m : ℕ, (d^m / (m.factorial : ℝ≥0∞)) * n.descFactorial m := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_eq_mul_inv,
      mul_assoc (d ^ m), ← mul_assoc ((↑m.factorial : ℝ≥0∞)⁻¹),
      ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero m)) (by simp), one_mul]
  · intro m hm
    have hnm : n < m := by simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hm
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnm, Nat.cast_zero, mul_zero]

/-- An exponential bound in the order of the falling factorial moments
gives a finite exponential moment at every finite base at least one. -/
theorem lintegral_one_add_pow_le_exp_of_descFactorial_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : Ω → ℕ} (hN : Measurable N)
    {A d : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hMoment : ∀ m : ℕ, (∫⁻ ω, (N ω).descFactorial m ∂μ) ≤ ENNReal.ofReal (A^m)) :
    (∫⁻ ω, (1 + ENNReal.ofReal d)^N ω ∂μ) ≤ ENNReal.ofReal (Real.exp (d*A)) := by
  let F (m : ℕ) (ω : Ω) : ℝ≥0∞ := (N ω).descFactorial m
  have hF (m : ℕ) : Measurable (F m) := (measurable_of_countable (fun n : ℕ => (n.descFactorial m : ℝ≥0∞))).comp hN
  simp_rw [one_add_pow_eq_tsum_descFactorial (ENNReal.ofReal d)]
  change (∫⁻ ω, ∑' m : ℕ, (ENNReal.ofReal d ^ m / ↑m.factorial) * F m ω ∂μ) ≤ _
  rw [lintegral_tsum (f := fun m ω => (ENNReal.ofReal d ^ m / ↑m.factorial) * F m ω)
    (fun m => (measurable_const.mul (hF m)).aemeasurable)]
  calc
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((d*A)^m / (m.factorial : ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      change (∫⁻ ω, _ * F m ω ∂μ) ≤ _
      rw [lintegral_const_mul _ (hF m)]
      refine (mul_le_mul_of_nonneg_left (hMoment m) bot_le).trans_eq ?_
      rw [mul_pow, mul_div_right_comm,
        ENNReal.ofReal_mul (show 0 ≤ d^m / (m.factorial : ℝ) by positivity),
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hd,
        ENNReal.ofReal_natCast]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (Real.summable_pow_div_factorial _)]
      congr 1
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (d*A)).tsum_eq

/-- Counts on adjacent intervals add, with the middle endpoint assigned to
the left interval. -/
private theorem count_Ioc_split (γ : Configuration) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    γ.count (Ioc a c) = γ.count (Ioc a b) + γ.count (Ioc b c) := by
  have hUnion := measure_union (μ := γ.measure) (Ioc_disjoint_Ioc_of_le (a := a) le_rfl)
    (measurableSet_Ioc (a := b) (b := c))
  rw [Ioc_union_Ioc_eq_Ioc hab hbc,
    γ.measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc a c),
    γ.measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc a b),
    γ.measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc b c)] at hUnion
  exact_mod_cast hUnion

                                                                        
                                                                           
theorem localCountExponentialMoment_of_short_Ioc {P : PointProcess}
    {δ : ℝ} (hδ : 0 < δ)
    (hSmall : ∀ a b : ℝ, a < b → b-a ≤ δ → ∀ B : ℝ≥0∞, 1 ≤ B → B < ⊤ →
      (∫⁻ γ, B ^ γ.count (Ioc a b) ∂(P : Measure Configuration)) < ⊤) :
    LocalCountExponentialMoment P := by
  have hAny (n : ℕ) : ∀ a b : ℝ, a < b → b-a ≤ (2 : ℝ)^n * δ →
      ∀ B : ℝ≥0∞, 1 ≤ B → B < ⊤ →
      (∫⁻ γ, B ^ γ.count (Ioc a b) ∂(P : Measure Configuration)) < ⊤ := by
    induction n with
    | zero => simpa using hSmall
    | succ n ih =>
      intro a b hab hLen B hB hTop
      let c := (a+b)/2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hLeft : c-a ≤ (2 : ℝ)^n * δ := by
        rw [pow_succ] at hLen
        dsimp [c]
        linarith
      have hRight : b-c ≤ (2 : ℝ)^n * δ := by
        rw [pow_succ] at hLen
        dsimp [c]
        linarith
      have hSq : 1 ≤ B^2 := one_le_pow₀ hB
      have hSqTop : B^2 < ⊤ := by finiteness
      have hl := ih a c hac hLeft _ hSq hSqTop
      have hr := ih c b hcb hRight _ hSq hSqTop
      have hMeas : Measurable (fun γ : Configuration => (B^2)^γ.count (Ioc a c)) :=
        (measurable_of_countable _).comp (Configuration.measurable_count measurableSet_Ioc)
      refine (lintegral_mono
        (g := fun γ => (B^2)^γ.count (Ioc a c) + (B^2)^γ.count (Ioc c b))
        (fun γ => ?_)).trans_lt ?_
      · rw [count_Ioc_split γ hac.le hcb.le, pow_add]
        let x := B^γ.count (Ioc a c)
        let y := B^γ.count (Ioc c b)
        change x*y ≤ (B^2)^γ.count (Ioc a c) + (B^2)^γ.count (Ioc c b)
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2, Nat.mul_comm 2, pow_mul, pow_mul]
        change x*y ≤ x^2 + y^2
        rcases le_total x y with h | h
        · exact (mul_le_mul_of_nonneg_right h bot_le).trans (by simpa only [← pow_two] using (le_add_self (a := y^2) (b := x^2)))
        · exact (mul_le_mul_of_nonneg_left h bot_le).trans (by simpa only [← pow_two] using (le_self_add (a := x^2) (b := y^2)))
      · rw [lintegral_add_left hMeas]
        exact ENNReal.add_lt_top.mpr ⟨hl, hr⟩
  intro W
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp W.bounded
  let R := max 1 C + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left (1 : ℝ) C]
  have hSub : W.carrier ⊆ Ioc (-R) R := by
    intro x hx
    have hx' : |x| < R := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hC x hx)
      (by dsimp [R]; linarith [le_max_right (1 : ℝ) C])
    exact ⟨(abs_lt.mp hx').1, (abs_lt.mp hx').2.le⟩
  obtain ⟨n, hn⟩ := (pow_unbounded_of_one_lt ((2 * R)/δ) (show (1 : ℝ) < 2 by norm_num))
  have hLen : R - (-R) ≤ (2 : ℝ)^n * δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    linarith
  refine (lintegral_mono (fun γ => ?_)).trans_lt
    (hAny n (-R) R (by linarith) hLen 4 (by norm_num) (by finiteness))
  apply pow_le_pow_right₀ (by norm_num : 1 ≤ (4 : ℝ≥0∞))
  have hCount : (γ.count W.carrier : ℝ≥0∞) ≤ γ.count (Ioc (-R) R) := by
    rw [← γ.measure_eq_count W.measurable W.bounded,
      ← γ.measure_eq_count measurableSet_Ioc (Metric.isBounded_Ioc _ _)]
    exact measure_mono hSub
  exact_mod_cast hCount

/-- A geometric bound in the factorial order on short intervals suffices
for the local count moment required by the correlation proof. -/
theorem localCountExponentialMoment_of_short_Ioc_descFactorial {P : PointProcess}
    {δ : ℝ} (hδ : 0 < δ)
    (hMoment : ∀ a b : ℝ, a < b → b-a ≤ δ → ∃ A : ℝ, 0 ≤ A ∧
      ∀ m : ℕ, (∫⁻ γ, (γ.count (Ioc a b)).descFactorial m ∂(P : Measure Configuration)) ≤
        ENNReal.ofReal (A^m)) :
    LocalCountExponentialMoment P := by
  apply localCountExponentialMoment_of_short_Ioc hδ
  intro a b hab hLen B hB hBtop
  obtain ⟨A, hA, h⟩ := hMoment a b hab hLen
  have hDtoReal : 1 ≤ B.toReal := by
    simpa using ENNReal.toReal_mono hBtop.ne hB
  let d := B.toReal - 1
  have hd : 0 ≤ d := sub_nonneg.mpr hDtoReal
  have hBase : 1 + ENNReal.ofReal d = B := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hd,
      show 1+d=B.toReal by dsimp [d]; ring, ENNReal.ofReal_toReal hBtop.ne]
  rw [← hBase]
  exact (lintegral_one_add_pow_le_exp_of_descFactorial_moments (P : Measure Configuration)
    (Configuration.measurable_count measurableSet_Ioc) hA hd h).trans_lt ENNReal.ofReal_lt_top

end SineBetaTailTriviality

end
