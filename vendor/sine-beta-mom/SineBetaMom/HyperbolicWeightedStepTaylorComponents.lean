module

public import SineBetaMom.HyperbolicWeightedStepTaylorEnvelope
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

/-- A finite collection of square-small component arrays controls the
squared norm of an array they dominate by a common pathwise bound. -/
theorem tendstoInMeasure_sum_norm_sq_of_ae_component_bound
    {Ω E J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Fintype J]
    (V : ℕ → ℕ → Ω → E) (A : J → ℕ → ℕ → Ω → ℝ)
    (hV : ∀ n j, AEMeasurable (V n j) μ) (hA : ∀ i n j, AEMeasurable (A i n j) μ)
    (hSq : ∀ i, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, (A i n j ω)^2)
      atTop (fun _ => 0))
    (hBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n →
      ‖V n j ω‖ ≤ C*(∑ i, |A i n j ω|)) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, ‖V n j ω‖^2) atTop (fun _ => 0) := by
  classical
  let Q (i : J) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, (A i n j ω)^2
  let S (n : ℕ) (ω : Ω) := ∑ i, Q i n ω
  have hQm (i : J) (n : ℕ) : AEMeasurable (Q i n) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => (hA i n j).pow_const 2
  have hSm (n : ℕ) : AEMeasurable (S n) μ := Finset.aemeasurable_fun_sum _ fun i _ => hQm i n
  have hSL (s : Finset J) : TendstoInMeasure μ (fun n ω => ∑ i ∈ s, Q i n ω) atTop (fun _ => 0) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp [hε.not_ge]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact tendstoInMeasure_zero_add_real (hSq i) ih
  apply tendstoInMeasure_zero_of_ae_mul_majorant
    (fun n => Finset.aemeasurable_fun_sum _ fun j _ => (hV n j).norm.pow_const 2) hSm (hSL Finset.univ)
  filter_upwards [hBound] with ω hω
  obtain ⟨C,hC,hB⟩ := hω
  refine ⟨C^2*(Fintype.card J : ℝ),fun n => ?_⟩
  have hP : 0 ≤ ∑ j ∈ Finset.range n, ‖V n j ω‖^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS : 0 ≤ S n ω :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [abs_of_nonneg hP,abs_of_nonneg hS]
  calc
    _ ≤ ∑ j ∈ Finset.range n, (C^2*(Fintype.card J : ℝ))*(∑ i, (A i n j ω)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hCS : (∑ i, |A i n j ω|)^2 ≤ (Fintype.card J : ℝ)*(∑ i, (A i n j ω)^2) := by
        simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) (fun i => |A i n j ω|)
      refine (pow_le_pow_left₀ (norm_nonneg _) (hB n j (Finset.mem_range.mp hj)) 2).trans ?_
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg C)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

/-- Vanishing total absolute mass implies vanishing sum of squares. -/
theorem tendstoInMeasure_sum_sq_of_sum_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : ℕ → ℕ → Ω → ℝ) (hf : ∀ n j, AEMeasurable (f n j) μ)
    (h : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, |f n j ω|) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, (f n j ω)^2) atTop (fun _ => 0) := by
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, |f n j ω|
  have hQ (n : ℕ) : AEMeasurable (Q n) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => continuous_abs.measurable.comp_aemeasurable (hf n j)
  have hL : TendstoInMeasure μ (fun n ω => (Q n ω)^2) atTop (fun _ => 0) := by
    have hQlim : TendstoInMeasure μ Q atTop (fun _ => 0) := h
    have hP := tendstoInMeasure_map_continuous_real hQ hQlim
      (g := fun x : ℝ => x^2) (continuous_id.pow 2)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hP
  apply tendstoInMeasure_zero_of_abs_eventually_le hL
  apply Eventually.of_forall
  intro n
  apply Eventually.of_forall
  intro ω
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (f n j ω)),abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.range n) (f := fun j => |f n j ω|) (fun j _ => abs_nonneg _))

/-- The total squared deterministic grid width vanishes in probability. -/
theorem tendstoInMeasure_sum_uniformWidth_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (a b : ℝ) :
    TendstoInMeasure μ (fun n (_ : Ω) => ∑ _j ∈ Finset.range n, ((b-a)/(n:ℝ))^2)
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
  apply Eventually.of_forall
  intro ω
  have hL : Tendsto (fun n : ℕ => (b-a)^2/(n:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  apply hL.congr
  intro n
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [Nat.cast_ne_zero.mpr hn]

end SineBetaMom

end
