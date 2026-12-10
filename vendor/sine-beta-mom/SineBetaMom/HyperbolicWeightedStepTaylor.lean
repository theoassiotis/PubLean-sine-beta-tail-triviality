module

public import SineBetaMom.HyperbolicWeightedStepTaylorEnvelope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

private theorem norm_le_norm_add_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (v w : E) : ‖v‖ ≤ ‖w‖+‖v-w‖ := by
  calc
    ‖v‖ = ‖v-w+w‖ := by rw [sub_add_cancel]
    _ ≤ ‖v-w‖+‖w‖ := norm_add_le _ _
    _ = _ := add_comm _ _

/-- Cubic Taylor mass and quadratic replacement mass for a finite array,
from a bound on its linear part and the squared residual mass. -/
theorem normTaylorErrors_finite_le {E D J : Type*}
    [SeminormedAddCommGroup E] [Norm D] (I : Finset J)
    (v w : J → E) (z : J → D) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ j ∈ I, ‖w j‖ ≤ C*‖z j‖) (hZ : ∀ j ∈ I, 0 ≤ ‖z j‖) :
    let Z₂ := ∑ j ∈ I, ‖z j‖^2
    let Z₃ := ∑ j ∈ I, ‖z j‖^3
    let D₂ := ∑ j ∈ I, ‖v j-w j‖^2
    (∑ j ∈ I, ‖v j‖^3) ≤ 4*(C^3*Z₃+(1+D₂)*D₂) ∧
    (∑ j ∈ I, (‖v j‖+‖w j‖)*‖v j-w j‖) ≤
      2*C*(Real.sqrt Z₂ * Real.sqrt D₂)+D₂ := by
  intro Z₂ Z₃ D₂
  let D (j : J) := ‖v j-w j‖
  have hD (j : J) : 0 ≤ D j := norm_nonneg _
  have hV (j : J) (hj : j ∈ I) : ‖v j‖ ≤ C*‖z j‖+D j :=
    (norm_le_norm_add_norm_sub (v j) (w j)).trans (add_le_add (hW j hj) le_rfl)
  have hCube : (∑ j ∈ I, (D j)^3) ≤ (1+D₂)*D₂ := by
    change _ ≤ (1+D₂)*(∑ j ∈ I, (D j)^2)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hLoc : D j ≤ 1+(D j)^2 := by nlinarith only [sq_nonneg (D j-1/2)]
    have hSingle : (D j)^2 ≤ D₂ := Finset.single_le_sum (fun k _ => sq_nonneg (D k)) hj
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hLoc.trans (add_le_add le_rfl hSingle)) (sq_nonneg _)
  constructor
  · calc
      _ ≤ ∑ j ∈ I, 4*(C^3*‖z j‖^3+(D j)^3) := by
        apply Finset.sum_le_sum
        intro j hj
        refine (pow_le_pow_left₀ (norm_nonneg _) (hV j hj) 3).trans ?_
        have hA := mul_nonneg hC (hZ j hj)
        have hB := hD j
        rw [← mul_pow]
        nlinarith only [mul_nonneg (add_nonneg hA hB) (sq_nonneg (C*‖z j‖-D j))]
      _ = 4*(C^3*Z₃+∑ j ∈ I, (D j)^3) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hCube) (by norm_num)
  · calc
      _ ≤ ∑ j ∈ I, (2*C*‖z j‖+D j)*D j := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_right _ (hD j)
        have h := add_le_add (hV j hj) (hW j hj)
        linarith
      _ = 2*C*(∑ j ∈ I, ‖z j‖*D j)+D₂ := by
        change _ = _ + ∑ j ∈ I, (D j)^2
        simp_rw [add_mul,mul_assoc,← pow_two,Finset.sum_add_distrib,← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt I (fun j => ‖z j‖) D) (by positivity)) le_rfl

/-- A finite pathwise envelope suffices to transfer small cubic mesh mass
and a small squared residual to the actual Taylor increment. A convergent
upper bound for the base squared mesh mass suffices for the quadratic
replacement term. -/
theorem tendstoInMeasure_normTaylorErrors_of_approx
    {Ω E D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
    (v w : ℕ → ℕ → Ω → E) (z : ℕ → ℕ → Ω → D)
    (hv : ∀ n j, AEMeasurable (v n j) μ) (hw : ∀ n j, AEMeasurable (w n j) μ)
    (hz : ∀ n j, AEMeasurable (z n j) μ)
    (hBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n → ‖w n j ω‖ ≤ C*‖z n j ω‖)
    {Q : ℕ → Ω → ℝ} {Qlim : Ω → ℝ} (hQm : ∀ n, AEMeasurable (Q n) μ)
    (hQ : TendstoInMeasure μ Q atTop Qlim)
    (hQb : ∀ n, ∀ᵐ ω ∂μ, (∑ j ∈ Finset.range n, ‖z n j ω‖^2) ≤ Q n ω)
    (hCube : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, ‖z n j ω‖^3) atTop (fun _ => 0))
    (hErr : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, ‖v n j ω-w n j ω‖^2)
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, ‖v n j ω‖^3) atTop (fun _ => 0) ∧
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n, (‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖)
      atTop (fun _ => 0) := by
  let Z₃ (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, ‖z n j ω‖^3
  let D₂ (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, ‖v n j ω-w n j ω‖^2
  let P₃ (n : ℕ) (ω : Ω) := 4*(Z₃ n ω+(1+D₂ n ω)*D₂ n ω)
  let P₂ (n : ℕ) (ω : Ω) := 2*(Real.sqrt (Q n ω)*Real.sqrt (D₂ n ω))+D₂ n ω
  have hz₃ (n : ℕ) : AEMeasurable (Z₃ n) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => (hz n j).norm.pow_const 3
  have hd₂ (n : ℕ) : AEMeasurable (D₂ n) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => ((hv n j).sub (hw n j)).norm.pow_const 2
  have hP₃c : Continuous (fun p : ℝ × ℝ => 4*(p.1+(1+p.2)*p.2)) := by fun_prop
  have hP₂c : Continuous (fun p : ℝ × ℝ => 2*(Real.sqrt p.1*Real.sqrt p.2)+p.2) := by fun_prop
  have hP₃m (n : ℕ) : AEMeasurable (P₃ n) μ :=
    hP₃c.measurable.comp_aemeasurable ((hz₃ n).prodMk (hd₂ n))
  have hP₂m (n : ℕ) : AEMeasurable (P₂ n) μ :=
    hP₂c.measurable.comp_aemeasurable ((hQm n).prodMk (hd₂ n))
  have hP₃ : TendstoInMeasure μ P₃ atTop (fun _ => 0) := by
    simpa only [mul_zero,add_zero] using
      tendstoInMeasure_map_continuous_real_pair hz₃ hd₂ hCube hErr hP₃c
  have hP₂ : TendstoInMeasure μ P₂ atTop (fun _ => 0) := by
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using
      tendstoInMeasure_map_continuous_real_pair hQm hd₂ hQ hErr hP₂c
  have hAll := ae_all_iff.mpr hQb
  constructor
  · apply tendstoInMeasure_zero_of_ae_mul_majorant
      (fun n => Finset.aemeasurable_fun_sum _ fun j _ => (hv n j).norm.pow_const 3) hP₃m hP₃
    filter_upwards [hBound] with ω hω
    obtain ⟨C,hC,hW⟩ := hω
    refine ⟨max 1 (C^3),fun n => ?_⟩
    have hZ₃ : 0 ≤ Z₃ n ω := Finset.sum_nonneg fun _ _ => by positivity
    have hD₂ : 0 ≤ D₂ n ω := Finset.sum_nonneg fun _ _ => by positivity
    have hR : 0 ≤ P₃ n ω := by unfold P₃; positivity
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (norm_nonneg (v n j ω)) 3),
      abs_of_nonneg hR]
    have h := (normTaylorErrors_finite_le (Finset.range n) (fun j => v n j ω)
      (fun j => w n j ω) (fun j => z n j ω) hC
      (fun j hj => hW n j (Finset.mem_range.mp hj)) (fun _ _ => norm_nonneg _)).1
    change _ ≤ 4*(C^3*Z₃ n ω+(1+D₂ n ω)*D₂ n ω) at h
    refine h.trans ?_
    have hm₁ : (1 : ℝ) ≤ max 1 (C^3) := le_max_left _ _
    have hm₂ : C^3 ≤ max 1 (C^3) := le_max_right _ _
    have hA := mul_le_mul_of_nonneg_right hm₂ hZ₃
    have hB := mul_le_mul_of_nonneg_right hm₁ (mul_nonneg (by positivity : 0 ≤ 1+D₂ n ω) hD₂)
    unfold P₃
    nlinarith only [hA,hB]
  · have hM (n : ℕ) : AEMeasurable
        (fun ω => ∑ j ∈ Finset.range n, (‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖) μ :=
      Finset.aemeasurable_fun_sum _ fun j _ =>
        ((hv n j).norm.add (hw n j).norm).mul (((hv n j).sub (hw n j)).norm)
    apply tendstoInMeasure_zero_of_ae_mul_majorant hM hP₂m hP₂
    filter_upwards [hBound,hAll] with ω hω hQω
    obtain ⟨C,hC,hW⟩ := hω
    refine ⟨max 1 C,fun n => ?_⟩
    have hD₂ : 0 ≤ D₂ n ω := Finset.sum_nonneg fun _ _ => by positivity
    have hR : 0 ≤ P₂ n ω := by unfold P₂; positivity
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
      (add_nonneg (norm_nonneg (v n j ω)) (norm_nonneg (w n j ω))) (norm_nonneg _)),abs_of_nonneg hR]
    have h := (normTaylorErrors_finite_le (Finset.range n) (fun j => v n j ω)
      (fun j => w n j ω) (fun j => z n j ω) hC
      (fun j hj => hW n j (Finset.mem_range.mp hj)) (fun _ _ => norm_nonneg _)).2
    let S := Real.sqrt (Q n ω)*Real.sqrt (D₂ n ω)
    have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hStep : 2*C*(Real.sqrt (∑ j ∈ Finset.range n, ‖z n j ω‖^2)*Real.sqrt (D₂ n ω)) ≤ 2*C*S :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hQω n))
        (Real.sqrt_nonneg _)) (by positivity)
    refine h.trans ((add_le_add hStep le_rfl).trans ?_)
    have hm₁ : (1 : ℝ) ≤ max 1 C := le_max_left _ _
    have hm₂ : C ≤ max 1 C := le_max_right _ _
    have hA := mul_le_mul_of_nonneg_right hm₂ hS
    have hB := mul_le_mul_of_nonneg_right hm₁ hD₂
    change 2*C*S+D₂ n ω ≤ max 1 C *(2*S+D₂ n ω)
    nlinarith only [hA,hB]

end SineBetaMom

end
