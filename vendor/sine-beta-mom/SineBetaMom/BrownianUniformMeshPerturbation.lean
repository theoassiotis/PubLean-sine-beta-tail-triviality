module

public import SineBetaMom.BrownianUniformMeshConvergence
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

private theorem sum_cube_le_of_nonneg {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ I, f j ^ 3) ≤ (1 + ∑ j ∈ I, f j ^ 2) * (∑ j ∈ I, f j ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hLocal : f j ≤ 1 + (f j)^2 := by
    nlinarith only [sq_nonneg (f j-1/2)]
  have hSum : (f j)^2 ≤ ∑ k ∈ I, (f k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (f k)) hj
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hLocal.trans (add_le_add_right hSum 1)) (sq_nonneg _)

private theorem sum_added_cube_le {ι : Type*} (I : Finset ι) (f g : ι → ℝ)
    (hF : ∀ j ∈ I, 0 ≤ f j) (hG : ∀ j ∈ I, 0 ≤ g j) :
    (∑ j ∈ I, (f j+g j)^3) ≤ 4*((∑ j ∈ I, f j^3)+(∑ j ∈ I, g j^3)) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  nlinarith [mul_nonneg (add_nonneg (hF j hj) (hG j hj)) (sq_nonneg (f j-g j))]

/-- Brownian increments on the uniform grid may be perturbed by a square-sum
small horizontal error and a deterministic vertical drift of order the mesh width.
The cubic Taylor envelope and the bilinear quadratic perturbation error still
have vanishing total mass in probability. -/
theorem tendstoInMeasure_brownianUniformMesh_perturbation {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) (c : ℝ) (e : ℕ → ℕ → P.Sample → ℝ)
    (hEM : ∀ n j, Measurable (e n j))
    (hE : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (e n j ω)^2)
      atTop (fun _ => 0)) :
    let τ := phaseEulerUniformGrid a b
    let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
    let S (n j : ℕ) (ω : P.Sample) := |(Z n j ω).1| + |(Z n j ω).2|
    let D (n j : ℕ) (ω : P.Sample) := |e n j ω|+|c| * ((b-a)/(n : ℝ))
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (S n j ω+D n j ω)^3)
      atTop (fun _ => 0) ∧
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      (2*S n j ω+D n j ω)*D n j ω) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  intro τ Z S D
  let S₂ (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (S n j ω)^2
  let D₂ (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (D n j ω)^2
  let Z₂ (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, ((Z n j ω).1^2+(Z n j ω).2^2)
  let E₂ (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (e n j ω)^2
  have hZ (n j : ℕ) : Measurable (Z n j) := (hP.1 _).sub (hP.1 _)
  have hDm (n j : ℕ) : Measurable (D n j) :=
    (continuous_abs.measurable.comp (hEM n j)).add measurable_const
  have hZ₂m (n : ℕ) : AEMeasurable (Z₂ n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ =>
      ((hZ n j).fst.pow_const 2).add ((hZ n j).snd.pow_const 2)).aemeasurable
  have hE₂m (n : ℕ) : AEMeasurable (E₂ n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => (hEM n j).pow_const 2).aemeasurable
  have hD₂m (n : ℕ) : AEMeasurable (D₂ n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => (hDm n j).pow_const 2).aemeasurable
  have hWidth (n : ℕ) : 0 ≤ (b-a)/(n : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hDn (n j : ℕ) (ω : P.Sample) : 0 ≤ D n j ω :=
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hWidth n))
  have hSn (n j : ℕ) (ω : P.Sample) : 0 ≤ S n j ω :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hD₂ (n : ℕ) (ω : P.Sample) : 0 ≤ D₂ n ω :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₂_bound (n : ℕ) (ω : P.Sample) : S₂ n ω ≤ 2*Z₂ n ω := by
    unfold S₂ Z₂
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    unfold S
    nlinarith only [sq_nonneg (|(Z n j ω).1|-|(Z n j ω).2|),
      sq_abs (Z n j ω).1, sq_abs (Z n j ω).2]
  let r (n : ℕ) : ℝ := (|c| * (b-a))^2 / (n : ℝ)
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  have hrP : TendstoInMeasure P.law (fun n (_ : P.Sample) => r n) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => hr)
  have hD₂dom : TendstoInMeasure P.law (fun n ω => 2*(E₂ n ω+r n)) atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real_pair hE₂m
      (fun _ => measurable_const.aemeasurable) hE hrP
      (φ := fun p => 2*(p.1+p.2)) (by fun_prop)
    simpa only [add_zero, mul_zero] using ht
  have hD₂L : TendstoInMeasure P.law D₂ atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_eventually_le hD₂dom
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Eventually.of_forall
    intro ω
    have hrn : (n : ℝ) * (|c| * ((b-a)/(n : ℝ)))^2 = r n := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp only [r]
      field_simp
    rw [abs_of_nonneg (hD₂ n ω), abs_of_nonneg (by dsimp [E₂,r]; positivity)]
    unfold D₂ E₂
    calc
      _ ≤ ∑ j ∈ Finset.range n, 2 * ((e n j ω)^2 + (|c| * ((b-a)/(n : ℝ)))^2) := by
        apply Finset.sum_le_sum
        intro j _
        unfold D
        nlinarith only [sq_nonneg (|e n j ω|-|c| * ((b-a)/(n : ℝ))), sq_abs (e n j ω)]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrn]
  have hZ₂L : TendstoInMeasure P.law Z₂ atTop (fun _ => 2*(b-a)) :=
    tendstoInMeasure_brownianUniformMesh_energy hP hab
  have hCross : TendstoInMeasure P.law
      (fun n ω => 2*(Real.sqrt (2*Z₂ n ω) * Real.sqrt (D₂ n ω)) + D₂ n ω)
      atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real_pair hZ₂m hD₂m hZ₂L hD₂L
      (φ := fun p => 2*(Real.sqrt (2*p.1) * Real.sqrt p.2)+p.2) (by fun_prop)
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using ht
  have hD₃dom : TendstoInMeasure P.law (fun n ω => (1+D₂ n ω)*D₂ n ω)
      atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real hD₂m hD₂L
      (g := fun v => (1+v)*v) (by fun_prop)
    simpa only [mul_zero] using ht
  have hD₃ : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, (D n j ω)^3)
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_of_abs_eventually_le hD₃dom
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro ω
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (hDn n j ω) 3),
      abs_of_nonneg (by positivity : 0 ≤ (1+D₂ n ω)*D₂ n ω)]
    exact sum_cube_le_of_nonneg _ _
  let C (n : ℕ) (ω : P.Sample) : ℝ := ∑ j ∈ Finset.range n, ‖Z n j ω‖^3
  have hCm (n : ℕ) : AEMeasurable (C n) P.law :=
    (Finset.measurable_fun_sum _ fun j _ => (hZ n j).norm.pow_const 3).aemeasurable
  have hCL : TendstoInMeasure P.law C atTop (fun _ => 0) :=
    tendstoInMeasure_brownianNoise_uniform_cube hP hab
  have hDom : TendstoInMeasure P.law
      (fun n ω => 4*(8*C n ω+∑ j ∈ Finset.range n, (D n j ω)^3))
      atTop (fun _ => 0) := by
    have ht := tendstoInMeasure_map_continuous_real_pair hCm
      (fun n => (Finset.measurable_fun_sum _ fun j _ => (hDm n j).pow_const 3).aemeasurable)
      hCL hD₃ (φ := fun p => 4*(8*p.1+p.2)) (by fun_prop)
    simpa only [mul_zero,add_zero] using ht
  constructor
  · apply tendstoInMeasure_zero_of_abs_eventually_le hDom
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro ω
    have hRight : 0 ≤ 4*(8*C n ω+∑ j ∈ Finset.range n, (D n j ω)^3) := by
      have h₁ : 0 ≤ C n ω := Finset.sum_nonneg fun _ _ => by positivity
      have h₂ : 0 ≤ ∑ j ∈ Finset.range n, (D n j ω)^3 :=
        Finset.sum_nonneg fun j _ => pow_nonneg (hDn n j ω) _
      positivity
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      pow_nonneg (add_nonneg (hSn n j ω) (hDn n j ω)) 3), abs_of_nonneg hRight]
    refine (sum_added_cube_le _ _ _ (fun j _ => hSn n j ω)
      (fun j _ => hDn n j ω)).trans ?_
    apply mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
    unfold C
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hBound : S n j ω ≤ 2*‖Z n j ω‖ := by
      unfold S
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      _ ≤ (2*‖Z n j ω‖)^3 := pow_le_pow_left₀ (hSn n j ω) hBound _
      _ = _ := by ring
  · apply tendstoInMeasure_zero_of_abs_eventually_le hCross
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro ω
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (by
      have := hSn n j ω
      have := hDn n j ω
      positivity) (hDn n j ω)),
      abs_of_nonneg (by have := hD₂ n ω; positivity)]
    simp only [add_mul, mul_assoc, ← pow_two, Finset.sum_add_distrib, ← Finset.mul_sum]
    change 2 * (∑ j ∈ Finset.range n, S n j ω * D n j ω) + D₂ n ω ≤ _
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Real.sum_mul_le_sqrt_mul_sqrt _ (fun j => S n j ω) (fun j => D n j ω)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hS₂_bound n ω)) (Real.sqrt_nonneg _))

end SineBetaMom

end
