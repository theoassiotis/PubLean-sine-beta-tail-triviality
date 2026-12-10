module

public import SineBetaMom.BrownianQuadraticMeshProbability
public import SineBetaMom.BrownianCubicMesh
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

theorem tendstoInMeasure_map_continuous_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hfM : ∀ n, AEMeasurable (f n) μ) (hF : TendstoInMeasure μ f atTop F)
    {g : ℝ → ℝ} (hg : Continuous g) :
    TendstoInMeasure μ (fun n ω => g (f n ω)) atTop (fun ω => g (F ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hg.measurable.comp_aemeasurable (hfM n)).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨s, hs, h⟩ := (hF.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s, hs, ?_⟩
  filter_upwards [h] with ω hω
  exact hg.continuousAt.tendsto.comp hω

theorem tendstoInMeasure_map_continuous_real_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hfM : ∀ n, AEMeasurable (f n) μ) (hgM : ∀ n, AEMeasurable (g n) μ)
    (hF : TendstoInMeasure μ f atTop F) (hG : TendstoInMeasure μ g atTop G)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    TendstoInMeasure μ (fun n ω => φ (f n ω,g n ω)) atTop (fun ω => φ (F ω,G ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (hφ.measurable.comp_aemeasurable ((hfM n).prodMk (hgM n))).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨s, hs, h₁⟩ := (hF.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨r, hr, h₂⟩ := (hG.comp (hns.comp hs).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s ∘ r, hs.comp hr, ?_⟩
  filter_upwards [h₁,h₂] with ω h₁ω h₂ω
  exact hφ.continuousAt.tendsto.comp ((h₁ω.comp hr.tendsto_atTop).prodMk_nhds h₂ω)

/-- A deterministic small-step estimate can be used on events whose
complements have probability tending to zero. -/
theorem tendstoInMeasure_zero_of_abs_le_on_small_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F C R : ℕ → Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (hC : TendstoInMeasure μ C atTop (fun _ => 0)) (hR : TendstoInMeasure μ R atTop (fun _ => 0))
    (hBound : ∀ n, ∀ᵐ ω ∂μ, C n ω ≤ d → |F n ω| ≤ |R n ω|) :
    TendstoInMeasure μ F atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hC hR ⊢
  simp only [sub_zero,Real.norm_eq_abs] at hC hR ⊢
  intro ε hε
  have hLim := (hC d hd).add (hR ε hε)
  rw [add_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => zero_le)
  intro n
  refine (measure_mono_ae (t := {ω | d ≤ |C n ω|} ∪ {ω | ε ≤ |R n ω|}) ?_).trans
    (measure_union_le _ _)
  filter_upwards [hBound n] with ω hω hF
  by_cases hSmall : C n ω ≤ d
  · exact Or.inr (hF.trans (hω hSmall))
  · exact Or.inl ((lt_of_not_ge hSmall).le.trans (le_abs_self _))

/-- The exact two-dimensional quadratic energy on the deterministic uniform
mesh converges in probability to twice the elapsed time. -/
theorem tendstoInMeasure_brownianUniformMesh_energy {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    let τ := phaseEulerUniformGrid a b
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      ((noiseIncrement P (τ n j) (τ n (j+1)) ω).1^2 +
        (noiseIncrement P (τ n j) (τ n (j+1)) ω).2^2)) atTop (fun _ => 2*(b-a)) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  intro τ
  let F (_ : ℕ) (i : Fin 3) (_ : ℕ) (_ : P.Sample) : ℝ := if i = 1 then 0 else 1
  let Z (n j : ℕ) := noiseIncrement P (τ n j) (τ n (j+1))
  let E (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, ∑ i : Fin 3,
    F n i j ω * brownianQuadraticFeature i ((b-a)/(n : ℝ)) (Z n j ω)
  have hE : TendstoInMeasure P.law E atTop (fun _ => 0) :=
    tendstoInMeasure_brownianQuadraticMesh_uniform hP hab F (fun _ _ _ => measurable_const)
      (M := 1) (fun n i j => Eventually.of_forall fun ω => by
        by_cases hi : i = 1 <;> simp [F,hi])
  have hEM (n : ℕ) : Measurable (E n) := by
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_brownianQuadraticFeature i _).comp
        ((hP.1 _).sub (hP.1 _)))
  have hShift : TendstoInMeasure P.law (fun n ω => E n ω + 2*(b-a)) atTop
      (fun _ => 2*(b-a)) := by
    simpa only [zero_add] using tendstoInMeasure_map_continuous_real
      (fun n => (hEM n).aemeasurable) hE (g := fun x => x+2*(b-a)) (by fun_prop)
  refine hShift.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply Eventually.of_forall
  intro ω
  have hCell (j : ℕ) : (∑ i : Fin 3, F n i j ω *
      brownianQuadraticFeature i ((b-a)/(n : ℝ)) (Z n j ω)) =
      ((Z n j ω).1^2+(Z n j ω).2^2) - 2*((b-a)/(n : ℝ)) := by
    simp only [Fin.sum_univ_three]
    change 1*((Z n j ω).1^2-(b-a)/(n : ℝ)) + 0*((Z n j ω).1*(Z n j ω).2) +
      1*((Z n j ω).2^2-(b-a)/(n : ℝ)) = _
    ring
  change E n ω + 2*(b-a) = ∑ j ∈ Finset.range n, ((Z n j ω).1^2+(Z n j ω).2^2)
  simp only [E, hCell, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

end SineBetaMom

end
