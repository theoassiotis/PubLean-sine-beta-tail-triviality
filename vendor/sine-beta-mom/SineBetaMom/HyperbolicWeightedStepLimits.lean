module

public import SineBetaMom.HyperbolicWeightedStepFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SineBetaMom

private theorem tendstoInMeasure_finite_sum_affine {Ω J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset J)
    {f : J → ℕ → Ω → ℝ} {g A B : J → Ω → ℝ}
    (hM : ∀ j ∈ s, ∀ n, AEStronglyMeasurable (f j n) μ)
    (hA : ∀ j ∈ s, AEStronglyMeasurable (A j) μ)
    (hB : ∀ j ∈ s, AEStronglyMeasurable (B j) μ)
    (hC : ∀ j ∈ s, TendstoInMeasure μ (f j) atTop (g j)) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ s, A j ω * (f j n ω - B j ω))
      atTop (fun ω => ∑ j ∈ s, A j ω * (g j ω - B j ω)) := by
  classical
  have hExtract (ss : Finset J) (hCs : ∀ j ∈ ss, TendstoInMeasure μ (f j) atTop (g j))
      (ns : ℕ → ℕ) (hns : StrictMono ns) :
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ᵐ ω ∂μ, ∀ j ∈ ss, Tendsto (fun n => f j (ns (k n)) ω) atTop (𝓝 (g j ω)) := by
    induction ss using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,Eventually.of_forall (by simp)⟩
    | @insert j t hj ih =>
      obtain ⟨k,hk,hK⟩ := ih (fun i hi => hCs i (Finset.mem_insert_of_mem hi))
      obtain ⟨ℓ,hℓ,hL⟩ :=
        ((hCs j (Finset.mem_insert_self _ _)).comp (hns.comp hk).tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨k ∘ ℓ,hk.comp hℓ,?_⟩
      filter_upwards [hK,hL] with ω hω hjω i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hjω
      · exact (hω i hit).comp hℓ.tendsto_atTop
  have hF (n : ℕ) : AEStronglyMeasurable (fun ω => ∑ j ∈ s, A j ω * (f j n ω-B j ω)) μ :=
    s.aestronglyMeasurable_fun_sum fun j hj => (hA j hj).mul ((hM j hj n).sub (hB j hj))
  apply (exists_seq_tendstoInMeasure_atTop_iff hF).mpr
  intro ns hns
  obtain ⟨k,hk,hK⟩ := hExtract s hC ns hns
  refine ⟨k,hk,?_⟩
  filter_upwards [hK] with ω hω
  exact tendsto_finsetSum _ fun j hj => ((hω j hj).sub_const (B j ω)).const_mul (A j ω)

private theorem lintegral_sq_le_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ) (hlim : TendstoInMeasure μ f atTop g)
    (hB : ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal ((f n ω)^2) ∂μ) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal ((g ω)^2) ∂μ) ≤ C := by
  obtain ⟨k,hk,hK⟩ := hlim.exists_seq_tendsto_ae
  have hSq : ∀ᵐ ω ∂μ, liminf (fun n => ENNReal.ofReal ((f (k n) ω)^2)) atTop =
      ENNReal.ofReal ((g ω)^2) :=
    hK.mono fun _ h => ((ENNReal.continuous_ofReal.tendsto _).comp (h.pow 2)).liminf_eq
  calc
    _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal ((f (k n) ω)^2)) atTop ∂μ :=
      lintegral_congr_ae (hSq.mono fun _ h => h.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal ((f (k n) ω)^2) ∂μ) atTop :=
      lintegral_liminf_le' fun n => ((hf (k n)).pow_const 2).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' (hk.tendsto_atTop.eventually hB).frequently

theorem aemeasurable_hyperbolicWeightedStepError
    {P : PhaseModel} {c a b : ℝ} (hNoise : IsBrownianNoise P) (hab : a ≤ b)
    {J : ℝ → ℝ → P.Sample → ℝ} (hJ : HyperbolicNormalizedLeftLimit P c J) :
    AEMeasurable (hyperbolicWeightedStepError P J a b) P.law := by
  obtain ⟨K,_,hK⟩ := exists_hyperbolicNormalizedLeftLimit_past_version hJ
  have hm : Measurable (K a b) := ((hK a b hab).1).mono (noisePast_le_space hNoise b) le_rfl
  have hn : Measurable (fun ω => (noiseIncrement P a b ω).1) :=
    ((hNoise.1 b).sub (hNoise.1 a)).fst
  exact ((hm.sub hn).aemeasurable).congr (((hK a b hab).2).mono fun _ h => by simp [hyperbolicWeightedStepError,h])

/-- Mean-square control for the predictable linear sum of normalized
horizontal errors, on an arbitrary finite row of nonoverlapping intervals. -/
theorem lintegral_hyperbolicWeightedStepError_weighted_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hc : NonoverlappingTimeCells Finset.univ a b) {c T R : ℝ}
    (hT : ∀ j, b j-a j ≤ T) (hR : 0 ≤ R)
    {J : ℝ → ℝ → P.Sample → ℝ} (hJ : HyperbolicNormalizedLeftLimit P c J)
    {F : ι → P.Sample → ℝ}
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (a j)) _ (F j))
    (hFb : ∀ j ω, |F j ω| ≤ R) :
    (∫⁻ ω, ENNReal.ofReal ((∑ j, F j ω * hyperbolicWeightedStepError P J (a j) (b j) ω)^2) ∂P.law) ≤
      ENNReal.ofReal (R^2 * hyperbolicRelativeWeightMomentBound c T * ∑ j, (b j-a j)^2) := by
  let S (m : ℕ) (ω : P.Sample) := ∑ j, F j ω *
    (hyperbolicNormalizedLeftSum P c (a j) (b j) m ω - (noiseIncrement P (a j) (b j) ω).1)
  have ha (j : ι) := hc.1 j (Finset.mem_univ j)
  have hFm (j : ι) : Measurable (F j) := (hF j).mono (noisePast_le_space hNoise (a j)) le_rfl
  have hSm (j : ι) (m : ℕ) : Measurable (hyperbolicNormalizedLeftSum P c (a j) (b j) m) :=
    (measurable_hyperbolicNormalizedLeftSum_past P c (ha j) le_rfl m).mono
      (noisePast_le_space hNoise (b j)) le_rfl
  have hNm (j : ι) : Measurable (fun ω => (noiseIncrement P (a j) (b j) ω).1) :=
    ((hNoise.1 (b j)).sub (hNoise.1 (a j))).fst
  have hM (m : ℕ) : Measurable (S m) :=
    Finset.measurable_sum _ fun j _ => (hFm j).mul ((hSm j m).sub (hNm j))
  have hLim : TendstoInMeasure P.law S atTop
      (fun ω => ∑ j, F j ω * hyperbolicWeightedStepError P J (a j) (b j) ω) :=
    tendstoInMeasure_finite_sum_affine Finset.univ (fun j _ m => (hSm j m).aestronglyMeasurable)
      (fun j _ => (hFm j).aestronglyMeasurable) (fun j _ => (hNm j).aestronglyMeasurable)
      (fun j _ => hJ (a j) (b j) (ha j))
  apply lintegral_sq_le_of_tendstoInMeasure (fun m => (hM m).aemeasurable) hLim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have h := hyperbolicWeightedStep_fineRow_memLp_and_sq_le hNoise hc (c := c) hT hR hF hFb hm
  change MemLp (S m) 2 P.law ∧ _ at h
  rw [← ofReal_integral_eq_lintegral_ofReal h.1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h.2

/-- The exact single-error estimate, with no assumption on the
measurability of the selected probability-limit version. -/
theorem lintegral_hyperbolicWeightedStepError_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {a b c T : ℝ} (hab : a ≤ b) (hT : b-a ≤ T)
    {J : ℝ → ℝ → P.Sample → ℝ} (hJ : HyperbolicNormalizedLeftLimit P c J) :
    (∫⁻ ω, ENNReal.ofReal ((hyperbolicWeightedStepError P J a b ω)^2) ∂P.law) ≤
      ENNReal.ofReal (hyperbolicRelativeWeightMomentBound c T * (b-a)^2) := by
  have hc : NonoverlappingTimeCells (Finset.univ : Finset Unit) (fun _ => a) (fun _ => b) := by
    refine ⟨fun _ _ => hab,?_⟩
    intro i _ j _ h
    exact False.elim (h (Subsingleton.elim _ _))
  simpa using lintegral_hyperbolicWeightedStepError_weighted_sq_le hNoise hc (fun _ => hT)
    (R := 1) zero_le_one hJ (F := fun _ _ => 1) (fun _ => measurable_const) (by simp)

end SineBetaMom

end
