module

public import CollisionNoncollision.TransitionCDF
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Configuration-valued transition kernels representing the form semigroup
on every measurable indicator. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem ae_formTransitionRealKernel_apply {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((formTransitionRealKernel μ t θ) A).toReal =
        formSemigroup μ t (configurationIndicator μ ((measurable_embeddingReal Configuration) hA)) θ := by
  let e := embeddingReal Configuration
  let he : Measurable e := measurable_embeddingReal Configuration
  let K := formTransitionRealKernel μ t
  let T := formSemigroup μ t
  let P (B : Set ℝ) (hB : MeasurableSet B) :=
    ∀ᵐ θ ∂(μ : Measure Configuration), (K θ B).toReal = T (configurationIndicator μ (he hB)) θ
  have hBorel : (inferInstance : MeasurableSpace ℝ) = .generateFrom (⋃ q : ℚ, {Iic (q : ℝ)}) :=
    Real.borel_eq_generateFrom_Iic_rat
  change P A hA
  refine MeasurableSpace.induction_on_inter (C := P) hBorel Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_ A hA
  · have he0 : configurationIndicator μ (he (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))) = 0 :=
      configurationIndicator_empty μ
    change ∀ᵐ θ ∂(μ : Measure Configuration), (K θ ∅).toReal =
      T (configurationIndicator μ (he MeasurableSet.empty)) θ
    rw [he0, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (μ : Measure Configuration)] with θ hθ
    rw [measure_empty, ENNReal.toReal_zero]
    exact hθ.symm
  · intro B hB
    obtain ⟨q, hq⟩ := mem_iUnion.mp hB
    rw [mem_singleton_iff] at hq
    subst B
    exact ae_formTransitionRealKernel_Iic hcl t q
  · intro B hB hPB
    have heq : T (configurationIndicator μ (he hB.compl)) =
        constantL2 μ 1 - T (configurationIndicator μ (he hB)) := by
      change T (configurationIndicator μ (he hB).compl) = _
      rw [configurationIndicator_compl, map_sub]
      rw [show T (constantL2 μ 1) = constantL2 μ 1 from formSemigroup_constant μ t 1]
    have hC := (memLp_const (μ := (μ : Measure Configuration)) (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp
    filter_upwards [hPB, Lp.coeFn_sub (constantL2 μ 1) (T (configurationIndicator μ (he hB))), hC]
      with θ hθ hs hOne
    rw [heq, hs, Pi.sub_apply]
    change (constantL2 μ 1) θ = 1 at hOne
    rw [hOne, ← hθ, measure_compl hB (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  · intro B hd hB hPB
    let U (n : ℕ) := accumulate B n
    have hU (n : ℕ) : MeasurableSet (U n) := by
      induction n with
      | zero => simpa only [U, accumulate_zero_nat] using hB 0
      | succ n ih =>
        rw [show U (n + 1) = U n ∪ B (n + 1) from accumulate_succ B n]
        exact ih.union (hB (n + 1))
    have ht (n : ℕ) : P (U n) (hU n) := by
      induction n with
      | zero =>
        have he0 : U 0 = B 0 := accumulate_zero_nat B
        have heI : configurationIndicator μ (he (hU 0)) = configurationIndicator μ (he (hB 0)) :=
          configurationIndicator_congr μ (congrArg (fun S => e ⁻¹' S) he0) _ _
        filter_upwards [hPB 0] with θ hθ
        rw [heI, show K θ (U 0) = K θ (B 0) from congrArg (K θ) he0]
        exact hθ
      | succ n ih =>
        have hu : U (n + 1) = U n ∪ B (n + 1) := accumulate_succ B n
        have hD : Disjoint (U n) (B (n + 1)) := by
          apply Set.disjoint_left.mpr
          intro x hx hy
          obtain ⟨j, hj, hJ⟩ := mem_accumulate.mp hx
          exact (Set.disjoint_left.mp (hd (Nat.ne_of_lt (Nat.lt_succ_of_le hj)))) hJ hy
        have heU : e ⁻¹' U (n + 1) = (e ⁻¹' U n) ∪ (e ⁻¹' B (n + 1)) := by rw [hu, preimage_union]
        have heq := (configurationIndicator_congr μ heU (he (hU (n + 1))) _).trans
          (configurationIndicator_disjoint_union μ (he (hU n)) (he (hB (n + 1))) (hD.preimage e))
        filter_upwards [ih, hPB (n + 1),
          Lp.coeFn_add (T (configurationIndicator μ (he (hU n)))) (T (configurationIndicator μ (he (hB (n + 1)))))]
          with θ hθ hθ' hs
        rw [show K θ (U (n + 1)) = K θ (U n ∪ B (n + 1)) from congrArg (K θ) hu,
          measure_union hD (hB _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          heq, map_add, hs, Pi.add_apply, hθ, hθ']
    have hUn : (⋃ n, e ⁻¹' U n) = e ⁻¹' (⋃ n, B n) := by
      rw [← preimage_iUnion, show (⋃ n, U n) = ⋃ n, B n from iUnion_accumulate]
    have hSem := ae_tendsto_formSemigroup_configurationIndicator_iUnion hcl t
      (fun n => he (hU n)) (fun i j hij => preimage_mono (monotone_accumulate hij))
    have heq := configurationIndicator_congr μ hUn (.iUnion (fun n => he (hU n))) (he (.iUnion hB))
    rw [heq] at hSem
    filter_upwards [hSem, ae_all_iff.mpr ht] with θ hθ hs
    have hM := (ENNReal.tendsto_toReal (measure_ne_top (K θ) (⋃ n, B n))).comp
      (tendsto_measure_iUnion_accumulate (μ := K θ) (s := B))
    apply tendsto_nhds_unique hM
    exact hθ.congr (fun n => (hs n).symm)

def configurationOfReal : ℝ → Configuration :=
  (measurableEmbedding_embeddingReal Configuration).invFun

theorem measurable_configurationOfReal : Measurable configurationOfReal :=
  (measurableEmbedding_embeddingReal Configuration).measurable_invFun

theorem configurationOfReal_embeddingReal (θ : Configuration) :
    configurationOfReal (embeddingReal Configuration θ) = θ :=
  (measurableEmbedding_embeddingReal Configuration).leftInverse_invFun θ

/-- A Borel transition kernel on the actual configuration carrier. -/
def formTransitionKernel (μ : Law) (t : ℝ≥0) : Kernel Configuration Configuration :=
  (formTransitionRealKernel μ t).map configurationOfReal

instance (μ : Law) (t : ℝ≥0) : IsMarkovKernel (formTransitionKernel μ t) where
  isProbabilityMeasure θ := by
    rw [formTransitionKernel, Kernel.map_apply _ measurable_configurationOfReal]
    exact (Measure.isProbabilityMeasure_map_iff measurable_configurationOfReal.aemeasurable).mpr inferInstance

theorem ae_formTransitionKernel_apply {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : Set Configuration} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((formTransitionKernel μ t θ) A).toReal = formSemigroup μ t (configurationIndicator μ hA) θ := by
  have hReal := ae_formTransitionRealKernel_apply hcl t (measurable_configurationOfReal hA)
  have he : embeddingReal Configuration ⁻¹' (configurationOfReal ⁻¹' A) = A := by
    ext θ
    simp only [mem_preimage, configurationOfReal_embeddingReal]
  rw [configurationIndicator_congr μ he _ hA] at hReal
  filter_upwards [hReal] with θ hθ
  rw [formTransitionKernel, Kernel.map_apply' _ measurable_configurationOfReal _ hA]
  exact hθ

end

end CollisionNoncollision

end
