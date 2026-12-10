module

public import CollisionNoncollision.ProperTransitionCDF

/-! Proper representatives for the semigroup outputs of every Borel indicator. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem ae_properFormTransitionRealKernel_apply {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ((properFormTransitionRealKernel hcl ht θ) A).toReal =
      formSemigroup μ t (configurationIndicator μ ((measurable_embeddingReal Configuration) hA)) θ := by
  filter_upwards [properFormTransitionRealKernel_ae_eq hcl ht, ae_formTransitionRealKernel_apply hcl t hA]
    with θ he ha
  exact (congrArg (fun ν : Measure ℝ => (ν A).toReal) he).trans ha

theorem quasiContinuous_properFormTransitionRealKernel_apply {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {A : Set ℝ} (hA : MeasurableSet A) :
    QuasiContinuous μ (fun θ => ((properFormTransitionRealKernel hcl ht θ) A).toReal) := by
  let e := embeddingReal Configuration
  let he : Measurable e := measurable_embeddingReal Configuration
  let K := properFormTransitionRealKernel hcl ht
  let G (B : Set ℝ) (θ : Configuration) := (K θ B).toReal
  let P (B : Set ℝ) (_ : MeasurableSet B) := QuasiContinuous μ (G B)
  have hBorel : (inferInstance : MeasurableSpace ℝ) = .generateFrom (⋃ q : ℚ, {Iic (q : ℝ)}) :=
    Real.borel_eq_generateFrom_Iic_rat
  change QuasiContinuous μ (G A)
  refine MeasurableSpace.induction_on_inter (C := P) hBorel Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_ A hA
  · have h0 : G ∅ = fun _ => 0 := by funext θ; simp [G]
    show QuasiContinuous μ (G ∅)
    rw [h0]
    exact quasiContinuous_const μ 0
  · intro B hB
    obtain ⟨q, hq⟩ := mem_iUnion.mp hB
    rw [mem_singleton_iff] at hq
    subst B
    show QuasiContinuous μ (G (Iic (q : ℝ)))
    refine QuasiContinuous.congr_quasiEverywhere hcl (properTransitionCDF_quasiContinuous hcl ht q)
      ((quasiEverywhere_isRatStieltjesPoint_properTransitionCDF hcl ht).mono ?_)
    intro θ hθ
    have h0 : 0 ≤ properTransitionCDF hcl ht θ q := hθ.mono.le_of_tendsto hθ.tendsto_atBot_zero q
    change properTransitionCDF hcl ht θ q = ((properFormTransitionRealKernel hcl ht θ) (Iic (q : ℝ))).toReal
    rw [properFormTransitionRealKernel, realTransitionKernelOfCDF_Iic _ hθ, ENNReal.toReal_ofReal h0]
  · intro B hB hQC
    have heq : G Bᶜ = (fun _ => (1 : ℝ)) - G B := by
      funext θ
      change (K θ Bᶜ).toReal = 1 - (K θ B).toReal
      rw [measure_compl hB (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    show QuasiContinuous μ (G Bᶜ)
    rw [heq]
    exact (quasiContinuous_const μ 1).sub hcl hQC
  · intro B hd hB hQC
    let U (n : ℕ) := accumulate B n
    have hU (n : ℕ) : MeasurableSet (U n) := by
      induction n with
      | zero => simpa only [U, accumulate_zero_nat] using hB 0
      | succ n ih =>
        rw [show U (n + 1) = U n ∪ B (n + 1) from accumulate_succ B n]
        exact ih.union (hB (n + 1))
    have hqU (n : ℕ) : QuasiContinuous μ (G (U n)) := by
      induction n with
      | zero => rw [show U 0 = B 0 from accumulate_zero_nat B]; exact hQC 0
      | succ n ih =>
        have hD : Disjoint (U n) (B (n + 1)) := by
          apply Set.disjoint_left.mpr
          intro x hx hy
          obtain ⟨j, hj, hJ⟩ := mem_accumulate.mp hx
          exact (Set.disjoint_left.mp (hd (Nat.ne_of_lt (Nat.lt_succ_of_le hj)))) hJ hy
        have hsum : G (U (n + 1)) = G (U n) + G (B (n + 1)) := by
          funext θ
          change (K θ (U (n + 1))).toReal = (K θ (U n)).toReal + (K θ (B (n + 1))).toReal
          rw [show U (n + 1) = U n ∪ B (n + 1) from accumulate_succ B n,
            measure_union hD (hB _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [hsum]
        exact ih.add hcl (hQC (n + 1))
    let V := ⋃ n, B n
    have hV : MeasurableSet V := .iUnion hB
    have hUn : (⋃ n, e ⁻¹' U n) = e ⁻¹' V := by rw [← preimage_iUnion, iUnion_accumulate]
    have hlim := tendsto_configurationIndicator_iUnion μ (fun n => he (hU n))
      (fun i j hij => preimage_mono (monotone_accumulate hij))
    rw [configurationIndicator_congr μ hUn (.iUnion (fun n => he (hU n))) (he hV)] at hlim
    let f := configurationIndicator μ (he hV)
    let g := formSemigroupBorelVersion hcl ht f
    have hg := formSemigroupBorelVersion_spec hcl ht f
    obtain ⟨ns, hns, hsub⟩ := exists_strictMono_qe_formSemigroup_version_tendsto hcl ht hlim
      (g := fun n => G (U n)) (g' := g)
      (fun n => ae_properFormTransitionRealKernel_apply hcl ht (hU n)) hg.2.1 hqU hg.2.2
    refine hg.2.2.congr_quasiEverywhere hcl (hsub.mono ?_)
    intro θ hθ
    have hm := (ENNReal.tendsto_toReal (measure_ne_top (K θ) V)).comp
      (tendsto_measure_iUnion_accumulate (μ := K θ) (s := B))
    exact tendsto_nhds_unique hθ (hm.comp hns.tendsto_atTop)

def properFormTransitionKernel {μ : Law} (hcl : Closable μ) (t : ℝ≥0) : Kernel Configuration Configuration :=
  if ht : 0 < t then (properFormTransitionRealKernel hcl ht).map configurationOfReal else Kernel.id

instance {μ : Law} (hcl : Closable μ) (t : ℝ≥0) : IsMarkovKernel (properFormTransitionKernel hcl t) where
  isProbabilityMeasure θ := by
    by_cases ht : 0 < t
    · rw [properFormTransitionKernel, dite_eq_left ht, Kernel.map_apply _ measurable_configurationOfReal]
      exact (Measure.isProbabilityMeasure_map_iff measurable_configurationOfReal.aemeasurable).mpr inferInstance
    · rw [properFormTransitionKernel, dite_eq_right ht]
      infer_instance

theorem properFormTransitionKernel_zero {μ : Law} (hcl : Closable μ) :
    properFormTransitionKernel hcl 0 = Kernel.id := by
  rw [properFormTransitionKernel, dite_eq_right (lt_irrefl _)]

theorem properFormTransitionKernel_ae_eq {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    (properFormTransitionKernel hcl t : Configuration → Measure Configuration) =ᵐ[(μ : Measure Configuration)]
      (formTransitionKernel μ t : Configuration → Measure Configuration) := by
  filter_upwards [properFormTransitionRealKernel_ae_eq hcl ht] with θ hθ
  rw [properFormTransitionKernel, dite_eq_left ht, formTransitionKernel,
    Kernel.map_apply _ measurable_configurationOfReal, Kernel.map_apply _ measurable_configurationOfReal, hθ]

theorem quasiContinuous_properFormTransitionKernel_apply {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {A : Set Configuration} (hA : MeasurableSet A) :
    QuasiContinuous μ (fun θ => ((properFormTransitionKernel hcl t θ) A).toReal) := by
  have he : (fun θ => (properFormTransitionKernel hcl t θ A).toReal) =
      fun θ => (properFormTransitionRealKernel hcl ht θ (configurationOfReal ⁻¹' A)).toReal := by
    funext θ
    rw [properFormTransitionKernel, dite_eq_left ht, Kernel.map_apply' _ measurable_configurationOfReal _ hA]
  rw [he]
  exact quasiContinuous_properFormTransitionRealKernel_apply hcl ht (measurable_configurationOfReal hA)

end

end CollisionNoncollision

end
