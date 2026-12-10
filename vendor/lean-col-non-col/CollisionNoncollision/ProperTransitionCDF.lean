module

public import CollisionNoncollision.TransitionAction
public import CollisionNoncollision.SemigroupEnergy
public import CollisionNoncollision.QuasiContinuousConvergence

/-! Borel quasi-continuous versions of the semigroup determine genuine
transition probabilities outside a capacity-zero set. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

def formSemigroupBorelVersion {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t)
    (f : ConfigurationL2 μ) : Configuration → ℝ :=
  (exists_borel_quasiContinuous_version hcl (closedDomain_formSemigroup μ ht f)).choose

theorem formSemigroupBorelVersion_spec {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t)
    (f : ConfigurationL2 μ) :
    Measurable (formSemigroupBorelVersion hcl ht f) ∧
    (formSemigroupBorelVersion hcl ht f =ᵐ[(μ : Measure Configuration)]
      (formSemigroup μ t f : Configuration → ℝ)) ∧
    QuasiContinuous μ (formSemigroupBorelVersion hcl ht f) := by
  have h := (exists_borel_quasiContinuous_version hcl (closedDomain_formSemigroup μ ht f)).choose_spec
  exact ⟨h.1, h.2.1.symm, h.2.2⟩

theorem exists_strictMono_qe_formSemigroup_version_tendsto {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {f : ℕ → ConfigurationL2 μ} {f' : ConfigurationL2 μ}
    (hf : Tendsto f atTop (𝓝 f')) {g : ℕ → Configuration → ℝ} {g' : Configuration → ℝ}
    (hg : ∀ n, g n =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t (f n) : Configuration → ℝ))
    (hg' : g' =ᵐ[(μ : Measure Configuration)] (formSemigroup μ t f' : Configuration → ℝ))
    (hqc : ∀ n, QuasiContinuous μ (g n)) (hqc' : QuasiContinuous μ g') :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ
      (fun θ => Tendsto (fun n => g (ns n) θ) atTop (𝓝 (g' θ))) :=
  exists_strictMono_quasiEverywhere_tendsto_of_formNormSq_tendsto_zero hcl g g'
    (fun n => (closedDomain_and_formNormSq_le_of_formSemigroup_ae_eq hcl ht (f n) (hg n)).1)
    (closedDomain_and_formNormSq_le_of_formSemigroup_ae_eq hcl ht f' hg').1 hqc hqc'
    (tendsto_formNormSq_sub_of_formSemigroup_versions hcl ht hf hg hg')

def properTransitionCDF {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t)
    (θ : Configuration) (q : ℚ) : ℝ :=
  formSemigroupBorelVersion hcl ht (configurationIndicator μ (measurableSet_coordinateHalfLine q)) θ

theorem properTransitionCDF_measurable {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    Measurable (properTransitionCDF hcl ht) :=
  measurable_pi_iff.mpr fun q => (formSemigroupBorelVersion_spec hcl ht
    (configurationIndicator μ (measurableSet_coordinateHalfLine q))).1

lemma properTransitionCDF_ae_eq {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) (q : ℚ) :
    (fun θ => properTransitionCDF hcl ht θ q) =ᵐ[(μ : Measure Configuration)]
      (fun θ => formTransitionCDF μ t θ q) :=
  (formSemigroupBorelVersion_spec hcl ht (configurationIndicator μ (measurableSet_coordinateHalfLine q))).2.1

lemma properTransitionCDF_quasiContinuous {μ : Law} (hcl : Closable μ) {t : ℝ≥0}
    (ht : 0 < t) (q : ℚ) : QuasiContinuous μ (fun θ => properTransitionCDF hcl ht θ q) :=
  (formSemigroupBorelVersion_spec hcl ht (configurationIndicator μ (measurableSet_coordinateHalfLine q))).2.2

private lemma qe_properTransitionCDF_monotone {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => Monotone (properTransitionCDF hcl ht θ)) := by
  have hOrder (q r : ℚ) (hqr : q ≤ r) :
      QuasiEverywhere μ (fun θ => properTransitionCDF hcl ht θ q ≤ properTransitionCDF hcl ht θ r) := by
    apply QuasiContinuous.quasiEverywhere_le_of_ae_le hcl
      (properTransitionCDF_quasiContinuous hcl ht q) (properTransitionCDF_quasiContinuous hcl ht r)
    filter_upwards [properTransitionCDF_ae_eq hcl ht q, properTransitionCDF_ae_eq hcl ht r,
      ae_formSemigroup_configurationIndicator_le hcl t (measurableSet_coordinateHalfLine q)
        (measurableSet_coordinateHalfLine r) (coordinateHalfLine_mono hqr)] with θ hq hr hqr
    exact hq.trans_le (hqr.trans_eq hr.symm)
  exact QuasiEverywhere.forall_countable hcl fun q =>
    QuasiEverywhere.forall_countable hcl fun r => by
      by_cases hqr : q ≤ r
      · exact (hOrder q r hqr).mono fun _ hp _ => hp
      · simp [QuasiEverywhere, hqr]

private lemma qe_properTransitionCDF_bounds {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => ∀ q, properTransitionCDF hcl ht θ q ∈ Icc 0 1) := by
  apply QuasiEverywhere.forall_countable hcl
  intro q
  have hAE : ∀ᵐ θ ∂(μ : Measure Configuration), properTransitionCDF hcl ht θ q ∈ Icc 0 1 := by
    filter_upwards [properTransitionCDF_ae_eq hcl ht q, ae_formSemigroup_configurationIndicator_mem_Icc
      hcl t (measurableSet_coordinateHalfLine q)] with θ hθ h01
    exact hθ.trans_le h01.2 |> fun h₂ => ⟨h01.1.trans_eq hθ.symm, h₂⟩
  have h₀ := QuasiContinuous.quasiEverywhere_le_of_ae_le hcl
    (quasiContinuous_const μ 0) (properTransitionCDF_quasiContinuous hcl ht q) (hAE.mono fun _ h => h.1)
  have h₁ := QuasiContinuous.quasiEverywhere_le_of_ae_le hcl
    (properTransitionCDF_quasiContinuous hcl ht q) (quasiContinuous_const μ 1) (hAE.mono fun _ h => h.2)
  exact QuasiEverywhere.and hcl h₀ h₁

private lemma exists_properTransitionCDF_subseq_top {μ : Law} (hcl : Closable μ) {t : ℝ≥0}
    (ht : 0 < t) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ
      (fun θ => Tendsto (fun n => properTransitionCDF hcl ht θ (ns n : ℚ)) atTop (𝓝 1)) := by
  let A (n : ℕ) := coordinateHalfLine (n : ℚ)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine _
  have hlim := tendsto_configurationIndicator_iUnion μ hA (coordinateHalfLine_mono.comp Nat.mono_cast)
  rw [configurationIndicator_congr μ iUnion_coordinateHalfLine_nat (.iUnion hA) .univ,
    configurationIndicator_univ] at hlim
  refine exists_strictMono_qe_formSemigroup_version_tendsto hcl ht hlim
    (g := fun n θ => properTransitionCDF hcl ht θ (n : ℚ)) (g' := fun _ => 1)
    (fun n => properTransitionCDF_ae_eq hcl ht _) ?_ (fun n => properTransitionCDF_quasiContinuous hcl ht _)
    (quasiContinuous_const μ 1)
  rw [formSemigroup_constant]
  exact (memLp_const (μ := (μ : Measure Configuration)) (p := (2 : ℝ≥0∞)) (1 : ℝ)).coeFn_toLp.symm

private lemma exists_properTransitionCDF_subseq_bot {μ : Law} (hcl : Closable μ) {t : ℝ≥0}
    (ht : 0 < t) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ
      (fun θ => Tendsto (fun n => properTransitionCDF hcl ht θ (-(ns n : ℚ))) atTop (𝓝 0)) := by
  let A (n : ℕ) := coordinateHalfLine (-(n : ℚ))
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine _
  have hanti : Antitone A := fun _ _ h => coordinateHalfLine_mono (neg_le_neg (by exact_mod_cast h))
  have hlim := tendsto_configurationIndicator_iInter μ hA hanti
  rw [configurationIndicator_congr μ iInter_coordinateHalfLine_neg_nat (.iInter hA) .empty,
    configurationIndicator_empty] at hlim
  refine exists_strictMono_qe_formSemigroup_version_tendsto hcl ht hlim
    (g := fun n θ => properTransitionCDF hcl ht θ (-(n : ℚ))) (g' := fun _ => 0)
    (fun n => properTransitionCDF_ae_eq hcl ht _) ?_ (fun n => properTransitionCDF_quasiContinuous hcl ht _)
    (quasiContinuous_const μ 0)
  rw [map_zero]
  exact (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (μ : Measure Configuration)).symm

private lemma exists_properTransitionCDF_subseq_right {μ : Law} (hcl : Closable μ) {t : ℝ≥0}
    (ht : 0 < t) (q : ℚ) {r : ℕ → ℚ} (hra : StrictAnti r)
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => properTransitionCDF hcl ht θ (r (ns n))) atTop (𝓝 (properTransitionCDF hcl ht θ q))) := by
  let A (n : ℕ) := coordinateHalfLine (r n)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_coordinateHalfLine _
  have hlim := tendsto_configurationIndicator_iInter μ hA (coordinateHalfLine_mono.comp_antitone hra.antitone)
  rw [configurationIndicator_congr μ (iInter_coordinateHalfLine_of_tendsto hra hrlim) (.iInter hA)
    (measurableSet_coordinateHalfLine q)] at hlim
  exact exists_strictMono_qe_formSemigroup_version_tendsto hcl ht hlim
    (g := fun n θ => properTransitionCDF hcl ht θ (r n)) (g' := fun θ => properTransitionCDF hcl ht θ q)
    (fun n => properTransitionCDF_ae_eq hcl ht _) (properTransitionCDF_ae_eq hcl ht q)
    (fun n => properTransitionCDF_quasiContinuous hcl ht _) (properTransitionCDF_quasiContinuous hcl ht q)

/-- At each positive time the rational cumulative distribution function
built from quasi-continuous versions is a genuine distribution q.e. -/
theorem quasiEverywhere_isRatStieltjesPoint_properTransitionCDF {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => IsRatStieltjesPoint (properTransitionCDF hcl ht) θ) := by
  obtain ⟨nt, _, hTop⟩ := exists_properTransitionCDF_subseq_top hcl ht
  obtain ⟨nb, _, hBot⟩ := exists_properTransitionCDF_subseq_bot hcl ht
  choose r hra hrgt hrlim using fun q : ℚ => Real.exists_seq_rat_strictAnti_tendsto (q : ℝ)
  choose nr hnr hRight using fun q => exists_properTransitionCDF_subseq_right hcl ht q (hra q) (hrlim q)
  refine (QuasiEverywhere.and hcl (qe_properTransitionCDF_monotone hcl ht)
    (QuasiEverywhere.and hcl (qe_properTransitionCDF_bounds hcl ht)
      (QuasiEverywhere.and hcl hTop (QuasiEverywhere.and hcl hBot
        (QuasiEverywhere.forall_countable hcl hRight))))).mono ?_
  rintro θ ⟨hm, hb, htop, hbot, hright⟩
  let F := properTransitionCDF hcl ht θ
  have hbb q : F q ∈ Icc (0 : ℝ) 1 := hb q
  have hA : BddAbove (range F) := ⟨1, by rintro _ ⟨q, rfl⟩; exact (hbb q).2⟩
  have hB : BddBelow (range F) := ⟨0, by rintro _ ⟨q, rfl⟩; exact (hbb q).1⟩
  have hs : (⨆ q : ℚ, F q) = 1 := le_antisymm
    (ciSup_le fun q => (hbb q).2) (le_of_tendsto' htop fun n => le_ciSup hA (nt n : ℚ))
  have hi : (⨅ q : ℚ, F q) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hbot fun n => ciInf_le hB (-(nb n : ℚ)))
    (le_ciInf fun q => (hbb q).1)
  refine ⟨hm, hs ▸ tendsto_atTop_ciSup hm hA, hi ▸ tendsto_atBot_ciInf hm hB, ?_⟩
  intro q
  have hBelow : BddBelow (range (fun p : Ioi q => F p)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact (hbb p).1⟩
  let p (n : ℕ) : Ioi q := ⟨r q (nr q n), by exact_mod_cast hrgt q (nr q n)⟩
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (hright q) (fun n => ciInf_le hBelow (p n)))
    (le_ciInf fun p => hm p.property.le)

def properFormTransitionRealKernel {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    Kernel Configuration ℝ :=
  realTransitionKernelOfCDF (properTransitionCDF hcl ht) (properTransitionCDF_measurable hcl ht)

instance {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    IsMarkovKernel (properFormTransitionRealKernel hcl ht) := by
  unfold properFormTransitionRealKernel
  infer_instance

theorem properFormTransitionRealKernel_ae_eq {μ : Law} (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) :
    (properFormTransitionRealKernel hcl ht : Configuration → Measure ℝ) =ᵐ[(μ : Measure Configuration)]
      (formTransitionRealKernel μ t : Configuration → Measure ℝ) := by
  filter_upwards [ae_all_iff.mpr (properTransitionCDF_ae_eq hcl ht),
    ae_isRatStieltjesPoint_formTransitionCDF hcl t,
    ae_of_quasiEverywhere (quasiEverywhere_isRatStieltjesPoint_properTransitionCDF hcl ht)]
    with θ he hRaw hProper
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ (by simp)
  intro B hB
  obtain ⟨q, hq⟩ := mem_iUnion.mp hB
  rw [mem_singleton_iff] at hq
  subst B
  rw [properFormTransitionRealKernel, formTransitionRealKernel,
    realTransitionKernelOfCDF_Iic _ hProper, realTransitionKernelOfCDF_Iic _ hRaw, he q]

end

end CollisionNoncollision

end
