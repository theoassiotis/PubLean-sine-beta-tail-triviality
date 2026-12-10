module

public import CollisionNoncollision.ConditionalPathRestart

/-! Full-path restart with a bounded measurable weight from the deterministic past. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

private theorem integral_bind_nonneg_le_one {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (ν : Measure Configuration) {H : Path → ℝ} (hm : Measurable H)
    (hb : ∀ ω, H ω ∈ Icc 0 1) :
    (∫ ω, H ω ∂ν.bind X.laws) = ∫ γ, (∫ ω, H ω ∂X.laws γ) ∂ν := by
  let : IsMarkovKernel X.laws := X.markov
  have hinner (γ : Configuration) : (∫⁻ ω, ENNReal.ofReal (H ω) ∂X.laws γ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Path, (1 : ℝ≥0∞) ∂X.laws γ := lintegral_mono fun ω => by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hb ω).2
      _ = 1 := by simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (hb ω).1)
    hm.aestronglyMeasurable, Measure.lintegral_bind X.laws.aemeasurable hm.ennreal_ofReal.aemeasurable]
  have he (γ : Configuration) : (∫ ω, H ω ∂X.laws γ) =
      (∫⁻ ω, ENNReal.ofReal (H ω) ∂X.laws γ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (hb ω).1) hm.aestronglyMeasurable
  simp_rw [he]
  exact (integral_toReal hm.ennreal_ofReal.lintegral_kernel.aemeasurable
    (Eventually.of_forall fun γ => (hinner γ).trans_lt ENNReal.one_lt_top)).symm

theorem quasiEverywhere_integral_weighted_pathShift {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (t : Time) (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => ∀ (H : Path → ℝ), Measurable H →
      (∀ ω, H ω ∈ Icc 0 1) → ∀ (w : Path → ℝ),
      (@Measurable Path ℝ (pathFiltration t) _ w) → (∀ ω, w ω ∈ Icc 0 1) →
      (∫ ω, w ω * H (pathShift t ω) ∂X.laws θ) =
        ∫ ω, w ω * onState (fun γ => ∫ η, H η ∂X.laws γ) (ω.val t) ∂X.laws θ) := by
  let : IsMarkovKernel X.laws := X.markov
  refine (quasiEverywhere_conditional_pathShift_law_eq_restart hcl X t ht).mono ?_
  intro θ hRestart H hH hHb w hw hwb
  let ν := X.laws θ
  let g (ω : Path) := H (pathShift t ω)
  let F (γ : Configuration) := ∫ η, H η ∂X.laws γ
  let k (ω : Path) := onState F (ω.val t)
  let m₀ : MeasurableSpace Path := inferInstance
  let m : MeasurableSpace Path := pathFiltration t
  let : MeasurableSpace Path := m₀
  have hm : m ≤ (inferInstance : MeasurableSpace Path) := pathFiltration_le t
  have hF : Measurable F := hH.stronglyMeasurable.integral_kernel.measurable
  have hFb (γ : Configuration) : F γ ∈ Icc 0 1 := by
    have hi : Integrable H (X.laws γ) := Integrable.of_bound hH.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hHb ω).1] using (hHb ω).2)
    refine ⟨integral_nonneg fun ω => (hHb ω).1, ?_⟩
    calc
      _ ≤ ∫ _ : Path, (1 : ℝ) ∂X.laws γ := integral_mono hi (integrable_const 1) (fun ω => (hHb ω).2)
      _ = 1 := by simp
  have hgm : Measurable g := hH.comp (measurable_pathShift t)
  have hkm : @Measurable Path ℝ m _ k :=
    (hF.sumElim measurable_const).comp (measurable_pathEval_of_le le_rfl)
  have hgb (ω : Path) : g ω ∈ Icc 0 1 := hHb _
  have hkb (ω : Path) : k ω ∈ Icc 0 1 := onState_mem_Icc hFb _
  have bounded_integrable (u : Path → ℝ) (hu : Measurable u) (hb : ∀ ω, u ω ∈ Icc 0 1) :
      Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hb ω).1] using (hb ω).2)
  have hgi := bounded_integrable g hgm hgb
  have hki := bounded_integrable k (hkm.mono hm le_rfl) hkb
  have hwi := bounded_integrable (w * g) ((hw.mono hm le_rfl).mul hgm)
    (fun ω => ⟨mul_nonneg (hwb ω).1 (hgb ω).1,
      (mul_le_mul_of_nonneg_right (hwb ω).2 (hgb ω).1).trans (by simpa using (hgb ω).2)⟩)
  have hSet (A : Set Path) (hA : MeasurableSet[m] A) :
      (∫ ω in A, g ω ∂ν) = ∫ ω in A, k ω ∂ν := by
    calc
      _ = ∫ ω, H ω ∂((X.laws θ).restrict A).map (pathShift t) :=
        (integral_map (measurable_pathShift t).aemeasurable hH.aestronglyMeasurable).symm
      _ = ∫ ω, H ω ∂(restrictedTransitionConfigurationMeasure X t θ A).bind X.laws := by
        rw [hRestart A hA]
      _ = ∫ γ, F γ ∂restrictedTransitionConfigurationMeasure X t θ A :=
        integral_bind_nonneg_le_one X _ hH hHb
      _ = _ := integral_restrictedTransitionConfigurationMeasure X t θ A hF
  have hcond : k =ᵐ[ν] ν[g | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun _ _ _ => hki.integrableOn)
      (fun A hA _ => (hSet A hA).symm) hkm.stronglyMeasurable.aestronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hwi hgi
  calc
    _ = ∫ ω, ν[(w * g) | m] ω ∂ν := (integral_condExp hm).symm
    _ = ∫ ω, w ω * ν[g | m] ω ∂ν := integral_congr_ae hpull
    _ = _ := integral_congr_ae (hcond.mono fun ω hω => congrArg (w ω * ·) hω.symm)

end
end CollisionNoncollision
end
