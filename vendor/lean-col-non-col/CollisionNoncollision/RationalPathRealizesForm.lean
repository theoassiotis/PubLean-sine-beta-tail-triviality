module

public import CollisionNoncollision.SemigroupLaplace
public import CollisionNoncollision.RecurrentHitCoordinates
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

                                                                         
                                                                             

@[expose] public section
namespace CollisionNoncollision
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
noncomputable section

theorem integral_norm_configurationL2_le (μ : Law) (f : ConfigurationL2 μ) :
    (∫ θ, ‖f θ‖ ∂(μ : Measure Configuration)) ≤ ‖f‖ := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
  simpa only [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)] using
    (eLpNorm_le_eLpNorm_of_exponent_le (f := (f : Configuration → ℝ))
      (μ := (μ : Measure Configuration)) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Joint scalar representatives of an integrable L²-valued function have
the pointwise integral representative of its Bochner integral. -/
theorem ae_integral_eq_configurationL2_integral
    (μ : Law) (ν : Measure ℝ) [SFinite ν]
    {F : ℝ × Configuration → ℝ} (hF : AEStronglyMeasurable F (ν.prod (μ : Measure Configuration)))
    {G : ℝ → ConfigurationL2 μ} (hG : Integrable G ν)
    (hRep : ∀ᵐ t ∂ν, (fun θ => F (t, θ)) =ᵐ[(μ : Measure Configuration)] (G t : Configuration → ℝ)) :
    (fun θ => ∫ t, F (t, θ) ∂ν) =ᵐ[(μ : Measure Configuration)]
      ((∫ t, G t ∂ν : ConfigurationL2 μ) : Configuration → ℝ) := by
  have hSec : ∀ᵐ t ∂ν, Integrable (fun θ => F (t, θ)) (μ : Measure Configuration) :=
    hRep.mono fun t ht => ((Lp.memLp (G t)).integrable (by norm_num)).congr ht.symm
  have hNorm : ∀ᵐ t ∂ν, (∫ θ, ‖F (t, θ)‖ ∂(μ : Measure Configuration)) ≤ ‖G t‖ := by
    filter_upwards [hRep] with t ht
    have he := integral_congr_ae (ht.fun_comp norm)
    change (∫ θ, ‖F (t, θ)‖ ∂(μ : Measure Configuration)) =
      ∫ θ, ‖G t θ‖ ∂(μ : Measure Configuration) at he
    rw [he]
    exact integral_norm_configurationL2_le μ (G t)
  have hNormInt : Integrable (fun t => ∫ θ, ‖F (t, θ)‖ ∂(μ : Measure Configuration)) ν := by
    apply hG.norm.mono' hF.norm.integral_prod_right'
    filter_upwards [hNorm] with t ht
    have hn : 0 ≤ ∫ θ, ‖F (t, θ)‖ ∂(μ : Measure Configuration) :=
      integral_nonneg fun θ => norm_nonneg (F (t, θ))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact ht
  have hInt : Integrable F (ν.prod (μ : Measure Configuration)) :=
    (integrable_prod_iff hF).mpr ⟨hSec, hNormInt⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hInt.integral_prod_right
    ((Lp.memLp (∫ t, G t ∂ν)).integrable (by norm_num))
  intro A hA hAfinite
  have hIA : Integrable F (ν.prod ((μ : Measure Configuration).restrict A)) := by
    apply hInt.mono_measure
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  calc
    (∫ θ in A, ∫ t, F (t, θ) ∂ν ∂(μ : Measure Configuration)) =
        ∫ t, ∫ θ in A, F (t, θ) ∂(μ : Measure Configuration) ∂ν :=
      (integral_integral_swap (f := fun t θ => F (t, θ)) hIA).symm
    _ = ∫ t, inner ℝ (indicatorConstLp 2 hA (ne_of_lt hAfinite) (1 : ℝ)) (G t) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hRep] with t ht
      rw [L2.inner_indicatorConstLp_one hA (ne_of_lt hAfinite)]
      exact integral_congr_ae (ae_restrict_of_ae ht)
    _ = inner ℝ (indicatorConstLp 2 hA (ne_of_lt hAfinite) (1 : ℝ)) (∫ t, G t ∂ν) :=
      integral_inner hG _
    _ = ∫ θ in A, ((∫ t, G t ∂ν : ConfigurationL2 μ) : Configuration → ℝ) θ ∂(μ : Measure Configuration) :=
      L2.inner_indicatorConstLp_one hA (ne_of_lt hAfinite) _

theorem measurable_transition_realTime_joint_kernel (P : PathKernel) [IsMarkovKernel P]
    {f : Configuration → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × Configuration => transition P p.1.toNNReal f p.2) := by
  let κ : Kernel (ℝ × Configuration) Path := P.comap (fun p => p.2) measurable_snd
  have hm : Measurable (fun p : (ℝ × Configuration) × Path =>
      onState f (p.2.val p.1.1.toNNReal)) :=
    (hf.sumElim measurable_const).comp (measurable_pathEval_realTime_joint.comp
      ((measurable_fst.fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

                                                                       
                                                            
theorem isSymmetricLawFamily_of_transition_eq_formSemigroup
    {μ : Law} (P : PathKernel)
    (hT : ∀ (t : Time) (f : Configuration → ℝ) (_hf : Measurable f)
      (hfLp : MemLp f 2 (μ : Measure Configuration)),
      transition P t f =ᵐ[(μ : Measure Configuration)]
        (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ)) :
    IsSymmetricLawFamily μ P := by
  intro t f g hf hg hfb hgb
  obtain ⟨Mf, hMf⟩ := hfb.exists_norm_le
  obtain ⟨Mg, hMg⟩ := hgb.exists_norm_le
  have hfLp : MemLp f 2 (μ : Measure Configuration) :=
    MemLp.of_bound hf.aestronglyMeasurable Mf (ae_of_all _ fun θ => hMf _ (mem_range_self θ))
  have hgLp : MemLp g 2 (μ : Measure Configuration) :=
    MemLp.of_bound hg.aestronglyMeasurable Mg (ae_of_all _ fun θ => hMg _ (mem_range_self θ))
  have hleft : (∫ θ, f θ * transition P t g θ ∂(μ : Measure Configuration)) =
      inner ℝ (hfLp.toLp f) (formSemigroup μ t (hgLp.toLp g)) := by
    have hi := inner_toLp_eq_integral_mul hfLp (Lp.memLp (formSemigroup μ t (hgLp.toLp g)))
    simp only [Lp.toLp_coeFn] at hi
    rw [hi]
    exact integral_congr_ae ((hT t g hg hgLp).mono fun θ hθ => congrArg (f θ * ·) hθ)
  have hright : (∫ θ, g θ * transition P t f θ ∂(μ : Measure Configuration)) =
      inner ℝ (hgLp.toLp g) (formSemigroup μ t (hfLp.toLp f)) := by
    have hi := inner_toLp_eq_integral_mul hgLp (Lp.memLp (formSemigroup μ t (hfLp.toLp f)))
    simp only [Lp.toLp_coeFn] at hi
    rw [hi]
    exact integral_congr_ae ((hT t f hf hfLp).mono fun θ hθ => congrArg (g θ * ·) hθ)
  rw [hleft, hright]
  exact (formSemigroup_isSymmetric μ t (hfLp.toLp f) (hgLp.toLp g)).symm.trans
    (real_inner_comm _ _)

                                                                      
                                  
theorem ae_discounted_transition_integral_eq_formResolvent
    {μ : Law} (P : PathKernel) [IsMarkovKernel P]
    (hT : ∀ (t : Time) (f : Configuration → ℝ) (_hf : Measurable f)
      (hfLp : MemLp f 2 (μ : Measure Configuration)),
      transition P t f =ᵐ[(μ : Measure Configuration)]
        (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ))
    {a : ℝ} (ha : 0 < a) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    (fun θ => ∫ t in Ici (0 : ℝ), Real.exp (-a * t) * transition P t.toNNReal f θ) =ᵐ[
      (μ : Measure Configuration)] (formResolvent μ ha (hfLp.toLp f) : Configuration → ℝ) := by
  let ν : Measure ℝ := volume.restrict (Ici 0)
  let G (t : ℝ) : ConfigurationL2 μ := Real.exp (-a * t) • formSemigroup μ t.toNNReal (hfLp.toLp f)
  have hGc : Continuous G := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((continuous_formSemigroup_apply μ (hfLp.toLp f)).comp continuous_real_toNNReal)
  have hExp : Integrable (fun t : ℝ => Real.exp (-a * t) * ‖hfLp.toLp f‖) ν := by
    apply Integrable.mul_const
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0)
  have hG : Integrable G ν := by
    apply hExp.mono' hGc.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      dsimp only [G]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (norm_formSemigroup_apply_le μ _ _) (Real.exp_nonneg _)
  let F (p : ℝ × Configuration) := Real.exp (-a * p.1) * transition P p.1.toNNReal f p.2
  have hF : Measurable F :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (measurable_transition_realTime_joint_kernel P hf)
  have hRep : ∀ᵐ t ∂ν, (fun θ => F (t, θ)) =ᵐ[(μ : Measure Configuration)]
      (G t : Configuration → ℝ) := by
    apply ae_of_all
    intro t
    filter_upwards [hT t.toNNReal f hf hfLp,
      Lp.coeFn_smul (Real.exp (-a * t)) (formSemigroup μ t.toNNReal (hfLp.toLp f))]
      with θ hθ hs
    change Real.exp (-a * t) * transition P t.toNNReal f θ =
      (Real.exp (-a * t) • formSemigroup μ t.toNNReal (hfLp.toLp f)) θ
    rw [hs, Pi.smul_apply, smul_eq_mul, hθ]
  have he := ae_integral_eq_configurationL2_integral μ ν hF.aestronglyMeasurable hG hRep
  change (fun θ => ∫ t in Ici (0 : ℝ), Real.exp (-a * t) * transition P t.toNNReal f θ) =ᵐ[
    (μ : Measure Configuration)] ((∫ t in Ici (0 : ℝ), Real.exp (-a * t) •
      formSemigroup μ t.toNNReal (hfLp.toLp f) : ConfigurationL2 μ) : Configuration → ℝ) at he
  rwa [integral_discounted_formSemigroup_eq_formResolvent μ ha] at he

                                                                             
                                                                
theorem realizesForm_of_transition_eq_formSemigroup
    {μ : Law} (hcl : Closable μ) (P : PathKernel) [IsMarkovKernel P]
    (hT : ∀ (t : Time) (f : Configuration → ℝ) (_hf : Measurable f)
      (hfLp : MemLp f 2 (μ : Measure Configuration)),
      transition P t f =ᵐ[(μ : Measure Configuration)]
        (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ)) :
    RealizesForm μ P := by
  intro a ha f hf hfLp
  let u (θ : Configuration) := ∫ t in Ici (0 : ℝ), Real.exp (-a * t) * transition P t.toNNReal f θ
  have hRep : u =ᵐ[(μ : Measure Configuration)]
      (formResolvent μ ha (hfLp.toLp f) : Configuration → ℝ) :=
    ae_discounted_transition_integral_eq_formResolvent P hT ha hf hfLp
  have huLp : MemLp u 2 (μ : Measure Configuration) :=
    (Lp.memLp (formResolvent μ ha (hfLp.toLp f))).ae_eq hRep.symm
  have hClass : huLp.toLp u = formResolvent μ ha (hfLp.toLp f) :=
    Lp.ext (huLp.coeFn_toLp.trans hRep)
  obtain ⟨w, hG, hEq⟩ := formResolvent_variational μ ha (hfLp.toLp f)
  have huG : (huLp.toLp u, w) ∈ closedEnergyHilbertGraph μ := by rwa [hClass]
  have huD : ClosedDomain μ u :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph huLp).mpr ⟨w, huG, rfl⟩⟩
  refine ⟨huD, ?_⟩
  intro v hv
  have hvLp := hv.choose_spec.1
  obtain ⟨z, hV, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hvLp).mp hv.choose_spec
  have hpair := energyBilinear_eq_energyHilbert_inner hcl huLp hvLp huG hV
  have htest := hEq (hvLp.toLp v) z hV
  rw [← hClass] at htest
  rw [hpair, ← inner_toLp_eq_integral_mul huLp hvLp,
    ← inner_toLp_eq_integral_mul hfLp hvLp]
  linarith only [htest]

end
end CollisionNoncollision
