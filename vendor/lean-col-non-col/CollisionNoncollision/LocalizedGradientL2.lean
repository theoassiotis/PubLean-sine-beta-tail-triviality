module

public import CollisionNoncollision.LocalizedGradientEnergy
public import CollisionNoncollision.CoreEnergyHilbert
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The exact common core's marked gradient in L², and convergence from
its energy-Cauchy condition. The marked gradient is compared with
the Sineβ smooth-local gradient and its energy norm. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- The squared global discrepancy of two real L² classes is the square of their extended
distance, using the measurable representatives chosen by `Lp`. -/
theorem lintegral_sq_sub_eq_edist_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f g : Lp ℝ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (|f x - g x| ^ 2) ∂μ) = edist f g ^ 2 := by
  rw [Lp.edist_def]
  have he (x : X) : ENNReal.ofReal (|f x - g x| ^ 2) = ‖f x - g x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  simp_rw [he]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat, Pi.sub_apply] using h.symm


/-- The core particle gradient has a square-integrable representative in the
marked counting measure. -/
theorem Core.memLp_markedGradient {P : Law} (F : Core P) :
    MemLp (fun z : Configuration × ℝ => particleGradient F.val z.1 z.2)
      2 (markedCountingMeasure P) := by
  let g := fun z : Configuration × ℝ => particleGradient F.val z.1 z.2
  have hm : Measurable g := F.property.1.measurable_particleGradient
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖g z ^ 2‖ₑ ∂markedCountingMeasure P) < ⊤
  have hNorm (z : Configuration × ℝ) : ‖g z ^ 2‖ₑ = ENNReal.ofReal (g z ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (g z))]
  simp_rw [hNorm]
  unfold markedCountingMeasure
  rw [Measure.lintegral_compProd (hm.pow_const 2).ennreal_ofReal]
  change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal ((particleGradient F.val γ x) ^ 2)
    ∂γ.measure ∂(P : Measure Configuration)) < ⊤
  have hEnergy := lintegral_particleGradient_sq_eq_two_preEnergy P F.property.1
  rw [markedCountingMeasure, Measure.lintegral_compProd (hm.pow_const 2).ennreal_ofReal] at hEnergy
  change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (particleGradient F.val γ x ^ 2)
    ∂γ.measure ∂(P : Measure Configuration)) = _ at hEnergy
  rw [hEnergy]
  exact ENNReal.mul_lt_top (by norm_num) F.property.2.2

/-- The gradient represented as an actual L² element. -/
noncomputable def Core.markedGradient {P : Law} (F : Core P) :
    Lp ℝ 2 (markedCountingMeasure P) :=
  F.memLp_markedGradient.toLp (fun z => particleGradient F.val z.1 z.2)

theorem particleGradient_sub_of_smoothLocal {F G : Configuration → ℝ}
    (hF : IsLocalSmooth F) (hG : IsLocalSmooth G) (γ : Configuration) (x : ℝ) :
    particleGradient (fun ζ => F ζ - G ζ) γ x = particleGradient F γ x - particleGradient G γ x := by
  unfold particleGradient
  exact ((hF.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt.sub
    (hG.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt).deriv

/-- The form distance is the marked gradient distance, including the factor two. -/
theorem Core.edist_markedGradient_sq {P : Law} (F G : Core P) :
    edist F.markedGradient G.markedGradient ^ 2 =
      2 * preEnergy P (fun γ => F.val γ - G.val γ) := by
  let f := fun z : Configuration × ℝ => particleGradient F.val z.1 z.2
  let g := fun z : Configuration × ℝ => particleGradient G.val z.1 z.2
  rw [← lintegral_sq_sub_eq_edist_sq]
  have hfg : (∫⁻ z, ENNReal.ofReal (|F.markedGradient z - G.markedGradient z| ^ 2)
      ∂markedCountingMeasure P) =
      ∫⁻ z, ENNReal.ofReal (|f z - g z| ^ 2) ∂markedCountingMeasure P := by
    apply lintegral_congr_ae
    filter_upwards [F.memLp_markedGradient.coeFn_toLp, G.memLp_markedGradient.coeFn_toLp] with z hF hG
    change F.markedGradient z = f z at hF
    change G.markedGradient z = g z at hG
    rw [hF, hG]
  rw [hfg, markedCountingMeasure, Measure.lintegral_compProd]
  · change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient F.val γ x - particleGradient G.val γ x| ^ 2)
        ∂γ.measure ∂(P : Measure Configuration)) = _
    simp_rw [← particleGradient_sub_of_smoothLocal F.property.1 G.property.1]
    have h := lintegral_particleGradient_sq_eq_two_preEnergy P (F.property.1.sub G.property.1)
    rw [markedCountingMeasure, Measure.lintegral_compProd
      ((F.property.1.sub G.property.1).measurable_particleGradient.pow_const 2).ennreal_ofReal] at h
    change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (particleGradient (F.val - G.val) γ x ^ 2)
      ∂γ.measure ∂(P : Measure Configuration)) = _ at h
    have heq : F.val - G.val = (fun ζ => F.val ζ - G.val ζ) := rfl
    rw [heq] at h
    simpa only [sq_abs] using h
  · have hf : Measurable f := F.property.1.measurable_particleGradient
    have hg : Measurable g := G.property.1.measurable_particleGradient
    exact ((continuous_abs.measurable.comp (hf.sub hg)).pow_const 2).ennreal_ofReal

/-- A core sequence Cauchy for the form has a limit in marked gradient L². -/
theorem exists_markedGradient_tendsto_of_energy_cauchy {P : Law}
    (F : ℕ → Core P)
    (hCauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
      preEnergy P ((F m).val - (F n).val) < ε) :
    ∃ v : Lp ℝ 2 (markedCountingMeasure P),
      Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply EMetric.cauchySeq_iff.2
  intro ε hε
  have hε₂ : 0 < ε ^ 2 / 2 := ENNReal.div_pos (pow_ne_zero _ hε.ne') (by norm_num)
  obtain ⟨k, hk⟩ := hCauchy (ε ^ 2 / 2) hε₂
  refine ⟨k, fun m hm n hn => ?_⟩
  by_contra h
  have hPow := pow_le_pow_left' (le_of_not_gt h) 2
  rw [Core.edist_markedGradient_sq] at hPow
  have h := hk m n hm hn
  have hLT : 2 * preEnergy P ((F m).val - (F n).val) < ε ^ 2 := by
    calc
      _ < 2 * (ε ^ 2 / 2) := by
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left (a := 2) (by norm_num) (by norm_num) h
      _ = _ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  exact not_le.mpr hLT hPow



theorem particleGradient_add {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) (θ : Configuration) (x : ℝ) :
    particleGradient (f + g) θ x = particleGradient f θ x + particleGradient g θ x := by
  unfold particleGradient
  exact ((hf.differentiableAt_add_singletonTuple (removeParticle θ x) x).hasDerivAt.add
    (hg.differentiableAt_add_singletonTuple (removeParticle θ x) x).hasDerivAt).deriv

theorem particleGradient_smul {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    (c : ℝ) (θ : Configuration) (x : ℝ) :
    particleGradient (c • f) θ x = c * particleGradient f θ x := by
  unfold particleGradient
  exact ((hf.differentiableAt_add_singletonTuple (removeParticle θ x) x).hasDerivAt.const_mul c).deriv

@[simp] theorem particleGradient_const (c : ℝ) (θ : Configuration) (x : ℝ) :
    particleGradient (fun _ => c) θ x = 0 := deriv_const x c

@[simp] theorem Core.markedGradient_const (μ : Law) (c : ℝ) :
    Core.markedGradient (⟨fun _ => c, isCore_const μ c⟩ : Core μ) = 0 := by
  apply Lp.ext
  filter_upwards [(Core.memLp_markedGradient (⟨fun _ => c, isCore_const μ c⟩ : Core μ)).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (markedCountingMeasure μ)] with z hz hzero
  rw [hzero]
  simpa only [Core.markedGradient, particleGradient_const, Pi.zero_apply] using hz

/-- The core marked gradient is a genuine linear map. -/
def coreToMarkedGradient (μ : Law) : EnergyCore μ →ₗ[ℝ] Lp ℝ 2 (markedCountingMeasure μ) where
  toFun f := f.toCore.markedGradient
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f + g).toCore.memLp_markedGradient.coeFn_toLp,
      f.toCore.memLp_markedGradient.coeFn_toLp, g.toCore.memLp_markedGradient.coeFn_toLp,
      Lp.coeFn_add f.toCore.markedGradient g.toCore.markedGradient] with z hfg hf hg hadd
    change (f + g).toCore.markedGradient z = _ at hfg
    change f.toCore.markedGradient z = _ at hf
    change g.toCore.markedGradient z = _ at hg
    rw [hadd, hfg, Pi.add_apply, hf, hg]
    exact particleGradient_add f.property.1 g.property.1 z.1 z.2
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).toCore.memLp_markedGradient.coeFn_toLp,
      f.toCore.memLp_markedGradient.coeFn_toLp,
      Lp.coeFn_smul c f.toCore.markedGradient] with z hcf hf hsmul
    change (c • f).toCore.markedGradient z = _ at hcf
    change f.toCore.markedGradient z = _ at hf
    change (c • f).toCore.markedGradient z = (c • f.toCore.markedGradient) z
    rw [hsmul, hcf, Pi.smul_apply, hf]
    exact particleGradient_smul f.property.1 c z.1 z.2

/-- The exact normalization of the marked gradient norm. -/
theorem Core.norm_markedGradient_sq {μ : Law} (f : Core μ) :
    ‖f.markedGradient‖ ^ 2 = 2 * (preEnergy μ f.val).toReal := by
  let z : Core μ := ⟨fun _ => 0, isCore_const μ 0⟩
  have h := f.edist_markedGradient_sq z
  rw [show z.markedGradient = 0 from Core.markedGradient_const μ 0, edist_zero_right,
    ← ofReal_norm] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at hr
  simpa only [z, sub_zero] using hr

theorem Core.preEnergy_eq_markedGradient_norm {μ : Law} (f : Core μ) :
    preEnergy μ f.val = ENNReal.ofReal (‖f.markedGradient‖ ^ 2 / 2) := by
  rw [f.norm_markedGradient_sq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (ENNReal.ofReal_toReal f.property.2.2.ne).symm

end
end CollisionNoncollision
