module

public import SineBetaTailTriviality.CollisionChartEnergy
public import SineBetaTailTriviality.CollisionChartDomination
public import SineBetaTailTriviality.CollisionWeightedAdmissibility
public import SineBetaTailTriviality.IntegratedCollisionTrace
public import SineBetaTailTriviality.ClosedParticleGradient
public import SineBetaDLR.ConfigurationBorel
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

local instance subcriticalCollisionVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

private def coreNormEnergy {P : PointProcess} (F : CoreFunction P) (γ : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (F.toFun γ ^ 2) + ∫⁻ x, ENNReal.ofReal (|particleGradient F.toFun γ x| ^ 2) ∂γ.measure

private theorem measurable_coreNormEnergy {P : PointProcess} (F : CoreFunction P) :
    Measurable (coreNormEnergy F) :=
  (F.smoothLocal.measurable.pow_const 2).ennreal_ofReal.add F.smoothLocal.measurable_particleEnergy

private theorem tendsto_lintegral_coreNormEnergy {P : PointProcess} (F : ℕ → CoreFunction P)
    {f : L2 P} {e : ℝ}
    (hf : Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f))
    (he : Tendsto (fun n => (preEnergy P (F n).toFun).toReal) atTop (𝓝 e)) :
    Tendsto (fun n => ∫⁻ γ, coreNormEnergy (F n) γ ∂(P : Measure Configuration))
      atTop (𝓝 (ENNReal.ofReal (‖f‖ ^ 2 + 2 * e))) := by
  have eq (n : ℕ) : (∫⁻ γ, coreNormEnergy (F n) γ ∂(P : Measure Configuration)) =
      ENNReal.ofReal (‖(F n).memL2.toLp (F n).toFun‖ ^ 2 + 2 * (preEnergy P (F n).toFun).toReal) := by
    unfold coreNormEnergy
    rw [lintegral_add_left ((F n).smoothLocal.measurable.pow_const 2).ennreal_ofReal,
      CoreFunction.lintegral_sq_eq_ofReal_norm_sq, particleEnergy_integral_eq_two_preEnergy, ENNReal.ofReal_add
        (sq_nonneg _) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_toReal (F n).finiteEnergy.ne]
    norm_num
  simp_rw [eq]
  exact ENNReal.tendsto_ofReal ((hf.norm.pow 2).add (he.const_mul 2))

private theorem measurable_collisionSliceParticleGradient {F : Configuration → ℝ}
    (hF : SmoothLocal F) (m : ℕ) :
    Measurable (fun q : (Configuration × (ℝ × (Fin m → ℝ))) × ℝ =>
      particleGradient F (collisionSliceConfiguration q.1.1 q.1.2.1 q.1.2.2 q.2) (q.1.2.1 + q.2)) := by
  let getPair := fun q : (Configuration × (ℝ × (Fin m → ℝ))) × ℝ =>
    (collisionSliceConfiguration q.1.1 q.1.2.1 q.1.2.2 q.2, q.1.2.1 + q.2)
  have hPair : Measurable getPair := (measurable_collisionSliceConfiguration m).prodMk
    (measurable_fst.snd.fst.add measurable_snd)
  show Measurable ((fun q : Configuration × ℝ => particleGradient F q.1 q.2) ∘ getPair)
  exact hF.measurable_particleGradient.comp hPair

private theorem collisionSliceEnergy_le_coreNormEnergy {P : PointProcess} (F : CoreFunction P)
    {β d : ℝ} {m : ℕ} (ξ : Configuration) (z : ℝ) (u : Fin m → ℝ) :
    collisionSliceEnergy β d
      (fun t => F.toFun (collisionSliceConfiguration ξ z u t))
      (fun t => particleGradient F.toFun (collisionSliceConfiguration ξ z u t) (z + t)) ≤
    ∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) * coreNormEnergy F (collisionSliceConfiguration ξ z u t) := by
  unfold collisionSliceEnergy
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1 _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_right (add_le_add le_rfl (collisionSlice_particleEnergy_le F.toFun ξ z u t)) _

set_option maxHeartbeats 300000 in
/-- The weighted trace gives a uniform positive capacity bound when the
one-sided chart of a positive measure family of sectors is dominated by the
reference law. This uses the original closed energy and capacity definitions. -/
theorem collisionCapacity_pos_of_weightedChart {P : PointProcess} {β d c : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hd : 0 < d) (hc : 0 < c)
    {m : ℕ} (ν : Measure (Configuration × (ℝ × (Fin m → ℝ)))) (hν : 0 < ν univ)
    {s : ℝ} (hs : 0 < s)
    (hSector : ∀ᵐ p ∂ν, p.1 ∈ Configuration.Inside (Ioo (-s) s)ᶜ ∧
      ∀ t ∈ Icc 0 d, ∀ i, collisionTubeTuple m p.2.1 t p.2.2 i ∈ Ioo (-s) s)
    (hDom : ∀ H : Configuration → ℝ≥0∞, Measurable H →
      ENNReal.ofReal c * (∫⁻ p, (∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) *
        H (collisionSliceConfiguration p.1 p.2.1 p.2.2 t)) ∂ν) ≤
      ∫⁻ γ, H γ ∂(P : Measure Configuration)) :
    0 < capacity P collisionSet := by
  let B := ν univ / ENNReal.ofReal (4 * collisionSliceBound β d)
  let C := ENNReal.ofReal c * B / 2
  have hC : 0 < C :=
    ENNReal.div_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
      (ENNReal.div_pos hν.ne' ENNReal.ofReal_ne_top).ne').ne' (by norm_num)
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hcT : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine hC.trans_le ?_
  unfold capacity openCapacity
  refine le_iInf fun O => le_iInf fun hO => le_iInf fun hCover =>
    le_iInf fun f => le_iInf fun e => le_iInf fun he => le_iInf fun hf => ?_
  obtain ⟨F, hFL, _, hFE⟩ := he
  let h := fun (p : Configuration × (ℝ × (Fin m → ℝ))) t =>
    collisionSliceConfiguration p.1 p.2.1 p.2.2 t
  let u := fun n p t => (F n).toFun (h p t)
  let u' := fun n p t => particleGradient (F n).toFun (h p t) (p.2.1 + t)
  let g := fun p t => f (h p t)
  have hh : Measurable (Function.uncurry h) := measurable_collisionSliceConfiguration m
  have hfM : Measurable (fun γ => f γ) := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable (Function.uncurry g) := hfM.comp hh
  have hu (n : ℕ) : Measurable (Function.uncurry (u n)) :=
    (F n).smoothLocal.measurable.comp hh
  have hu' (n : ℕ) : Measurable (Function.uncurry (u' n)) :=
    measurable_collisionSliceParticleGradient (F n).smoothLocal m
  have hSmooth : ∀ᵐ p ∂ν, ∀ n,
      (∀ t ∈ Icc 0 d, HasDerivAt (u n p) (u' n p t) t) ∧ ContinuousOn (u' n p) (Icc 0 d) :=
    hSector.mono fun p hp n => collisionSlice_smoothLocal (F n).smoothLocal hs p.1 hp.1 p.2.1 p.2.2 hp.2
  let A := O ∩ {γ | f γ < 1}
  let H : Configuration → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hA : MeasurableSet A := hO.measurableSet.inter (measurableSet_lt hfM measurable_const)
  have hH : Measurable H := measurable_const.indicator hA
  have hZA : (P : Measure Configuration) A = 0 := by
    have hF' : ∀ᵐ γ ∂(P : Measure Configuration), γ ∈ O → 1 ≤ f γ :=
      (ae_restrict_iff' hO.measurableSet).1 hf
    have hAvoid : ∀ᵐ γ ∂(P : Measure Configuration), γ ∉ A :=
      hF'.mono fun γ hγ hBad => (not_lt_of_ge (hγ hBad.1)) hBad.2
    have hEq : {γ | ¬ γ ∉ A} = A := by ext γ; simp
    rw [← hEq]
    exact ae_iff.1 hAvoid
  have hZH : (∫⁻ γ, H γ ∂(P : Measure Configuration)) = 0 := by
    simp only [H, lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, hZA, mul_zero]
  have hBad := hDom H hH
  rw [hZH, nonpos_iff_eq_zero, mul_eq_zero] at hBad
  have hBadEq : (∫⁻ p, (∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) * H (h p t)) ∂ν) = 0 :=
    hBad.resolve_left hc0
  let U := (Function.uncurry h) ⁻¹' O
  have hBadRewrite (p : Configuration × (ℝ × (Fin m → ℝ))) (t : ℝ) :
      (U ∩ {q | g q.1 q.2 < 1}).indicator (fun q => ENNReal.ofReal (q.2 ^ β)) (p,t) =
        ENNReal.ofReal (t ^ β) * H (h p t) := by
    by_cases ht : h p t ∈ A
    · simp only [indicator_of_mem (show (p,t) ∈ U ∩ {q | g q.1 q.2 < 1} from ht),
        H, indicator_of_mem ht, mul_one]
    · simp only [indicator_of_notMem (show (p,t) ∉ U ∩ {q | g q.1 q.2 < 1} from ht),
        H, indicator_of_notMem ht, mul_zero]
  have hNear := ae_collisionWeight_profile_ge_one_of_integral_markedFailure_zero ν hβ₀ (U := U) hg
    (hO.measurableSet.preimage hh)
    (Eventually.of_forall fun p => exists_collisionSlice_Icc_subset hO hCover hd p.1 p.2.1 p.2.2)
    (by simpa only [hBadRewrite] using hBadEq)
  let J := fun n => ∫⁻ p, collisionSliceSquaredError β d (g p) (u n p) ∂ν
  have hErrGlobal := tendsto_lintegral_sq_sub_of_toLp_tendsto (fun n => (F n).memL2) hFL
  have hErrLe (n : ℕ) : J n ≤ (∫⁻ γ, ENNReal.ofReal (|(F n).toFun γ - f γ| ^ 2)
      ∂(P : Measure Configuration)) / ENNReal.ofReal c := by
    let Q := fun γ => ENNReal.ofReal (|(F n).toFun γ - f γ| ^ 2)
    have hQ : Measurable Q :=
      ((continuous_abs.measurable.comp ((F n).smoothLocal.measurable.sub hfM)).pow_const 2).ennreal_ofReal
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcT)).2
    rw [mul_comm]
    apply le_trans (mul_le_mul_right (lintegral_mono fun p => lintegral_mono_ae ?_) _) (hDom Q hQ)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ENNReal.ofReal (t ^ β * (g p t - u n p t) ^ 2) ≤ ENNReal.ofReal (t ^ β) * Q (h p t)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1 _)]
    simp only [Q, sq_abs, u, g]
    rw [show f (h p t) - (F n).toFun (h p t) = -((F n).toFun (h p t) - f (h p t)) by ring,
      neg_sq]
  have hDiv := ENNReal.continuous_div_const (ENNReal.ofReal c) hc0
  have hErr : Tendsto J atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      _ (fun _ => zero_le) hErrLe
    simpa only [Function.comp_def, ENNReal.zero_div] using (hDiv.tendsto 0).comp hErrGlobal
  have hTrace := lintegral_collisionSliceEnergy_liminf_of_tendsto ν hβ₀ hβ₁ hd hSmooth hNear
    (fun n => (measurable_collisionSliceSquaredError hβ₀ d hg (hu n)).aemeasurable)
    (fun n => (measurable_collisionSliceEnergy hβ₀ d (hu n) (hu' n)).aemeasurable) hErr
  let E := fun n => ∫⁻ p, collisionSliceEnergy β d (u n p) (u' n p) ∂ν
  let T := fun n => (∫⁻ γ, coreNormEnergy (F n) γ ∂(P : Measure Configuration)) / ENNReal.ofReal c
  have hLE (n : ℕ) : E n ≤ T n := by
    have hInner : E n ≤ ∫⁻ p, (∫⁻ t in Icc 0 d,
        ENNReal.ofReal (t ^ β) * coreNormEnergy (F n) (h p t)) ∂ν := by
      unfold E
      apply lintegral_mono
      intro p
      exact collisionSliceEnergy_le_coreNormEnergy (F n) (β := β) (d := d) p.1 p.2.1 p.2.2
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcT)).2
    rw [mul_comm]
    exact (mul_le_mul_right hInner (ENNReal.ofReal c)).trans
      (hDom (coreNormEnergy (F n)) (measurable_coreNormEnergy (F n)))
  have hT : Tendsto T atTop (𝓝 (ENNReal.ofReal (‖f‖ ^ 2 + 2 * e) / ENNReal.ofReal c)) :=
    (hDiv.tendsto _).comp (tendsto_lintegral_coreNormEnergy F hFL hFE)
  have hB : B ≤ ENNReal.ofReal (‖f‖ ^ 2 + 2 * e) / ENNReal.ofReal c :=
    (hTrace.trans (liminf_le_liminf (Eventually.of_forall hLE))).trans_eq hT.liminf_eq
  have hb := (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcT)).1 hB
  apply (ENNReal.div_le_iff' (by norm_num) (by norm_num)).2
  calc
    ENNReal.ofReal c * B = B * ENNReal.ofReal c := mul_comm _ _
    _ ≤ ENNReal.ofReal (‖f‖ ^ 2 + 2 * e) := hb
    _ ≤ ENNReal.ofReal (2 * (e + ‖f‖ ^ 2)) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖f‖])
    _ = 2 * ENNReal.ofReal (e + ‖f‖ ^ 2) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Subcritical Sineβ collisions have strictly positive closed-form capacity. -/
theorem sineBeta_collisionCapacity_pos (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) :
    0 < capacity (sineBetaLaw β hβ) collisionSet := by
  obtain ⟨m, d, c, ν, hd, hc, hν, hSector, hDom⟩ := sineBetaLaw_exists_weightedCollisionChart β hβ
  exact collisionCapacity_pos_of_weightedChart hβ.le hβ₁ hd hc ν hν (by norm_num) hSector hDom

end

end SineBetaTailTriviality

end
