module

public import SineBetaTailTriviality.SineCoreClosability
public import SineBetaTailTriviality.CoreDomain
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The core function viewed in the reference L² space. -/
noncomputable def CoreFunction.toL2 {P : PointProcess} (F : CoreFunction P) : L2 P :=
  F.memL2.toLp F.toFun

/-- The squared L² mass of the measurable representative is the squared class norm. -/
theorem CoreFunction.lintegral_sq_eq_ofReal_norm_sq {P : PointProcess} (F : CoreFunction P) :
    (∫⁻ γ, ENNReal.ofReal (F.toFun γ ^ 2) ∂(P : Measure Configuration)) =
      ENNReal.ofReal (‖F.memL2.toLp F.toFun‖ ^ 2) := by
  let f := F.memL2.toLp F.toFun
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← edist_zero_right,
    ← lintegral_sq_sub_eq_edist_sq f (0 : L2 P)]
  apply lintegral_congr_ae
  filter_upwards [F.memL2.coeFn_toLp, Lp.coeFn_zero ℝ 2 (P : Measure Configuration)] with γ hf h0
  change f γ = F.toFun γ at hf
  simp only [hf, h0, Pi.zero_apply, sub_zero, sq_abs]

noncomputable def CoreFunction.sub {P : PointProcess} (F G : CoreFunction P) : CoreFunction P :=
  F.add (G.const_mul (-1))

private theorem CoreFunction.sub_toFun {P : PointProcess} (F G : CoreFunction P) :
    (F.sub G).toFun = fun γ => F.toFun γ - G.toFun γ := by
  funext γ
  change F.toFun γ + (-1) * G.toFun γ = _
  ring

theorem CoreFunction.toL2_sub {P : PointProcess} (F G : CoreFunction P) :
    (F.sub G).toL2 = F.toL2 - G.toL2 := by
  apply Lp.ext
  filter_upwards [(F.sub G).memL2.coeFn_toLp, F.memL2.coeFn_toLp, G.memL2.coeFn_toLp,
    Lp.coeFn_sub F.toL2 G.toL2] with γ hS hF hG hsub
  change (F.sub G).toL2 γ = (F.sub G).toFun γ at hS
  change F.toL2 γ = F.toFun γ at hF
  change G.toL2 γ = G.toFun γ at hG
  change (F.toL2 - G.toL2) γ = F.toL2 γ - G.toL2 γ at hsub
  rw [hS, hsub, hF, hG, CoreFunction.sub_toFun]

theorem CoreFunction.markedGradient_sub {P : PointProcess} (F G : CoreFunction P) :
    (F.sub G).markedGradient = F.markedGradient - G.markedGradient := by
  apply Lp.ext
  filter_upwards [(F.sub G).memLp_markedGradient.coeFn_toLp, F.memLp_markedGradient.coeFn_toLp,
    G.memLp_markedGradient.coeFn_toLp, Lp.coeFn_sub F.markedGradient G.markedGradient] with z hS hF hG hsub
  change (F.sub G).markedGradient z = particleGradient (F.sub G).toFun z.1 z.2 at hS
  change F.markedGradient z = particleGradient F.toFun z.1 z.2 at hF
  change G.markedGradient z = particleGradient G.toFun z.1 z.2 at hG
  change (F.markedGradient - G.markedGradient) z = F.markedGradient z - G.markedGradient z at hsub
  rw [hS, hsub, hF, hG, CoreFunction.sub_toFun,
    particleGradient_sub_of_smoothLocal F.smoothLocal G.smoothLocal]

theorem CoreFunction.markedGradient_const_zero (P : PointProcess) :
    (CoreFunction.const P 0).markedGradient = 0 := by
  let Z := CoreFunction.const P 0
  apply Lp.ext
  filter_upwards [Z.memLp_markedGradient.coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (markedCountingMeasure P)] with p hp h0
  change Z.markedGradient p = particleGradient Z.toFun p.1 p.2 at hp
  rw [hp, h0]
  simp [Z, CoreFunction.const, particleGradient]

/-- The energy in the core is one half the squared Hilbert norm of the marked gradient. -/
theorem CoreFunction.preEnergy_toReal_eq_markedGradient_norm_sq {P : PointProcess} (F : CoreFunction P) :
    (preEnergy P F.toFun).toReal = ‖F.markedGradient‖ ^ 2 / 2 := by
  have h := F.edist_markedGradient_sq (CoreFunction.const P 0)
  rw [CoreFunction.markedGradient_const_zero, edist_zero_right, ← ofReal_norm] at h
  simp only [CoreFunction.const, sub_zero] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at hr
  linarith only [hr]

theorem CoreFunction.markedGradient_add {P : PointProcess} (F G : CoreFunction P) :
    (F.add G).markedGradient = F.markedGradient + G.markedGradient := by
  rw [markedGradient, markedGradient, markedGradient,
    ← F.memLp_markedGradient.toLp_add G.memLp_markedGradient]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun p => particleGradient_add_of_smoothLocal F.smoothLocal G.smoothLocal p.1 p.2

theorem CoreFunction.markedGradient_const_mul {P : PointProcess} (F : CoreFunction P) (c : ℝ) :
    (F.const_mul c).markedGradient = c • F.markedGradient := by
  rw [markedGradient, markedGradient, ← F.memLp_markedGradient.toLp_const_smul c]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun p => particleGradient_const_mul_of_smoothLocal F.smoothLocal c p.1 p.2

/-- The exact smooth core and its gradient form a submodule of the product of the two L² spaces. -/
noncomputable def coreParticleGradientSubmodule (P : PointProcess) :
    Submodule ℝ (L2 P × Lp ℝ 2 (markedCountingMeasure P)) where
  carrier := range (fun F : CoreFunction P => (F.toL2, F.markedGradient))
  zero_mem' := ⟨CoreFunction.const P 0, by
    exact Prod.ext rfl (CoreFunction.markedGradient_const_zero P)⟩
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F.add G, Prod.ext (F.memL2.toLp_add G.memL2) (F.markedGradient_add G)⟩
  smul_mem' := by
    rintro c _ ⟨F, rfl⟩
    exact ⟨F.const_mul c, Prod.ext (F.memL2.toLp_const_smul c) (F.markedGradient_const_mul c)⟩

/-- The graph closure in the product of the configuration and marked L² spaces. -/
noncomputable def closedParticleGradientGraph (P : PointProcess) :
    Set (L2 P × Lp ℝ 2 (markedCountingMeasure P)) :=
  closure (range (fun F : CoreFunction P => (F.toL2, F.markedGradient)))

theorem closedParticleGradientGraph_eq_submodule_closure (P : PointProcess) :
    closedParticleGradientGraph P = (coreParticleGradientSubmodule P).topologicalClosure := rfl

theorem isClosed_closedParticleGradientGraph (P : PointProcess) :
    IsClosed (closedParticleGradientGraph P) := isClosed_closure

theorem mem_closedParticleGradientGraph_iff {P : PointProcess} {f : L2 P}
    {v : Lp ℝ 2 (markedCountingMeasure P)} :
    (f, v) ∈ closedParticleGradientGraph P ↔ ∃ F : ℕ → CoreFunction P,
      Tendsto (fun n => (F n).toL2) atTop (𝓝 f) ∧
      Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v) := by
  classical
  rw [closedParticleGradientGraph, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z, hz, hT⟩
    choose F hF using hz
    refine ⟨F, ?_, ?_⟩
    · have h := (continuous_fst.tendsto (f, v)).comp hT
      simpa only [Function.comp_def, ← hF] using h
    · have h := (continuous_snd.tendsto (f, v)).comp hT
      simpa only [Function.comp_def, ← hF] using h
  · rintro ⟨F, hf, hv⟩
    exact ⟨fun n => ((F n).toL2, (F n).markedGradient), fun n => mem_range_self (F n),
      hf.prodMk_nhds hv⟩

/-- The core's form-Cauchy condition follows from convergence of marked gradients. -/
theorem core_energy_cauchy_of_markedGradient_tendsto {P : PointProcess} (F : ℕ → CoreFunction P)
    {v : Lp ℝ 2 (markedCountingMeasure P)} (hv : Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
      preEnergy P ((F m).toFun - (F n).toFun) < ε := by
  intro ε hε
  have hδ : 0 < min ε (1 : ℝ≥0∞) := lt_min hε zero_lt_one
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hv.cauchySeq _ hδ
  refine ⟨k, fun m n hm hn => ?_⟩
  have hD := hk m hm n hn
  let d := edist (F m).markedGradient (F n).markedGradient
  have hd1 : d ≤ 1 := hD.le.trans (min_le_right _ _)
  calc
    preEnergy P ((F m).toFun - (F n).toFun) ≤
      2 * preEnergy P ((F m).toFun - (F n).toFun) := le_mul_of_one_le_left' (by norm_num)
    _ = d ^ 2 := ((F m).edist_markedGradient_sq (F n)).symm
    _ ≤ d := by
      rw [pow_two]
      exact (mul_le_mul_right hd1 d).trans_eq (mul_one d)
    _ < ε := hD.trans_le (min_le_left _ _)

                                                                             
                           
theorem closedEnergyGraph_iff_closedParticleGradient {P : PointProcess} (f : L2 P) (e : ℝ) :
    ClosedEnergyGraph P f e ↔ ∃ v : Lp ℝ 2 (markedCountingMeasure P),
      (f, v) ∈ closedParticleGradientGraph P ∧ e = ‖v‖ ^ 2 / 2 := by
  constructor
  · rintro ⟨F, hF, hCauchy, hE⟩
    obtain ⟨v, hv⟩ := exists_markedGradient_tendsto_of_energy_cauchy F hCauchy
    have hLim := ((hv.norm).pow (2 : ℕ)).div_const 2
    refine ⟨v, mem_closedParticleGradientGraph_iff.2 ⟨F, hF, hv⟩, ?_⟩
    simp_rw [CoreFunction.preEnergy_toReal_eq_markedGradient_norm_sq] at hE
    exact tendsto_nhds_unique hE hLim
  · rintro ⟨v, hGraph, rfl⟩
    obtain ⟨F, hF, hv⟩ := mem_closedParticleGradientGraph_iff.1 hGraph
    refine ⟨F, hF, core_energy_cauchy_of_markedGradient_tendsto F hv, ?_⟩
    simpa only [CoreFunction.preEnergy_toReal_eq_markedGradient_norm_sq] using
      ((hv.norm).pow (2 : ℕ)).div_const (2 : ℝ)

/-- For Sineβ the closed graph is single-valued. -/
theorem sineBeta_closedParticleGradient_unique (β : ℝ) (hβ : 0 < β)
    {f : L2 (sineBetaLaw β hβ)} {v w : Lp ℝ 2 (markedCountingMeasure (sineBetaLaw β hβ))}
    (hv : (f, v) ∈ closedParticleGradientGraph (sineBetaLaw β hβ))
    (hw : (f, w) ∈ closedParticleGradientGraph (sineBetaLaw β hβ)) : v = w := by
  obtain ⟨F, hF, hFv⟩ := mem_closedParticleGradientGraph_iff.1 hv
  obtain ⟨G, hG, hGw⟩ := mem_closedParticleGradientGraph_iff.1 hw
  apply sub_eq_zero.1
  apply sineBeta_zero_markedGradient_limit β hβ (fun n => (F n).sub (G n))
  · change Tendsto (fun n => ((F n).sub (G n)).toL2) atTop (𝓝 0)
    simp_rw [CoreFunction.toL2_sub]
    simpa only [sub_self] using hF.sub hG
  · simp_rw [CoreFunction.markedGradient_sub]
    exact hFv.sub hGw

/-- The single-valued closed gradient is densely defined for Sineβ. -/
theorem sineBeta_closedParticleGradient_domain_dense (β : ℝ) (hβ : 0 < β) :
    Dense {f : L2 (sineBetaLaw β hβ) | ∃ v,
      (f, v) ∈ closedParticleGradientGraph (sineBetaLaw β hβ)} := by
  apply (sineBeta_smoothCore_dense β hβ).mono
  rintro _ ⟨F, rfl⟩
  exact ⟨F.markedGradient, subset_closure (mem_range_self F)⟩

end SineBetaTailTriviality

end
