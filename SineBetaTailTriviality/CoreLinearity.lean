module

public import SineBetaTailTriviality.FormConditionalConvergence
public import SineBetaTailTriviality.LocalApproximation
public import SineBetaTailTriviality.SemigroupErgodicity
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

theorem SmoothLocal.add {F G : Configuration → ℝ} (hF : SmoothLocal F) (hG : SmoothLocal G) :
    SmoothLocal (fun γ => F γ + G γ) := by
  obtain ⟨hFb, ⟨r, hr, hFm⟩, hFs⟩ := hF
  obtain ⟨hGb, ⟨s, hs, hGm⟩, hGs⟩ := hG
  refine ⟨?_, ⟨max r s, hr.trans_le (le_max_left _ _), ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := isBounded_iff_forall_norm_le.mp hFb
    obtain ⟨d, hd⟩ := isBounded_iff_forall_norm_le.mp hGb
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨c + d, ?_⟩
    rintro _ ⟨γ, rfl⟩
    exact (norm_add_le (F γ) (G γ)).trans
      (add_le_add (hc _ (mem_range_self γ)) (hd _ (mem_range_self γ)))
  · exact (hFm.mono (regionSigma_mono (Ioo_subset_Ioo (neg_le_neg (le_max_left _ _))
      (le_max_left _ _))) le_rfl).add
      (hGm.mono (regionSigma_mono (Ioo_subset_Ioo (neg_le_neg (le_max_right _ _))
        (le_max_right _ _))) le_rfl)
  · intro t ht η hη n
    exact (hFs t ht η hη n).add (hGs t ht η hη n)

theorem SmoothLocal.const_mul {F : Configuration → ℝ} (hF : SmoothLocal F) (c : ℝ) :
    SmoothLocal (fun γ => c * F γ) := by
  obtain ⟨hFb, ⟨r, hr, hFm⟩, hFs⟩ := hF
  refine ⟨?_, ⟨r, hr, hFm.const_mul c⟩, ?_⟩
  · obtain ⟨d, hd⟩ := isBounded_iff_forall_norm_le.mp hFb
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖c‖ * d, ?_⟩
    rintro _ ⟨γ, rfl⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hd _ (mem_range_self γ)) (norm_nonneg _)
  · intro t ht η hη n
    exact contDiffOn_const.mul (hFs t ht η hη n)

theorem particleGradient_add_of_smoothLocal {F G : Configuration → ℝ}
    (hF : SmoothLocal F) (hG : SmoothLocal G) (γ : Configuration) (x : ℝ) :
    particleGradient (fun ξ => F ξ + G ξ) γ x = particleGradient F γ x + particleGradient G γ x := by
  unfold particleGradient
  exact ((hF.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt.add
    (hG.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt).deriv

theorem particleGradient_const_mul_of_smoothLocal {F : Configuration → ℝ}
    (hF : SmoothLocal F) (c : ℝ) (γ : Configuration) (x : ℝ) :
    particleGradient (fun ξ => c * F ξ) γ x = c * particleGradient F γ x := by
  unfold particleGradient
  exact ((hF.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt.const_mul c).deriv

theorem preEnergy_const_mul_of_smoothLocal {P : PointProcess} {F : Configuration → ℝ}
    (hF : SmoothLocal F) (c : ℝ) :
    preEnergy P (fun γ => c * F γ) = ENNReal.ofReal (c ^ 2) * preEnergy P F := by
  unfold preEnergy
  simp_rw [particleGradient_const_mul_of_smoothLocal hF c, sq_abs, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg c), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

/-- The square bound used to show closure of the core under addition. -/
theorem preEnergy_add_le_of_smoothLocal {P : PointProcess} {F G : Configuration → ℝ}
    (hF : SmoothLocal F) (hG : SmoothLocal G) :
    preEnergy P (fun γ => F γ + G γ) ≤ 2 * (preEnergy P F + preEnergy P G) := by
  let eF := fun γ => ∫⁻ x, ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure
  let eG := fun γ => ∫⁻ x, ENNReal.ofReal (|particleGradient G γ x| ^ 2) ∂γ.measure
  have hInner (γ : Configuration) :
      (∫⁻ x, ENNReal.ofReal (|particleGradient (fun ξ => F ξ + G ξ) γ x| ^ 2) ∂γ.measure) ≤
        2 * (eF γ + eG γ) := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (|particleGradient F γ x| ^ 2)) := by
      intro s hs
      change MeasurableSet ((Prod.mk γ : ℝ → Configuration × ℝ) ⁻¹'
        ((fun z : Configuration × ℝ => ENNReal.ofReal (|particleGradient F z.1 z.2| ^ 2)) ⁻¹' s))
      exact measurable_prodMk_left ((SmoothLocal.measurable_particleEnergyDensity (F := F) hF) hs)
    change _ ≤ 2 * ((∫⁻ x, ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure) +
      ∫⁻ x, ENNReal.ofReal (|particleGradient G γ x| ^ 2) ∂γ.measure)
    rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (|particleGradient (fun ξ => F ξ + G ξ) γ x| ^ 2) ≤
      2 * (ENNReal.ofReal (|particleGradient F γ x| ^ 2) +
        ENNReal.ofReal (|particleGradient G γ x| ^ 2))
    rw [particleGradient_add_of_smoothLocal hF hG, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simp only [sq_abs]
    nlinarith only [sq_nonneg (particleGradient F γ x - particleGradient G γ x)]
  unfold preEnergy
  apply le_trans (mul_le_mul_right (lintegral_mono hInner) _)
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    lintegral_add_left hF.measurable_particleEnergy]
  change (2 : ℝ≥0∞)⁻¹ * (2 * ((∫⁻ γ, eF γ ∂(P : Measure Configuration)) +
    ∫⁻ γ, eG γ ∂(P : Measure Configuration))) ≤ 2 * ((2 : ℝ≥0∞)⁻¹ *
      (∫⁻ γ, eF γ ∂(P : Measure Configuration)) + (2 : ℝ≥0∞)⁻¹ *
      ∫⁻ γ, eG γ ∂(P : Measure Configuration))
  ring_nf
  exact le_rfl

/-- Addition remains in the same finite-energy core. -/
noncomputable def CoreFunction.add {P : PointProcess} (F G : CoreFunction P) : CoreFunction P where
  toFun := fun γ => F.toFun γ + G.toFun γ
  smoothLocal := F.smoothLocal.add G.smoothLocal
  memL2 := F.memL2.add G.memL2
  finiteEnergy := (preEnergy_add_le_of_smoothLocal F.smoothLocal G.smoothLocal).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨F.finiteEnergy, G.finiteEnergy⟩))

/-- Scalar multiplication remains in the same finite-energy core. -/
noncomputable def CoreFunction.const_mul {P : PointProcess} (c : ℝ) (F : CoreFunction P) : CoreFunction P where
  toFun := fun γ => c * F.toFun γ
  smoothLocal := F.smoothLocal.const_mul c
  memL2 := F.memL2.const_mul c
  finiteEnergy := by
    rw [preEnergy_const_mul_of_smoothLocal F.smoothLocal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top F.finiteEnergy

/-- Constants belong to the finite-energy core. -/
noncomputable def CoreFunction.const (P : PointProcess) (c : ℝ) : CoreFunction P where
  toFun := fun _ => c
  smoothLocal := by
    refine ⟨?_, ⟨1, zero_lt_one, measurable_const⟩, ?_⟩
    · exact Bornology.isBounded_singleton.subset (fun _ ⟨_, h⟩ => h.symm)
    · intro t _ η _ n
      exact contDiffOn_const
  memL2 := memLp_const c
  finiteEnergy := by simp [preEnergy_const]

/-- The image of the exact core in L² is a real submodule. -/
def coreL2Submodule (P : PointProcess) : Submodule ℝ (L2 P) where
  carrier := {f | ∃ F : CoreFunction P, F.memL2.toLp F.toFun = f}
  zero_mem' := ⟨CoreFunction.const P 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F.add G, F.memL2.toLp_add G.memL2⟩
  smul_mem' := by
    rintro c _ ⟨F, rfl⟩
    exact ⟨F.const_mul c, F.memL2.toLp_const_smul c⟩

end SineBetaTailTriviality

end
