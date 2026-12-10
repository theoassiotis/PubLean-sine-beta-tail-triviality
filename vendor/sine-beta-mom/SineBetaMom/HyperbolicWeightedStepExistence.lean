module

public import SineBetaMom.HyperbolicWeightedStepDriver
public import SineBetaMom.BrownianWeightedIntegralContinuousExistence
import SineBetaMom.CJGaussianPrefixProbability
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

theorem tendstoInMeasure_divide_measurable_rv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {g Y : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hY : Measurable Y) (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun n ω => f n ω / Y ω) atTop (fun ω => g ω / Y ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((hf n).div hY).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨k,hk,hkL⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨k,hk,hkL.mono fun ω hω => hω.div_const (Y ω)⟩

private theorem measurable_hyperbolicPositiveLeftSum (c a b : ℝ) (n : ℕ) :
    Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (fun u => Real.exp (p.1 u.toNNReal-c*u)) a b n p.2) := by
  simp_rw [brownianUniformWeightedSum_eq_sum_range]
  refine Finset.measurable_sum _ fun j _ => ?_
  let t (i : ℕ) := phaseEulerUniformGrid a b n i
  have hv (u : ℝ) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.1 u.toNNReal) :=
    (ContinuousMap.measurable_eval u.toNNReal).comp measurable_fst
  have hh (u : ℝ) : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.2 u.toNNReal) :=
    (ContinuousMap.measurable_eval u.toNNReal).comp measurable_snd
  exact (Real.continuous_exp.measurable.comp ((hv (t j)).sub_const _)).mul ((hh (t (j+1))).sub (hh (t j)))

theorem hyperbolicNormalizedLeftSum_eq_forwardPair
    {P : PhaseModel} (c A : ℝ) {a b : ℝ} (hA : A ≤ a) (hab : a ≤ b) (n : ℕ)
    (ω : P.Sample) (p : OneSidedRealPath × OneSidedRealPath)
    (hp : ∀ u : ℝ≥0, (p.2 u,p.1 u) = noiseIncrement P A (A+(u:ℝ)) ω) :
    hyperbolicNormalizedLeftSum P c a b n ω =
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (fun u => Real.exp (p.1 u.toNNReal-c*u)) (a-A) (b-A) n p.2 /
          Real.exp (p.1 (a-A).toNNReal-c*(a-A)) := by
  let t := phaseEulerUniformGrid a b n
  let u := phaseEulerUniformGrid (a-A) (b-A) n
  have hu (j : ℕ) : 0 ≤ u j := (sub_nonneg.mpr hA).trans
    (by simpa only [u,phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid (sub_le_sub_right hab A) n (Nat.zero_le j))
  have hShift (j : ℕ) : A + u j = t j := by
    unfold u t phaseEulerUniformGrid
    rw [sub_sub_sub_cancel_right]
    ring
  have hpV (j : ℕ) : p.1 (u j).toNNReal = (noiseIncrement P A (t j) ω).2 := by
    have h := congrArg Prod.snd (hp (u j).toNNReal)
    rwa [Real.coe_toNNReal _ (hu j),hShift] at h
  have hpH (j : ℕ) : p.2 (u j).toNNReal = (noiseIncrement P A (t j) ω).1 := by
    have h := congrArg Prod.fst (hp (u j).toNNReal)
    rwa [Real.coe_toNNReal _ (hu j),hShift] at h
  have hpA : p.1 (a-A).toNNReal = (noiseIncrement P A a ω).2 := by
    have h := hpV 0
    simpa only [u,t,phaseEulerUniformGrid_zero] using h
  rw [brownianUniformWeightedSum_eq_sum_range,Finset.sum_div]
  unfold hyperbolicNormalizedLeftSum
  refine Finset.sum_congr rfl fun j _ => ?_
  change hyperbolicRelativeWeight P c a (t j) ω * (noiseIncrement P (t j) (t (j+1)) ω).1 =
    Real.exp (p.1 (u j).toNNReal-c*u j) *
      (p.2 (u (j+1)).toNNReal-p.2 (u j).toNNReal) / Real.exp (p.1 (a-A).toNNReal-c*(a-A))
  have hY : hyperbolicRelativeWeight P c a (t j) ω =
      Real.exp (p.1 (u j).toNNReal-c*u j) / Real.exp (p.1 (a-A).toNNReal-c*(a-A)) := by
    rw [hpV,hpA,← Real.exp_sub]
    unfold hyperbolicRelativeWeight
    congr 1
    rw [← hShift]
    change (P.noise (A+u j) ω).2 - (P.noise a ω).2 - c*(A+u j-a) =
      (P.noise (A+u j) ω).2 - (P.noise A ω).2 - c*u j -
        ((P.noise a ω).2 - (P.noise A ω).2 - c*(a-A))
    ring
  have hW : p.2 (u (j+1)).toNNReal-p.2 (u j).toNNReal = (noiseIncrement P (t j) (t (j+1)) ω).1 := by
    rw [hpH,hpH]
    change (P.noise (t (j+1)) ω).1 - (P.noise A ω).1 -
      ((P.noise (t j) ω).1 - (P.noise A ω).1) =
      (P.noise (t (j+1)) ω).1 - (P.noise (t j) ω).1
    ring
  rw [hY,hW]
  ring

/-- On an arbitrary two-sided phase model, a continuous horizontal integral
exists forward from any deterministic anchor. The continuous path is
normalized by the anchor's height. Its ordered increments obey the exact
subinterval normalized left-sum contract. -/
theorem exists_hyperbolicForwardHorizontal
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (c A : ℝ) :
    ∃ X : P.Sample → OneSidedRealPath,
      Measurable X ∧ (∀ᵐ ω ∂P.law, X ω 0 = 0) ∧
      ∀ a b, A ≤ a → a ≤ b →
        TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c a b) atTop
          (fun ω => (X ω (b-A).toNNReal-X ω (a-A).toNNReal) / hyperbolicRelativeWeight P c A a ω) := by
  obtain ⟨μ,hProb,hμ⟩ := exists_oneSidedBrownianPathLaw
  let : IsProbabilityMeasure μ := hProb
  obtain ⟨D,hD,hDEq⟩ := exists_hyperbolicForwardBrownianPair hNoise hμ A
  let g (p : OneSidedRealPath × ℝ) := Real.exp (p.1 p.2.toNNReal-c*p.2)
  have hG : Measurable g := by
    have hB' : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
      continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
    exact (Real.continuous_exp.comp (hB'.sub (continuous_snd.const_mul c))).measurable
  have hC (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    Real.continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).sub (continuous_id.const_mul c))
  obtain ⟨Z,hZ,hZ0,hZL,_⟩ := exists_brownianUniformWeightedContinuousProcess (η := μ) hμ hμ hG hC
  let X := Z ∘ D
  refine ⟨X,hZ.comp hD.measurable,hD.quasiMeasurePreserving.ae hZ0,?_⟩
  intro a b hA hab
  let l := (a-A).toNNReal
  let r := (b-A).toNNReal
  have hl : (l:ℝ) = a-A := Real.coe_toNNReal _ (sub_nonneg.mpr hA)
  have hr : (r:ℝ) = b-A := Real.coe_toNNReal _ (sub_nonneg.mpr (hA.trans hab))
  have hlr : l ≤ r := Real.toNNReal_mono (sub_le_sub_right hab A)
  let S (n : ℕ) (p : OneSidedRealPath × OneSidedRealPath) :=
    brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
      (fun u => Real.exp (p.1 u.toNNReal-c*u)) (a-A) (b-A) n p.2
  let Y (p : OneSidedRealPath × OneSidedRealPath) := Real.exp (p.1 l-c*(a-A))
  let L (p : OneSidedRealPath × OneSidedRealPath) := Z p r-Z p l
  have hSm (n : ℕ) : Measurable (S n) := measurable_hyperbolicPositiveLeftSum c (a-A) (b-A) n
  have hYm : Measurable Y := Real.continuous_exp.measurable.comp
    (((ContinuousMap.measurable_eval l).comp measurable_fst).sub_const (c*(a-A)))
  have hLm : Measurable L := ((ContinuousMap.measurable_eval r).comp hZ).sub
    ((ContinuousMap.measurable_eval l).comp hZ)
  have hL : TendstoInMeasure (μ.prod μ) S atTop L := by
    simpa only [S,L,g,hl,hr] using hZL l r hlr
  have hDiv := tendstoInMeasure_divide_measurable_rv hSm hYm hL
  have hDP := tendstoInMeasure_measurePreserving_comp hD
    (Eventually.of_forall fun n => (hSm n).div hYm) (hLm.div hYm) hDiv
  have hLeft (n : ℕ) :
      ((fun p => S n p / Y p) ∘ D) =ᵐ[P.law] hyperbolicNormalizedLeftSum P c a b n :=
    hDEq.mono fun ω hω => (hyperbolicNormalizedLeftSum_eq_forwardPair c A hA hab n ω (D ω) hω).symm
  have hRight : ((fun p => L p / Y p) ∘ D) =ᵐ[P.law]
      fun ω => (X ω (b-A).toNNReal-X ω (a-A).toNNReal) / hyperbolicRelativeWeight P c A a ω := by
    filter_upwards [hDEq] with ω hω
    have hY := congrArg Prod.snd (hω l)
    rw [hl,show A+(a-A)=a by ring] at hY
    change (D ω).1 l = (noiseIncrement P A a ω).2 at hY
    change (Z (D ω) r - Z (D ω) l) / Real.exp ((D ω).1 l - c*(a-A)) =
      (Z (D ω) r - Z (D ω) l) / Real.exp ((noiseIncrement P A a ω).2 - c*(a-A))
    rw [hY]
  exact (hDP.congr_right hRight).congr_left hLeft

/-- Every planar Brownian phase driver supplies a normalized horizontal
integral with raw-past measurable evaluations at deterministic endpoints. -/
theorem exists_hyperbolicNormalizedLeftLimit
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (c : ℝ) :
    ∃ J : ℝ → ℝ → P.Sample → ℝ, HyperbolicNormalizedLeftLimit P c J ∧
      ∀ a b, a ≤ b → @Measurable P.Sample ℝ (noisePast P b) inferInstance (J a b) := by
  classical
  have hE (a : ℝ) := exists_hyperbolicForwardHorizontal hNoise c a
  choose X hXm hX0 hXL using hE
  let L (a b : ℝ) (ω : P.Sample) := X a ω (b-a).toNNReal-X a ω 0
  have hL : HyperbolicNormalizedLeftLimit P c L := by
    intro a b hab
    have hSelf (ω : P.Sample) : hyperbolicRelativeWeight P c a a ω = 1 := by
      simp [hyperbolicRelativeWeight,noiseIncrement]
    simpa only [L,sub_self,Real.toNNReal_zero,hSelf,div_one] using hXL a a b le_rfl hab
  obtain ⟨J,hJ,hJM⟩ := exists_hyperbolicNormalizedLeftLimit_past_version hL
  exact ⟨J,hJ,fun a b hab => (hJM a b hab).1⟩

end SineBetaMom

end
