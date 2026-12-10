module

public import SineBetaMom.PhaseEulerUniform
public import SineBetaMom.PhaseNoiseMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

/-- Absolute height for a planar phase driver whose second coordinate is vertical. -/
noncomputable def hyperbolicStepHeight (P : PhaseModel) (c s : ℝ) (ω : P.Sample) : ℝ :=
  Real.exp ((P.noise s ω).2 - c*s)

/-- The height relative to a deterministic earlier time uses only the
vertical increment. This is valid at negative times as well. -/
noncomputable def hyperbolicRelativeWeight (P : PhaseModel) (c a s : ℝ) (ω : P.Sample) : ℝ :=
  Real.exp ((noiseIncrement P a s ω).2 - c*(s-a))

theorem hyperbolicRelativeWeight_eq_div (P : PhaseModel) (c a s : ℝ) (ω : P.Sample) :
    hyperbolicRelativeWeight P c a s ω = hyperbolicStepHeight P c s ω / hyperbolicStepHeight P c a ω := by
  unfold hyperbolicRelativeWeight hyperbolicStepHeight
  rw [← Real.exp_sub]
  congr 1
  change (P.noise s ω).2 - (P.noise a ω).2 - c*(s-a) = _
  ring

theorem measurable_hyperbolicRelativeWeight_past (P : PhaseModel) (c : ℝ) {a s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) :
    @Measurable P.Sample ℝ (noisePast P t) inferInstance (hyperbolicRelativeWeight P c a s) :=
  Real.continuous_exp.measurable.comp
    ((measurable_noiseIncrement_past P has hst).snd.sub_const (c*(s-a)))

/-- The ordinary horizontal left sum divided by the height at its
initial time. Its integrand depends only on increments since that time. -/
noncomputable def hyperbolicNormalizedLeftSum (P : PhaseModel) (c a b : ℝ) (n : ℕ)
    (ω : P.Sample) : ℝ :=
  let t := phaseEulerUniformGrid a b n
  ∑ j ∈ Finset.range n,
    hyperbolicRelativeWeight P c a (t j) ω * (noiseIncrement P (t j) (t (j+1)) ω).1

/-- The exact normalized horizontal left-sum contract on ordered compact intervals. -/
def HyperbolicNormalizedLeftLimit (P : PhaseModel) (c : ℝ)
    (J : ℝ → ℝ → P.Sample → ℝ) : Prop :=
  ∀ a b, a ≤ b → TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c a b) atTop (J a b)

theorem measurable_hyperbolicNormalizedLeftSum_past (P : PhaseModel) (c : ℝ)
    {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) (n : ℕ) :
    @Measurable P.Sample ℝ (noisePast P t) inferInstance (hyperbolicNormalizedLeftSum P c a b n) := by
  let τ := phaseEulerUniformGrid a b n
  have hτ := monotone_phaseEulerUniformGrid hab n
  let _ : MeasurableSpace P.Sample := noisePast P t
  unfold hyperbolicNormalizedLeftSum
  refine Finset.measurable_sum _ fun j hj => ?_
  have hn : 0 < n := Nat.zero_lt_of_lt (Finset.mem_range.mp hj)
  have hjn : j+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have ha : a ≤ τ j := by simpa only [τ, phaseEulerUniformGrid_zero] using hτ (Nat.zero_le j)
  have ht : τ (j+1) ≤ t :=
    ((hτ hjn).trans_eq (phaseEulerUniformGrid_last a b hn)).trans hbt
  exact (measurable_hyperbolicRelativeWeight_past P c ha ((hτ (Nat.le_succ j)).trans ht)).mul
    (measurable_noiseIncrement_past P (hτ (Nat.le_succ j)) ht).fst

/-- A normalized horizontal limit has a raw-past measurable version at
each deterministic endpoint. The original convergence in probability is preserved. -/
theorem exists_hyperbolicNormalizedLeftLimit_past_version
    {P : PhaseModel} {c : ℝ} {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P c J) :
    ∃ K : ℝ → ℝ → P.Sample → ℝ, HyperbolicNormalizedLeftLimit P c K ∧
      ∀ a b, a ≤ b →
        @Measurable P.Sample ℝ (noisePast P b) inferInstance (K a b) ∧ (K a b =ᵐ[P.law] J a b) := by
  classical
  have hVersion (a b : ℝ) (hab : a ≤ b) :
      ∃ K : P.Sample → ℝ, @Measurable P.Sample ℝ (noisePast P b) inferInstance K ∧ (K =ᵐ[P.law] J a b) := by
    obtain ⟨k,_,hk⟩ := (hJ a b hab).exists_seq_tendsto_ae
    let K (ω : P.Sample) := limUnder atTop (fun n => hyperbolicNormalizedLeftSum P c a b (k n) ω)
    refine ⟨K,?_,hk.mono fun _ h => h.limUnder_eq⟩
    let _ : MeasurableSpace P.Sample := noisePast P b
    exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (measurable_hyperbolicNormalizedLeftSum_past P c hab le_rfl (k n)).stronglyMeasurable).measurable
  choose L hL hEq using hVersion
  let K (a b : ℝ) (ω : P.Sample) := if h : a ≤ b then L a b h ω else 0
  have hK (a b : ℝ) (hab : a ≤ b) : K a b = L a b hab := by
    funext ω
    simp only [K,dite_eq_left hab]
  refine ⟨K,?_,?_⟩
  · intro a b hab
    rw [hK a b hab]
    exact (hJ a b hab).congr_right (hEq a b hab).symm
  · intro a b hab
    rw [hK a b hab]
    exact ⟨hL a b hab,hEq a b hab⟩

/-- The error in replacing a normalized horizontal integral by the bare
horizontal Brownian increment of the same interval. -/
noncomputable def hyperbolicWeightedStepError (P : PhaseModel)
    (J : ℝ → ℝ → P.Sample → ℝ) (a b : ℝ) (ω : P.Sample) : ℝ :=
  J a b ω - (noiseIncrement P a b ω).1

/-- A uniform linear bound for the mean square of the relative weight
minus one, at time differences at most (T). -/
noncomputable def hyperbolicRelativeWeightMomentBound (c T : ℝ) : ℝ :=
  |2-2*c| *Real.exp (|2-2*c| *T) + 2*(|1/2-c| *Real.exp (|1/2-c| *T))

theorem hyperbolicRelativeWeightMomentBound_nonneg (c T : ℝ) :
    0 ≤ hyperbolicRelativeWeightMomentBound c T := by
  unfold hyperbolicRelativeWeightMomentBound
  positivity

private theorem abs_exp_mul_sub_one_le (q h T : ℝ) (hh : 0 ≤ h) (hT : h ≤ T) :
    |Real.exp (q*h) - 1| ≤ (|q| *Real.exp (|q| *T))*h := by
  have hD (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (q*v)) (q*Real.exp (q*u)) u := by
    have hlin : HasDerivAt (fun v : ℝ => q*v) q u := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul q
    simpa only [mul_comm (Real.exp (q*u)) q] using hlin.exp
  have hBound (u : ℝ) (hu : u ∈ Icc (0:ℝ) h) :
      ‖q*Real.exp (q*u)‖ ≤ |q| *Real.exp (|q| *T) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self q) hu.1).trans
      (mul_le_mul_of_nonneg_left (hu.2.trans hT) (abs_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := h) (fun u _ => (hD u).hasDerivWithinAt)
    (fun u hu => hBound u ⟨hu.1,hu.2.le⟩) h ⟨hh,le_rfl⟩
  simpa only [Real.norm_eq_abs,mul_zero,Real.exp_zero,sub_zero] using h

theorem integrable_hyperbolicRelativeWeight_power {P : PhaseModel}
    (hNoise : IsBrownianNoise P) {a s : ℝ} (has : a ≤ s) (c : ℝ) (k : ℕ) :
    Integrable (fun ω => (hyperbolicRelativeWeight P c a s ω)^k) P.law := by
  let Z (ω : P.Sample) := (noiseIncrement P a s ω).2
  have hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal (s-a))) P.law :=
    (noiseIncrement_coordinate_hasLaw hNoise has).2
  have hI : Integrable (fun ω => Real.exp ((k:ℝ)*Z ω)) P.law :=
    hZ.integrable_fun_comp (integrable_exp_mul_gaussianReal (k:ℝ))
  convert hI.const_mul (Real.exp (-(k:ℝ)*c*(s-a))) using 1
  ext ω
  unfold hyperbolicRelativeWeight
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  unfold Z
  congr 1
  ring

theorem integral_hyperbolicRelativeWeight_power {P : PhaseModel}
    (hNoise : IsBrownianNoise P) {a s : ℝ} (has : a ≤ s) (c : ℝ) (k : ℕ) :
    (∫ ω, (hyperbolicRelativeWeight P c a s ω)^k ∂P.law) =
      Real.exp ((((k:ℝ)^2)/2-(k:ℝ)*c)*(s-a)) := by
  let Z (ω : P.Sample) := (noiseIncrement P a s ω).2
  have hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal (s-a))) P.law :=
    (noiseIncrement_coordinate_hasLaw hNoise has).2
  have hMoment := mgf_gaussianReal hZ (k:ℝ)
  unfold mgf at hMoment
  rw [zero_mul,zero_add, Real.coe_toNNReal _ (sub_nonneg.mpr has)] at hMoment
  have hEq (ω : P.Sample) : (hyperbolicRelativeWeight P c a s ω)^k =
      Real.exp (-(k:ℝ)*c*(s-a)) * Real.exp ((k:ℝ)*Z ω) := by
    unfold hyperbolicRelativeWeight
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    unfold Z
    congr 1
    ring
  simp_rw [hEq]
  rw [integral_const_mul, hMoment, ← Real.exp_add]
  congr 1
  ring

theorem memLp_hyperbolicRelativeWeight {P : PhaseModel}
    (hNoise : IsBrownianNoise P) {a s : ℝ} (has : a ≤ s) (c : ℝ) :
    MemLp (hyperbolicRelativeWeight P c a s) 2 P.law := by
  have hM := (measurable_hyperbolicRelativeWeight_past P c has le_rfl).mono
    (noisePast_le_space hNoise s) le_rfl
  exact (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
    (integrable_hyperbolicRelativeWeight_power hNoise has c 2)

theorem integral_hyperbolicRelativeWeight_sub_one_sq_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {a s T : ℝ} (has : a ≤ s) (hT : s-a ≤ T) (c : ℝ) :
    (∫ ω, (hyperbolicRelativeWeight P c a s ω - 1)^2 ∂P.law) ≤
      hyperbolicRelativeWeightMomentBound c T * (s-a) := by
  let h := s-a
  have hh : 0 ≤ h := sub_nonneg.mpr has
  let Y := hyperbolicRelativeWeight P c a s
  have hI₁ : Integrable Y P.law := by
    simpa only [pow_one] using integrable_hyperbolicRelativeWeight_power hNoise has c 1
  have hI₂ := integrable_hyperbolicRelativeWeight_power hNoise has c 2
  have hAux : Integrable (fun ω => Y ω^2-2*Y ω) P.law := hI₂.sub (hI₁.const_mul 2)
  have hSub (ω : P.Sample) : (Y ω-1)^2 = Y ω^2-2*Y ω+1 := by ring
  have hE₁ : (∫ ω, Y ω ∂P.law) = Real.exp ((1/2-c)*h) := by
    simpa [Y,h] using integral_hyperbolicRelativeWeight_power hNoise has c 1
  have hE₂ : (∫ ω, Y ω^2 ∂P.law) = Real.exp ((2-2*c)*h) := by
    have he := integral_hyperbolicRelativeWeight_power hNoise has c 2
    norm_num at he
    change (∫ ω, Y ω^2 ∂P.law) = Real.exp ((2-2*c)*h)
    exact he
  change (∫ ω, (Y ω-1)^2 ∂P.law) ≤ _
  simp_rw [hSub]
  rw [integral_add hAux (integrable_const (1:ℝ)), integral_sub hI₂ (hI₁.const_mul 2),
    integral_const_mul,hE₁,hE₂]
  have hI : (∫ _ω : P.Sample, (1:ℝ) ∂P.law) = 1 := by simp
  rw [hI]
  have ha := abs_exp_mul_sub_one_le (2-2*c) h T hh hT
  have hb := abs_exp_mul_sub_one_le (1/2-c) h T hh hT
  unfold hyperbolicRelativeWeightMomentBound
  change _ ≤ _ * h
  linarith only [ha,hb,le_abs_self (Real.exp ((2-2*c)*h)-1),neg_le_abs (Real.exp ((1/2-c)*h)-1)]

end SineBetaMom

end
