module

public import SineBetaTailTriviality.Statements
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- A constant observable has no one-particle derivative. -/
theorem preEnergy_const (P : PointProcess) (c : ℝ) : preEnergy P (fun _ => c) = 0 := by
  simp [preEnergy, particleGradient]

                                                                                         
theorem closedEnergyGraph_const (P : PointProcess) (c : ℝ) :
    ClosedEnergyGraph P (Lp.const 2 (P : Measure Configuration) c) 0 := by
  let F : CoreFunction P := {
    toFun := fun _ => c
    smoothLocal := by
      refine ⟨?_, ⟨1, zero_lt_one, measurable_const⟩, ?_⟩
      · exact Bornology.isBounded_singleton.subset (fun _ ⟨_, h⟩ => h.symm)
      · intro s _ η _ n
        exact contDiffOn_const
    memL2 := memLp_const c
    finiteEnergy := by simp [preEnergy_const] }
  refine ⟨fun _ => F, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds
  · intro ε hε
    refine ⟨0, fun _ _ _ _ => ?_⟩
    change preEnergy P (fun _ => c - c) < ε
    simpa [preEnergy_const] using hε
  · simp [F, preEnergy_const]

namespace PaperSemigroup

variable {P : PointProcess} (T : PaperSemigroup P)

private theorem norm_apply_antitone (f : L2 P) : Antitone (fun t => ‖T.apply t f‖) := by
  intro s t hst
  have h := T.contraction (t - s) (T.apply s f)
  rwa [← T.add, tsub_add_cancel_of_le hst] at h

private theorem inner_apply_double (t : ℝ≥0) (f : L2 P) :
    inner ℝ f (T.apply (t + t) f) = ‖T.apply t f‖ ^ 2 := by
  rw [T.add, ← T.symmetric, real_inner_self_eq_norm_sq]

private theorem inner_apply_half (t : ℝ≥0) (f : L2 P) :
    inner ℝ f (T.apply t f) = ‖T.apply (t / 2) f‖ ^ 2 := by
  have ht : t / 2 + t / 2 = t := by
    apply NNReal.coe_injective
    push_cast
    ring
  simpa only [ht] using T.inner_apply_double (t / 2) f

/-- The norm drop dominates the squared displacement for a positive contraction. -/
theorem norm_sub_apply_sq_le (t : ℝ≥0) (f : L2 P) :
    ‖f - T.apply t f‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖T.apply t f‖ ^ 2 := by
  have hHalf : t / 2 ≤ t := div_le_self (by positivity) (by norm_num)
  have hNorm := T.norm_apply_antitone f hHalf
  have hSq : ‖T.apply t f‖ ^ 2 ≤ ‖T.apply (t / 2) f‖ ^ 2 := by
    gcongr
  rw [norm_sub_sq_real, T.inner_apply_half]
  linarith

private noncomputable def formDefect (f : L2 P) (t : ℝ≥0) : ℝ :=
  inner ℝ (f - T.apply t f) f

private theorem formDefect_nonneg (f : L2 P) (t : ℝ≥0) : 0 ≤ T.formDefect f t := by
  rw [formDefect, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm f (T.apply t f),
    T.inner_apply_half]
  have hh := T.contraction (t / 2) f
  nlinarith [norm_nonneg (T.apply (t / 2) f), norm_nonneg f]

private theorem formDefect_double_le (f : L2 P) (t : ℝ≥0) :
    T.formDefect f (t + t) ≤ 2 * T.formDefect f t := by
  have hnorm := sq_nonneg ‖f - T.apply t f‖
  rw [norm_sub_sq_real] at hnorm
  simp only [formDefect, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm f (T.apply (t + t) f), T.inner_apply_double, real_inner_comm f (T.apply t f)]
  linarith

/-- A unit-time fixed vector belongs to the closed form domain with zero energy. -/
theorem closedEnergyGraph_zero_of_apply_one_eq (f : L2 P) (hf : T.apply 1 f = f) :
    ClosedEnergyGraph P f 0 := by
  apply (T.realizesForm f 0).2
  have hNear : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ≥0) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hEq : (fun t : ℝ≥0 => inner ℝ (f - T.apply t f) f / (t : ℝ))
      =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
    filter_upwards [hNear] with t ht
    have hLower := T.norm_apply_antitone f ht.le
    change ‖T.apply 1 f‖ ≤ ‖T.apply t f‖ at hLower
    rw [hf] at hLower
    have hNorm : ‖T.apply t f‖ = ‖f‖ := le_antisymm (T.contraction t f) hLower
    have hZero := T.norm_sub_apply_sq_le t f
    rw [hNorm, sub_self] at hZero
    have hFixed : T.apply t f = f := by
      have hp : ‖f - T.apply t f‖ = 0 := by nlinarith [norm_nonneg (f - T.apply t f)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hp)).symm
    simp [hFixed]
  exact tendsto_const_nhds.congr' hEq.symm

/-- A vector of zero closed form energy is fixed at every time. The doubling
inequality yields a bound by the diagonal form limit along positive dyadic times. -/
theorem apply_eq_of_closedEnergyGraph_zero (f : L2 P) (hf : ClosedEnergyGraph P f 0)
    (t : ℝ≥0) : T.apply t f = f := by
  by_cases ht : t = 0
  · simpa only [ht] using T.atZero f
  have htpos : 0 < t := pos_iff_ne_zero.mpr ht
  let step : ℕ → ℝ≥0 := fun n => t * (1 / 2) ^ n
  have hStepPos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  have hStepDouble (n : ℕ) : step (n + 1) + step (n + 1) = step n := by
    apply NNReal.coe_injective
    push_cast [step, pow_succ]
    ring
  have hStepLimit : Tendsto step atTop (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [step] using
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 : ℝ≥0) / 2 < 1 by norm_num)).const_mul t
    · exact Eventually.of_forall hStepPos
  have hDefectBound (n : ℕ) : T.formDefect f t ≤ (2 : ℝ) ^ n * T.formDefect f (step n) := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
        calc
          _ ≤ (2 : ℝ) ^ n * T.formDefect f (step n) := ih
          _ = (2 : ℝ) ^ n * T.formDefect f (step (n + 1) + step (n + 1)) := by
            rw [hStepDouble]
          _ ≤ (2 : ℝ) ^ n * (2 * T.formDefect f (step (n + 1))) :=
            mul_le_mul_of_nonneg_left (T.formDefect_double_le f _) (by positivity)
          _ = _ := by rw [pow_succ, mul_assoc]
  have hStepScale (n : ℕ) : (2 : ℝ) ^ n * (step n : ℝ) = t := by
    change (2 : ℝ) ^ n * ((t * (1 / 2) ^ n : ℝ≥0) : ℝ) = (t : ℝ)
    push_cast
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hDefectScaled (n : ℕ) : T.formDefect f t ≤
      (t : ℝ) * (T.formDefect f (step n) / (step n : ℝ)) := by
    have hStepNe : (step n : ℝ) ≠ 0 := by exact_mod_cast (hStepPos n).ne'
    rw [← hStepScale n, mul_assoc, mul_div_cancel₀ _ hStepNe]
    exact hDefectBound n
  have hScaledLimit : Tendsto (fun n =>
      (t : ℝ) * (T.formDefect f (step n) / (step n : ℝ))) atTop (𝓝 0) := by
    simpa only [formDefect, Function.comp_def, mul_zero] using
      (((T.realizesForm f 0).1 hf).comp hStepLimit).const_mul (t : ℝ)
  have hDefectZero := le_antisymm (ge_of_tendsto hScaledLimit (Eventually.of_forall hDefectScaled))
    (T.formDefect_nonneg f t)
  have hc := T.contraction t f
  have hNormSq : ‖T.apply t f‖ ^ 2 ≤ ‖f‖ ^ 2 := by gcongr
  have hDisplacement : ‖f - T.apply t f‖ ^ 2 ≤ 2 * T.formDefect f t := by
    rw [norm_sub_sq_real, formDefect, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm f]
    linarith
  rw [hDefectZero, mul_zero] at hDisplacement
  have hNormZero : ‖f - T.apply t f‖ = 0 := by nlinarith [norm_nonneg (f - T.apply t f)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hNormZero)).symm

/-- Every semigroup satisfying the form relation conserves constants. -/
theorem apply_const (t : ℝ≥0) (c : ℝ) :
    T.apply t (Lp.const 2 (P : Measure Configuration) c) = Lp.const 2 (P : Measure Configuration) c :=
  T.apply_eq_of_closedEnergyGraph_zero _ (closedEnergyGraph_const P c) t

private theorem tendsto_apply_sub_apply_one (f : L2 P) :
    Tendsto (fun t => T.apply t (f - T.apply 1 f)) atTop (𝓝 0) := by
  let orbitNorm : ℝ≥0 → ℝ := fun t => ‖T.apply t f‖ ^ 2
  have hDecreasing : Antitone orbitNorm := by
    intro s t hst
    have hs := T.norm_apply_antitone f hst
    dsimp [orbitNorm]
    gcongr
  have hBelow : BddBelow (range orbitNorm) := ⟨0, fun _ ⟨t, ht⟩ => ht ▸ sq_nonneg _⟩
  have hLimit := tendsto_atTop_ciInf hDecreasing hBelow
  have hShift : Tendsto (fun t : ℝ≥0 => t + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_id
  have hDifference : Tendsto (fun t : ℝ≥0 => orbitNorm t - orbitNorm (t + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using hLimit.sub (hLimit.comp hShift)
  have hNormBound (t : ℝ≥0) : ‖T.apply t (f - T.apply 1 f)‖ ^ 2 ≤
      orbitNorm t - orbitNorm (t + 1) := by
    simpa only [orbitNorm, map_sub, ← T.add, add_comm] using
      T.norm_sub_apply_sq_le 1 (T.apply t f)
  have hSqLimit : Tendsto (fun t => ‖T.apply t (f - T.apply 1 f)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDifference
      (fun _ => sq_nonneg _) hNormBound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hSqLimit

private theorem tendsto_apply_of_mem_closure_range (f : L2 P)
    (hf : f ∈ closure ((LinearMap.range
      ((1 : L2 P →L[ℝ] L2 P) - T.apply 1).toLinearMap : Submodule ℝ (L2 P)) : Set (L2 P))) :
    Tendsto (fun t => T.apply t f) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨x, rfl⟩ := hg
  have hRange := T.tendsto_apply_sub_apply_one x
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hRange (ε / 2) (half_pos hε)
  refine ⟨N, fun t ht => ?_⟩
  have hContraction := T.contraction t
    (f - ((1 : L2 P →L[ℝ] L2 P) - T.apply 1) x)
  have hDist : dist (T.apply t f) (T.apply t (x - T.apply 1 x)) ≤ dist f (x - T.apply 1 x) := by
    simpa only [sub_apply, one_apply_eq_self, map_sub,
      dist_eq_norm] using hContraction
  have hfg' : dist f (x - T.apply 1 x) < ε / 2 := by simpa using hfg
  have hNear := (dist_triangle (T.apply t f) (T.apply t (x - T.apply 1 x)) 0).trans
    (add_le_add_left hDist _)
  linarith [hN t ht]

private theorem range_one_sub_orthogonal (T : PaperSemigroup P) :
    (LinearMap.range ((1 : L2 P →L[ℝ] L2 P) - T.apply 1).toLinearMap)ᗮ =
      LinearMap.ker ((1 : L2 P →L[ℝ] L2 P) - T.apply 1).toLinearMap := by
  let B : L2 P →L[ℝ] L2 P := 1 - T.apply 1
  have hSym (f g : L2 P) : inner ℝ (B f) g = inner ℝ f (B g) := by
    simp only [B, sub_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, T.symmetric]
  change (LinearMap.range B.toLinearMap)ᗮ = LinearMap.ker B.toLinearMap
  ext f
  constructor
  · intro hf
    have h := (Submodule.mem_orthogonal _ _).mp hf (B (B f)) ⟨B f, rfl⟩
    rw [hSym, real_inner_self_eq_norm_sq] at h
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  · intro hf
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨g, rfl⟩
    change inner ℝ (B g) f = 0
    rw [hSym, show B f = 0 from hf, inner_zero_right]

private theorem mean_sub_const (f : L2 P) :
    ∫ γ, (f - Lp.const 2 (P : Measure Configuration)
      (∫ z, f z ∂(P : Measure Configuration))) γ ∂(P : Measure Configuration) = 0 := by
  let μ := (P : Measure Configuration)
  let c := ∫ z, f z ∂μ
  have hAE : (f - Lp.const 2 μ c : L2 P) =ᵐ[μ] (fun z => f z - c) := by
    filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ c), Lp.coeFn_const (p := 2) (μ := μ) (c := c)]
      with z hSub hConst
    simpa [hConst] using hSub
  rw [integral_congr_ae hAE, integral_sub ((Lp.memLp f).integrable (by norm_num)) (integrable_const _),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact sub_self _

private theorem inner_const_eq_mul_mean (c : ℝ) (f : L2 P) :
    inner ℝ (Lp.const 2 (P : Measure Configuration) c) f =
      c * ∫ γ, f γ ∂(P : Measure Configuration) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := (P : Measure Configuration)) (c := c)] with γ hγ
  rw [Real.inner_apply, hγ, Function.const_apply]

end PaperSemigroup

                                                                               
                                                                                
theorem l2Ergodic_of_formIrreducible {P : PointProcess} (T : PaperSemigroup P)
    (hIrred : FormIrreducible P) : L2Ergodic T := by
  intro f
  let μ := (P : Measure Configuration)
  let m := Lp.const 2 μ (∫ γ, f γ ∂μ)
  let B : L2 P →L[ℝ] L2 P := 1 - T.apply 1
  have hOrtho : f - m ∈ (LinearMap.ker B.toLinearMap)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro g hg
    have hg' : T.apply 1 g = g := by
      have h : B g = 0 := hg
      exact (sub_eq_zero.mp h).symm
    obtain ⟨c, rfl⟩ := hIrred g (T.closedEnergyGraph_zero_of_apply_one_eq g hg')
    rw [PaperSemigroup.inner_const_eq_mul_mean, PaperSemigroup.mean_sub_const, mul_zero]
  have hClosure : f - m ∈ closure ((LinearMap.range B.toLinearMap : Submodule ℝ (L2 P)) : Set (L2 P)) := by
    rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe,
      ← Submodule.orthogonal_orthogonal_eq_closure, T.range_one_sub_orthogonal]
    exact hOrtho
  have hCentered := T.tendsto_apply_of_mem_closure_range (f - m) hClosure
  have hm : Tendsto (fun _ : ℝ≥0 => m) atTop (𝓝 m) := tendsto_const_nhds
  have hRestore : (fun t => T.apply t (f - m) + m) = fun t => T.apply t f := by
    funext t
    have hFixed : T.apply t m = m := T.apply_const t _
    rw [map_sub, hFixed, sub_add_cancel]
  simpa only [hRestore, zero_add] using hCentered.add hm

/-- Strong convergence to the mean also implies zero-energy form irreducibility. -/
theorem formIrreducible_of_l2Ergodic {P : PointProcess} (T : PaperSemigroup P)
    (hErgodic : L2Ergodic T) : FormIrreducible P := by
  intro f hf
  refine ⟨∫ γ, f γ ∂(P : Measure Configuration), ?_⟩
  have hConst : Tendsto (fun t => T.apply t f) atTop (𝓝 f) := by
    simpa only [T.apply_eq_of_closedEnergyGraph_zero f hf] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => f) atTop (𝓝 f))
  exact tendsto_nhds_unique hConst (hErgodic f)

/-- The exact Corollary 1.3 after construction and irreducibility of the Sineβ form. -/
theorem corollary_1_3_of_formIrreducible
    (hSemigroup : ∀ (β : ℝ) (hβ : 0 < β), Nonempty (PaperSemigroup (sineBetaLaw β hβ)))
    (hIrred : ∀ (β : ℝ) (hβ : 0 < β), FormIrreducible (sineBetaLaw β hβ)) : corollary_1_3 :=
  fun β hβ => ⟨hSemigroup β hβ, hIrred β hβ, fun T => l2Ergodic_of_formIrreducible T (hIrred β hβ)⟩

end SineBetaTailTriviality

end
