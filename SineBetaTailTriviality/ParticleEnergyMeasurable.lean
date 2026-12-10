module

public import SineBetaTailTriviality.Dirichlet
public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.ConfigurationVague
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The multiplicity is jointly measurable in the configuration and the site. -/
theorem measurable_particleMultiplicity :
    Measurable (fun p : Configuration × ℝ => p.1.measure {p.2}) := by
  let κ : Kernel (Configuration × ℝ) ℝ := countingKernel.comap Prod.fst measurable_fst
  let D : Set ((Configuration × ℝ) × ℝ) := {p | p.2 = p.1.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hD

private theorem dirac_le_measure_of_occupied (γ : Configuration) (x : ℝ)
    (hx : 1 ≤ γ.measure {x}) : Measure.dirac x ≤ γ.measure := by
  apply Measure.le_iff.mpr
  intro S hS
  by_cases h : x ∈ S
  · rw [Measure.dirac_apply_of_mem h]
    exact hx.trans (measure_mono (singleton_subset_iff.mpr h))
  · simp [Measure.dirac_apply' _ hS, h]

/-- Removal of one copy at an occupied site is Borel in both variables. -/
theorem measurable_removeParticle : Measurable (fun p : Configuration × ℝ => removeParticle p.1 p.2) := by
  apply Configuration.measurable_of_measure
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hOccupied : MeasurableSet {p : Configuration × ℝ | 1 ≤ p.1.measure {p.2}} :=
    measurableSet_le measurable_const measurable_particleMultiplicity
  have hγ : Measurable (fun p : Configuration × ℝ => p.1.measure S) :=
    (Configuration.measurable_apply hS).comp measurable_fst
  have hx : Measurable (fun p : Configuration × ℝ => Measure.dirac p.2 S) :=
    (Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp measurable_snd)
  have hBranch : (fun p : Configuration × ℝ => (removeParticle p.1 p.2).measure S) =
      fun p => if 1 ≤ p.1.measure {p.2} then p.1.measure S - Measure.dirac p.2 S else p.1.measure S := by
    funext p
    by_cases h : 1 ≤ p.1.measure {p.2}
    · rw [ite_eq_left h]
      have hEval : (removeParticle p.1 p.2).measure = p.1.measure - Measure.dirac p.2 := by
        simp [removeParticle, h]
      rw [hEval, Measure.sub_apply hS (dirac_le_measure_of_occupied p.1 p.2 h)]
    · simp [removeParticle, h]
  rw [hBranch]
  exact Measurable.ite hOccupied (hγ.sub hx) hγ

/-- Smooth locality includes Borel measurability on the full counting space. -/
theorem SmoothLocal.measurable {F : Configuration → ℝ} (hF : SmoothLocal F) : Measurable F := by
  obtain ⟨r, _, hLocal⟩ := hF.2.1
  exact hLocal.mono (exteriorSigma_le _) le_rfl

private theorem measurable_singletonTuple :
    Measurable (fun y : ℝ => Configuration.ofTuple (fun _ : Fin 1 => y)) :=
  (Configuration.measurable_ofTuple 1).comp (Measurable.of_eval fun _ => measurable_id)

/-- Jointly measurable real observables have jointly measurable particle gradients
where every reset section is differentiable at its marked position. -/
theorem measurable_particleGradient_of_differentiableAt {F : Configuration → ℝ}
    (hF : Measurable F)
    (hDiff : ∀ γ : Configuration, ∀ x : ℝ, DifferentiableAt ℝ
      (fun y => F ((removeParticle γ x).add (Configuration.ofTuple (fun _ : Fin 1 => y)))) x) :
    Measurable (fun p : Configuration × ℝ => particleGradient F p.1 p.2) := by
  let g : (Configuration × ℝ) × ℝ → ℝ := fun p =>
    F ((removeParticle p.1.1 p.1.2).add (Configuration.ofTuple (fun _ : Fin 1 => p.2)))
  have hg : Measurable g := hF.comp (Configuration.measurable_add.comp
    ((measurable_removeParticle.comp measurable_fst).prodMk (measurable_singletonTuple.comp measurable_snd)))
  let step : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hStep : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    exact Eventually.of_forall fun n => ne_of_gt (by dsimp [step]; positivity)
  let q : ℕ → (Configuration × ℝ) → ℝ := fun n p =>
    (step n)⁻¹ * (g (p, p.2 + step n) - g (p, p.2))
  have hq (n : ℕ) : Measurable (q n) := measurable_const.mul
    ((hg.comp (measurable_id.prodMk (measurable_snd.add_const (step n)))).sub
      (hg.comp (measurable_id.prodMk measurable_snd)))
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.mpr
  intro p
  have h := ((hDiff p.1 p.2).hasDerivAt.tendsto_slope_zero).comp hStep
  simpa only [Function.comp_def, smul_eq_mul, q, g, particleGradient] using h

/-- Adding a movable atom to a fixed locally finite configuration gives a
smooth section. The finite tuple can include coincident labels. -/
theorem SmoothLocal.differentiableAt_add_singletonTuple {F : Configuration → ℝ} (hF : SmoothLocal F)
    (γ : Configuration) (x : ℝ) :
    DifferentiableAt ℝ (fun y => F (γ.add (Configuration.ofTuple (fun _ : Fin 1 => y)))) x := by
  let s := |x| + 1
  have hs : 0 < s := by dsimp [s]; positivity
  let W := Ioo (-s) s
  have hW : MeasurableSet W := measurableSet_Ioo
  have hBound : Bornology.IsBounded W := Metric.isBounded_Ioo _ _
  have hMem : x ∈ W := by
    change -s < x ∧ x < s
    exact abs_lt.mp (lt_add_one |x|)
  let η := γ.restrict Wᶜ hW.compl
  let n := γ.count W
  obtain ⟨u, hu⟩ := Configuration.exists_tuple_of_mem_fibre hW (γ.restrict_fibre hW hBound)
  let v : Fin n → ℝ := fun i => (u i).val
  have hVRep : Configuration.ofTuple v = γ.restrict W hW := hu
  have hRep : γ.measure = η.measure + (Configuration.ofTuple v).measure := by
    rw [hVRep]
    exact (Measure.restrict_compl_add_restrict hW).symm
  let f : (Fin (n + 1) → ℝ) → ℝ := fun y => F (η.add (Configuration.ofTuple y))
  let h : ℝ → (Fin (n + 1) → ℝ) := fun y => Fin.cons y v
  have hSmooth : ContDiffOn ℝ ∞ f {y | ∀ i, y i ∈ W} :=
    hF.2.2 s hs η (γ.restrict_inside hW.compl) (n + 1)
  have hh : ContDiff ℝ ∞ h := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ContDiff ℝ ∞ (@id ℝ)
      exact contDiff_id
    · simpa [h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => v j))
  have hMaps : MapsTo h W {y | ∀ i, y i ∈ W} := by
    intro y hy i
    exact Fin.cases (by simpa [h] using hy) (fun j => by simp [h, v]) i
  have hDeriv : DifferentiableAt ℝ (f ∘ h) x :=
    ((hSmooth.comp hh.contDiffOn hMaps).differentiableOn (by norm_num) x hMem).differentiableAt
      (isOpen_Ioo.mem_nhds hMem)
  have hIdentity : (fun y => F (γ.add (Configuration.ofTuple (fun _ : Fin 1 => y)))) = f ∘ h := by
    funext y
    apply congrArg F
    apply Configuration.ext_measure
    change γ.measure + (∑ i : Fin 1, Measure.dirac ((fun _ : Fin 1 => y) i)) =
      η.measure + (∑ i : Fin (n + 1), Measure.dirac (Fin.cons y v i))
    rw [hRep, Fin.sum_univ_one, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Configuration.ofTuple]
    ac_rfl
  rwa [hIdentity]

                                                                                              
theorem SmoothLocal.measurable_particleGradient {F : Configuration → ℝ} (hF : SmoothLocal F) :
    Measurable (fun p : Configuration × ℝ => particleGradient F p.1 p.2) :=
  measurable_particleGradient_of_differentiableAt hF.measurable fun γ x =>
    hF.differentiableAt_add_singletonTuple (removeParticle γ x) x

theorem SmoothLocal.measurable_particleEnergyDensity {F : Configuration → ℝ} (hF : SmoothLocal F) :
    Measurable (fun p : Configuration × ℝ => ENNReal.ofReal (|particleGradient F p.1 p.2| ^ 2)) :=
  ((continuous_abs.measurable.comp hF.measurable_particleGradient).pow_const (2 : ℕ)).ennreal_ofReal

/-- The integrand in the outer integral defining `preEnergy` is Borel. -/
theorem SmoothLocal.measurable_particleEnergy {F : Configuration → ℝ} (hF : SmoothLocal F) :
    Measurable (fun γ : Configuration => ∫⁻ x,
      ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure) :=
  hF.measurable_particleEnergyDensity.lintegral_kernel_prod_right' (κ := countingKernel)

/-- The same nonnegative integrand can be restricted to a Borel window for the DLR step. -/
theorem SmoothLocal.measurable_particleEnergy_restrict {F : Configuration → ℝ} (hF : SmoothLocal F)
    {S : Set ℝ} (hS : MeasurableSet S) (hBound : Bornology.IsBounded S) :
    Measurable (fun γ : Configuration => ∫⁻ x in S,
      ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure) := by
  let : IsSFiniteKernel (restrictedCountKernel S hS) := restrictedCountKernel_sFinite hS hBound
  exact hF.measurable_particleEnergyDensity.lintegral_kernel_prod_right' (κ := restrictedCountKernel S hS)

end SineBetaTailTriviality

end
