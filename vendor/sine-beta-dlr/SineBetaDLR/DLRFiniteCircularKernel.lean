module

public import SineBetaDLR.DLRFiniteCircularDensity
public import SineBetaDLR.DLRWindowDescentTower
public import Mathlib.Probability.Kernel.WithDensity

/-! # The finite centered log-sine resampling kernel -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators ProbabilityTheory

namespace SineBetaDLR
noncomputable section

/-- The finite exterior move, gauged at the reference for the observed count.
Only particles in the current fundamental cell enter the interaction. -/
def finiteCircularExteriorMove (N : ℕ) (Λ : Window) (r : ℕ → Configuration)
    (d : ExteriorCount) (η : Configuration) : ℝ :=
  finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier) η d.1 -
    finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier) (r d.2) d.1

theorem measurable_finiteCircularExteriorMove (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    Measurable (Function.uncurry (finiteCircularExteriorMove N Λ r)) := by
  have hI := measurable_finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier)
    Λ.measurable (measurableSet_Ico.diff Λ.measurable) Λ.bounded
    ((Metric.isBounded_Ico _ _).subset sdiff_subset)
  exact (hI.comp (measurable_snd.prodMk measurable_fst.fst)).sub
    (hI.comp (((measurable_of_countable r).comp measurable_fst.snd).prodMk measurable_fst.fst))

private theorem finiteCircular_normalizedInteraction_eq (N : ℕ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hbS : Bornology.IsBounded S)
    (hbT : Bornology.IsBounded T) (A B : Configuration) :
    (∫ x in S, ∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y) ∂B.measure ∂A.measure) =
      finiteCircularInteraction N S T A B - A.measure.real S *
        (B.measure.real T * periodicNormalization (N : ℝ)) := by
  let c := periodicNormalization (N : ℝ)
  let G (x : ℝ) := ∫ y in T, periodicLogSineKernel (N : ℝ) (x-y) ∂B.measure
  have hi (x : ℝ) : (∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y) ∂B.measure) =
      G x - B.measure.real T * c := by
    unfold normalizedPeriodicKernel
    rw [integral_sub (B.integrable_restrict_bounded hT hbT _) (B.integrable_restrict_bounded hT hbT _),
      setIntegral_const, smul_eq_mul]
  simp_rw [hi]
  rw [integral_sub (A.integrable_restrict_bounded hS hbS _) (A.integrable_restrict_bounded hS hbS _),
    setIntegral_const, smul_eq_mul]
  rfl

/-- In a matched count fibre the normalization constant of the periodic
kernel cancels exactly between the candidate and reference exterior moves. -/
theorem finiteCircularExteriorMove_eq_normalized (N : ℕ) (Λ : Window) (r : ℕ → Configuration)
    (d : ExteriorCount) {η : Configuration}
    (hη : η ∈ Configuration.fibre Λ.carrier d.2)
    (hr : r d.2 ∈ Configuration.fibre Λ.carrier d.2) :
    let T := circularCell N \ Λ.carrier
    finiteCircularExteriorMove N Λ r d η =
      (∫ x in Λ.carrier, ∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y) ∂d.1.measure ∂η.measure) -
        (∫ x in Λ.carrier, ∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y)
          ∂d.1.measure ∂(r d.2).measure) := by
  let T := circularCell N \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Ico.diff Λ.measurable
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Ico _ _).subset sdiff_subset
  have hCount : η.measure.real Λ.carrier = (r d.2).measure.real Λ.carrier := by
    simp [Measure.real, hη.2, hr.2]
  change _ = (∫ x in Λ.carrier, ∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y)
      ∂d.1.measure ∂η.measure) -
    (∫ x in Λ.carrier, ∫ y in T, normalizedPeriodicKernel (N : ℝ) (x-y)
      ∂d.1.measure ∂(r d.2).measure)
  rw [finiteCircular_normalizedInteraction_eq N Λ.measurable hT Λ.bounded hbT η d.1,
    finiteCircular_normalizedInteraction_eq N Λ.measurable hT Λ.bounded hbT (r d.2) d.1,
    hCount, finiteCircularExteriorMove]
  dsimp only [T]
  ring

def finiteCircularExteriorWeight (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration)
    (d : ExteriorCount) (η : Configuration) : ℝ≥0∞ :=
  finiteCircularWeight β N Λ (finiteCircularExteriorMove N Λ r d) η

theorem measurable_finiteCircularExteriorWeight (β : ℝ) (N : ℕ) (Λ : Window)
    (r : ℕ → Configuration) : Measurable (Function.uncurry (finiteCircularExteriorWeight β N Λ r)) := by
  change Measurable (fun p : ExteriorCount × Configuration =>
    if p.2.Simple then ENNReal.ofReal (Real.exp (-β * (finiteCircularHamiltonian N Λ p.2 +
      finiteCircularExteriorMove N Λ r p.1 p.2))) else 0)
  exact (((((measurable_finiteCircularHamiltonian N Λ).comp measurable_snd).add
    (measurable_finiteCircularExteriorMove N Λ r)).const_mul (-β)).exp.ennreal_ofReal).ite
      (measurable_snd Configuration.measurableSet_simple) measurable_const

private theorem finiteCircularLogSine_lower (N : ℕ) (x : ℝ) :
    -Real.log 2 ≤ periodicLogSineKernel (N : ℝ) x := by
  unfold periodicLogSineKernel
  by_cases hz : |2 * Real.sin (Real.pi * x / (N : ℝ))| = 0
  · simpa [hz] using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  · apply neg_le_neg
    apply Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_sin_le_one (Real.pi * x / (N : ℝ))]

private theorem finiteCircularInteraction_lower (N : ℕ) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hbS : Bornology.IsBounded S) (hbT : Bornology.IsBounded T)
    (A B : Configuration) :
    A.measure.real S * (B.measure.real T * -Real.log 2) ≤ finiteCircularInteraction N S T A B := by
  let L := B.measure.real T * -Real.log 2
  let E (x : ℝ) := ∫ y in T, periodicLogSineKernel (N : ℝ) (x - y) ∂B.measure
  have hE (x : ℝ) : L ≤ E x := by
    have h := setIntegral_mono_on
      (B.integrable_restrict_bounded hT hbT (fun _ => -Real.log 2))
      (B.integrable_restrict_bounded hT hbT (fun y => periodicLogSineKernel (N : ℝ) (x - y)))
      hT (fun y _ => finiteCircularLogSine_lower N (x - y))
    simpa only [L, E, setIntegral_const, smul_eq_mul] using h
  have h := setIntegral_mono_on
    (A.integrable_restrict_bounded hS hbS (fun _ => L))
    (A.integrable_restrict_bounded hS hbS E) hS (fun x _ => hE x)
  simpa only [L, E, finiteCircularInteraction, setIntegral_const, smul_eq_mul] using h

def finiteCircularExteriorPartition (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration)
    (d : ExteriorCount) : ℝ≥0∞ :=
  ∫⁻ η, finiteCircularExteriorWeight β N Λ r d η ∂binomial Λ d.2

/-- Every fixed-count binomial reference, regarded as a marked Borel kernel. -/
def finiteCircularReference (Λ : Window) : Kernel ExteriorCount Configuration where
  toFun d := binomial Λ d.2
  measurable' := (measurable_of_countable (binomial Λ)).comp measurable_snd

instance finiteCircularReference_markov (Λ : Window) : IsMarkovKernel (finiteCircularReference Λ) :=
  ⟨fun d => binomial_probability Λ d.2⟩

theorem measurable_finiteCircularExteriorPartition (β : ℝ) (N : ℕ) (Λ : Window)
    (r : ℕ → Configuration) : Measurable (finiteCircularExteriorPartition β N Λ r) :=
  Measurable.lintegral_kernel_prod_right (κ := finiteCircularReference Λ)
    (measurable_finiteCircularExteriorWeight β N Λ r)

/-- Positivity and finiteness hold for every marked exterior, including the
zero-count case, because the log-sine kernel is bounded below. -/
theorem finiteCircularExteriorPartition_pos_lt_top {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (Λ : Window) (r : ℕ → Configuration) (d : ExteriorCount) :
    0 < finiteCircularExteriorPartition β N Λ r d ∧
      finiteCircularExteriorPartition β N Λ r d < ⊤ := by
  let T := circularCell N \ Λ.carrier
  let c := -Real.log 2
  let j : ℝ := d.2
  let a := (1 / 2 : ℝ) * (j * (j * c)) + j * (d.1.measure.real T * c) -
    finiteCircularInteraction N Λ.carrier T (r d.2) d.1
  have hw : Measurable (finiteCircularExteriorWeight β N Λ r d) :=
    (measurable_finiteCircularExteriorWeight β N Λ r).comp measurable_prodMk_left
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    have he := (lintegral_eq_zero_iff hw).mp hz
    obtain ⟨η, hs, hzero⟩ := ((ae_binomial_simple Λ d.2).and he).exists
    have hpos : 0 < finiteCircularExteriorWeight β N Λ r d η := by
      rw [finiteCircularExteriorWeight, finiteCircularWeight, ite_eq_left hs]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact hpos.ne' hzero
  · have hBound : ∀ᵐ η ∂binomial Λ d.2, finiteCircularExteriorWeight β N Λ r d η ≤
        ENNReal.ofReal (Real.exp (-β * a)) := by
      filter_upwards [ae_binomial_mem_fibre Λ d.2] with η hη
      have hCount : η.measure.real Λ.carrier = j := by simp [Measure.real, hη.2, j]
      have hH := finiteCircularInteraction_lower N Λ.measurable Λ.measurable Λ.bounded Λ.bounded η η
      have hI := finiteCircularInteraction_lower N Λ.measurable
        (measurableSet_Ico.diff Λ.measurable : MeasurableSet T) Λ.bounded
        ((Metric.isBounded_Ico _ _).subset (sdiff_subset : T ⊆ circularCell N)) η d.1
      rw [hCount] at hH hI
      have hLow : a ≤ finiteCircularHamiltonian N Λ η + finiteCircularExteriorMove N Λ r d η := by
        dsimp [a, c, finiteCircularHamiltonian, finiteCircularExteriorMove, T, circularCell] at hI ⊢
        linarith
      unfold finiteCircularExteriorWeight finiteCircularWeight
      split
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hLow (neg_nonpos.mpr hβ.le)))
      · exact zero_le
    exact (lintegral_mono_ae hBound).trans_lt (by simp)

/-- Normalized log-sine interior kernel given the exterior and its observed
interior count. -/
def finiteCircularMarkedKernel (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel ExteriorCount Configuration :=
  (finiteCircularReference Λ).withDensity
    (fun d η => (finiteCircularExteriorPartition β N Λ r d)⁻¹ * finiteCircularExteriorWeight β N Λ r d η)

theorem finiteCircularMarkedKernel_apply (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration)
    (d : ExteriorCount) : finiteCircularMarkedKernel β N Λ r d =
      (finiteCircularExteriorPartition β N Λ r d)⁻¹ •
        (binomial Λ d.2).withDensity (finiteCircularExteriorWeight β N Λ r d) := by
  have hW := measurable_finiteCircularExteriorWeight β N Λ r
  have hm : Measurable (Function.uncurry (fun d η =>
      (finiteCircularExteriorPartition β N Λ r d)⁻¹ * finiteCircularExteriorWeight β N Λ r d η)) :=
    ((measurable_finiteCircularExteriorPartition β N Λ r).comp measurable_fst).inv.mul hW
  rw [finiteCircularMarkedKernel, Kernel.withDensity_apply _ hm]
  exact withDensity_smul _ (hW.comp measurable_prodMk_left)

theorem isMarkovKernel_finiteCircularMarkedKernel {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (finiteCircularMarkedKernel β N Λ r) := by
  constructor
  intro d
  obtain ⟨hpos, hfinite⟩ := finiteCircularExteriorPartition_pos_lt_top hβ N Λ r d
  constructor
  rw [finiteCircularMarkedKernel_apply, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← finiteCircularExteriorPartition]
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite.ne

/-- The finite interior update retaining the observed count and exterior. -/
def finiteCircularInteriorKernel (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel Configuration Configuration :=
  (finiteCircularMarkedKernel β N Λ r).comap (exteriorCountDatum Λ) (measurable_exteriorCountDatum Λ)

theorem isMarkovKernel_finiteCircularInteriorKernel {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (finiteCircularInteriorKernel β N Λ r) := by
  let := isMarkovKernel_finiteCircularMarkedKernel hβ N Λ r
  unfold finiteCircularInteriorKernel
  infer_instance

theorem ae_finiteCircularInteriorKernel_fibre (β : ℝ) (N : ℕ) (Λ : Window)
    (r : ℕ → Configuration) (γ : Configuration) :
    ∀ᵐ η ∂finiteCircularInteriorKernel β N Λ r γ,
      η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier) := by
  change ∀ᵐ η ∂finiteCircularMarkedKernel β N Λ r (exteriorCountDatum Λ γ), _
  rw [finiteCircularMarkedKernel_apply]
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le
    (ae_binomial_mem_fibre Λ (γ.count Λ.carrier))

private theorem measurable_finiteCircularGlue (Λ : Window) : Measurable (windowDescentGlue Λ) :=
  Configuration.measurable_add.comp (measurable_snd.prodMk
    ((Configuration.measurable_restrict Λ.measurable.compl).comp measurable_fst))

/-- The exact finite Gibbs update followed by recombination with the exterior. -/
def finiteCircularFullKernel (β : ℝ) (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel Configuration Configuration :=
  (Kernel.id ×ₖ finiteCircularInteriorKernel β N Λ r).map (windowDescentGlue Λ)

theorem isMarkovKernel_finiteCircularFullKernel {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (finiteCircularFullKernel β N Λ r) := by
  let := isMarkovKernel_finiteCircularInteriorKernel hβ N Λ r
  exact Kernel.IsMarkovKernel.map _ (measurable_finiteCircularGlue Λ)

theorem finiteCircularFullKernel_apply {β : ℝ} (hβ : 0 < β) (N : ℕ) (Λ : Window)
    (r : ℕ → Configuration) (γ : Configuration) : finiteCircularFullKernel β N Λ r γ =
      (finiteCircularInteriorKernel β N Λ r γ).map
        (fun η => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) := by
  let := isMarkovKernel_finiteCircularInteriorKernel hβ N Λ r
  ext s hs
  have hAdd : Measurable (fun η : Configuration => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :=
    Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  rw [finiteCircularFullKernel, Kernel.map_apply' _ (measurable_finiteCircularGlue Λ) _ hs,
    Kernel.id_prod_apply' _ _ ((measurable_finiteCircularGlue Λ) hs), Measure.map_apply hAdd hs]
  rfl

end
end SineBetaDLR
end
