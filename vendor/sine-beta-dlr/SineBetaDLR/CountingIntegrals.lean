module

public import SineBetaDLR.ConfigurationLaws
public import SineBetaDLR.FiniteConfigurations
public import SineBetaDLR.CanonicalDLR
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

def restrictedCountKernel (S : Set ℝ) (hS : MeasurableSet S) : Kernel Configuration ℝ where
  toFun γ := γ.measure.restrict S
  measurable' := Configuration.measurable_measure.comp (Configuration.measurable_restrict hS)

theorem restrictedCountKernel_sFinite {S : Set ℝ} (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) : IsSFiniteKernel (restrictedCountKernel S hS) := by
  let κ := restrictedCountKernel S hS
  let B (n : ℕ) : Set Configuration := {γ | γ.count S = n}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_eq_fun (Configuration.measurable_count hS) measurable_const
  let κn (n : ℕ) : Kernel Configuration ℝ := Kernel.piecewise (hB n) κ 0
  refine ⟨⟨κn, ?_, ?_⟩⟩
  · intro n
    refine ⟨⟨n, ENNReal.natCast_lt_top n, fun γ => ?_⟩⟩
    simp only [κn, Kernel.piecewise_apply']
    split
    · rename_i hn
      change γ.count S = n at hn
      change γ.measure.restrict S univ ≤ n
      rw [Measure.restrict_apply_univ, γ.measure_eq_count hS hb, hn]
    · simp
  · ext γ A hA
    rw [Kernel.sum_apply' _ _ hA]
    rw [tsum_eq_single (γ.count S)]
    · simp [κn, Kernel.piecewise_apply', B, κ]
    · intro n hn
      have hn' : γ ∉ B n := Ne.symm hn
      simp [κn, Kernel.piecewise_apply', hn']

private def countingExhaustion (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)

private theorem iUnion_countingExhaustion : (⋃ n, countingExhaustion n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, abs_le.mp hn.le⟩

/-- The unrestricted locally finite counting kernel. -/
def countingKernel : Kernel Configuration ℝ where
  toFun := Configuration.measure
  measurable' := Configuration.measurable_measure

instance countingKernel_sFinite : IsSFiniteKernel countingKernel := by
  let S : ℕ → Set ℝ := disjointed countingExhaustion
  have hS (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.disjointed (fun _ => measurableSet_Icc) n
  let κ (n : ℕ) := restrictedCountKernel (S n) (hS n)
  have hκ (n : ℕ) : IsSFiniteKernel (κ n) :=
    restrictedCountKernel_sFinite (hS n)
      ((Metric.isBounded_Icc _ _).subset (disjointed_subset countingExhaustion n))
  let : ∀ n, IsSFiniteKernel (κ n) := hκ
  have heq : Kernel.sum κ = countingKernel := by
    ext γ B hB
    rw [Kernel.sum_apply' _ _ hB]
    change (∑' n, γ.measure.restrict (S n) B) = γ.measure B
    have hm := γ.measure.restrict_iUnion (disjoint_disjointed countingExhaustion) hS
    rw [iUnion_disjointed, iUnion_countingExhaustion, Measure.restrict_univ] at hm
    have hv := congrArg (fun μ : Measure ℝ => μ B) hm
    simpa only [Measure.sum_apply _ hB] using hv.symm
  rw [← heq]
  infer_instance

theorem measurable_counting_integral {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun γ : Configuration => ∫ x, f x ∂γ.measure) :=
  (hf.stronglyMeasurable.integral_kernel (κ := countingKernel)).measurable

theorem measurable_integral_restrict {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun γ : Configuration => ∫ x in S, f x ∂γ.measure) :=
  (hf.stronglyMeasurable.integral_kernel (κ := restrictedCountKernel S hS)).measurable

/-- The cumulative mass of a bounded restriction is jointly measurable in
the configuration and in the right endpoint. -/
theorem measurable_restricted_Icc (S : Set ℝ) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (a : ℝ) :
    Measurable (fun p : Configuration × ℝ => p.1.measure.restrict S (Icc a p.2)) := by
  let κ := restrictedCountKernel S hS
  let _ : IsSFiniteKernel κ := restrictedCountKernel_sFinite hS hb
  let κ' : Kernel (Configuration × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  let T : Set ((Configuration × ℝ) × ℝ) := {p | a ≤ p.2 ∧ p.2 ≤ p.1.2}
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ') hT

/-- Integrability of every normed-group valued function on a bounded counting
restriction follows from its finite atomic representation. -/
theorem Configuration.integrable_restrict_bounded (γ : Configuration)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (γ.measure.restrict S) := by
  let η := γ.restrict S hS
  obtain ⟨X, _, hNat, hX⟩ := η.exists_finset_sum_smul_dirac_of_inside hS
    (γ.restrict_inside hS) (γ.restrict_fibre hS hb).2
  change Integrable f η.measure
  rw [hX]
  apply integrable_finsetSum_measure.mpr
  intro x hx
  obtain ⟨n, _, hn⟩ := hNat x hx
  rw [hn]
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem measurable_logKernel : Measurable logKernel :=
  (Real.measurable_log.comp continuous_abs.measurable).neg

/-- Joint measurability of a real interaction of two bounded counting
restrictions. -/
theorem measurable_restricted_interaction (S T : Set ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hbS : Bornology.IsBounded S) (hbT : Bornology.IsBounded T)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : Configuration × Configuration =>
      ∫ x, ∫ y, f (x, y) ∂(p.2.measure.restrict T) ∂(p.1.measure.restrict S)) := by
  let κ := restrictedCountKernel S hS
  let η := restrictedCountKernel T hT
  let _ : IsSFiniteKernel κ := restrictedCountKernel_sFinite hS hbS
  let _ : IsSFiniteKernel η := restrictedCountKernel_sFinite hT hbT
  have hJoint : Measurable (fun p : (Configuration × ℝ) × ℝ => f (p.1.2, p.2)) :=
    hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hInner : Measurable (fun p : Configuration × ℝ =>
      ∫ y, f (p.2, y) ∂η p.1) :=
    (hJoint.stronglyMeasurable.integral_kernel_prod_right'
      (κ := η.comap Prod.fst measurable_fst)).measurable
  have hOuter : Measurable (fun p : (Configuration × Configuration) × ℝ =>
      ∫ y, f (p.2, y) ∂η p.1.2) :=
    hInner.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hOuter.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst)).measurable

/-- Joint measurability of the logarithmic interaction of two bounded
counting restrictions. -/
theorem measurable_restricted_logInteraction (S T : Set ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hbS : Bornology.IsBounded S) (hbT : Bornology.IsBounded T) :
    Measurable (fun p : Configuration × Configuration =>
      ∫ x, ∫ y, logKernel (x - y) ∂(p.2.measure.restrict T)
        ∂(p.1.measure.restrict S)) :=
  measurable_restricted_interaction S T hS hT hbS hbT
    (measurable_logKernel.comp (measurable_fst.sub measurable_snd))

end

end SineBetaDLR

end
