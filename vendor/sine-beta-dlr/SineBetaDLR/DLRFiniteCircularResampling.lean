module

public import SineBetaDLR.DLRFiniteCircularKernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Exact finite circular same-count resampling -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace SineBetaDLR
noncomputable section

private theorem finiteCircularInteraction_add_left (N : ℕ) (U : Window)
    (A B C : Configuration) :
    finiteCircularInteraction N U.carrier U.carrier (A.add B) C =
      finiteCircularInteraction N U.carrier U.carrier A C +
        finiteCircularInteraction N U.carrier U.carrier B C := by
  unfold finiteCircularInteraction
  change (∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x-y) ∂(C.measure.restrict U.carrier)
    ∂((A.measure + B.measure).restrict U.carrier)) = _
  rw [Measure.restrict_add, integral_add_measure
    (A.integrable_restrict_bounded U.measurable U.bounded _)
    (B.integrable_restrict_bounded U.measurable U.bounded _)]

private theorem finiteCircularInteraction_swap (N : ℕ) (U : Window) (A B : Configuration) :
    finiteCircularInteraction N U.carrier U.carrier A B =
      finiteCircularInteraction N U.carrier U.carrier B A := by
  obtain ⟨a, ha⟩ := Configuration.exists_tuple_of_mem_fibre U.measurable
    (A.restrict_fibre U.measurable U.bounded)
  obtain ⟨b, hb⟩ := Configuration.exists_tuple_of_mem_fibre U.measurable
    (B.restrict_fibre U.measurable U.bounded)
  unfold finiteCircularInteraction
  change (∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x-y)
      ∂(B.restrict U.carrier U.measurable).measure ∂(A.restrict U.carrier U.measurable).measure) =
    ∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x-y)
      ∂(A.restrict U.carrier U.measurable).measure ∂(B.restrict U.carrier U.measurable).measure
  rw [← ha, ← hb]
  simp_rw [Configuration.integral_ofTuple]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_sub (a i : ℝ) (b j : ℝ), periodicLogSineKernel_even]

/-- The exact cross term in the finite log-sine Hamiltonian. -/
theorem finiteCircularHamiltonian_add (N : ℕ) (U : Window) (A B : Configuration) :
    finiteCircularHamiltonian N U (A.add B) = finiteCircularHamiltonian N U A +
      finiteCircularHamiltonian N U B + finiteCircularInteraction N U.carrier U.carrier A B := by
  unfold finiteCircularHamiltonian
  rw [finiteCircularInteraction_add_left, finiteCircularInteraction_swap N U A (A.add B),
    finiteCircularInteraction_swap N U B (A.add B), finiteCircularInteraction_add_left,
    finiteCircularInteraction_add_left, finiteCircularInteraction_swap N U B A]
  ring

private theorem finiteCircular_restrict_eq_self {A : Configuration} {S U : Set ℝ}
    (hA : A ∈ Configuration.Inside S) (hSU : S ⊆ U) : A.measure.restrict U = A.measure := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (show ∀ᵐ z ∂A.measure, z ∈ S from hA).mono (fun _ hz => hSU hz)

private theorem finiteCircular_inside_middle_compl {N : ℕ} {Λ : Window} {B : Configuration}
    (hB : B ∈ Configuration.Inside (circularCell N \ Λ.carrier)) :
    B ∈ Configuration.Inside Λ.carrierᶜ := by
  have hSub : circularCell N \ Λ.carrier ⊆ Λ.carrierᶜ := fun _ h => h.2
  exact measure_mono_null (compl_subset_compl.mpr hSub) hB

/-- For fixed middle points, the outer Boltzmann factor is proportional to
exactly the same-count, anchored log-sine weight in the small window. -/
theorem finiteCircularWeight_split (β : ℝ) (N : ℕ) (hN : 0 < N) {Λ : Window}
    (hΛ : Λ.carrier ⊆ circularCell N) (r : ℕ → Configuration) (j : ℕ) {A B : Configuration}
    (hA : A ∈ Configuration.Inside Λ.carrier) (hAs : A.Simple)
    (hB : B ∈ Configuration.Inside (circularCell N \ Λ.carrier)) (hBs : B.Simple) :
    finiteCircularWeight β N (finiteCircularWindow N hN) 0 (A.add B) =
      ENNReal.ofReal (Real.exp (-β *
        (finiteCircularHamiltonian N (finiteCircularWindow N hN) B +
          finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier) (r j) B))) *
        finiteCircularExteriorWeight β N Λ r (B, j) A := by
  let U := finiteCircularWindow N hN
  have hsimple := windowDescent_simple_add disjoint_sdiff_right hA hB hAs hBs
  have hAR := finiteCircular_restrict_eq_self hA hΛ
  have hBR := finiteCircular_restrict_eq_self hB sdiff_subset
  have hAI := finiteCircular_restrict_eq_self hA (Subset.rfl)
  have hBI := finiteCircular_restrict_eq_self hB (Subset.rfl)
  have hInner : finiteCircularHamiltonian N U A = finiteCircularHamiltonian N Λ A := by
    unfold finiteCircularHamiltonian finiteCircularInteraction
    change (1 / 2 : ℝ) * (∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x-y)
      ∂(A.measure.restrict (circularCell N)) ∂(A.measure.restrict (circularCell N))) = _
    rw [hAR, hAI]
  have hCross : finiteCircularInteraction N U.carrier U.carrier A B =
      finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier) A B := by
    unfold finiteCircularInteraction
    change (∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x-y)
      ∂(B.measure.restrict (circularCell N)) ∂(A.measure.restrict (circularCell N))) = _
    rw [hAR, hBR, hAI, hBI]
  change finiteCircularWeight β N U 0 (A.add B) = _
  rw [finiteCircularWeight, ite_eq_left hsimple, Pi.zero_apply, add_zero,
    finiteCircularHamiltonian_add, hInner, hCross, finiteCircularExteriorWeight,
    finiteCircularWeight, ite_eq_left hAs, finiteCircularExteriorMove,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private theorem finiteCircular_fixed_middle {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    {Λ : Window} (hΛ : Λ.carrier ⊆ circularCell N) (r : ℕ → Configuration)
    (j : ℕ) {B : Configuration} (hB : B ∈ Configuration.Inside (circularCell N \ Λ.carrier))
    (hBs : B.Simple) {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, finiteCircularWeight β N (finiteCircularWindow N hN) 0 (A.add B) *
      (∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r (A.add B)) ∂binomial Λ j) =
    ∫⁻ A, finiteCircularWeight β N (finiteCircularWindow N hN) 0 (A.add B) *
      F (A.add B) ∂binomial Λ j := by
  let U := finiteCircularWindow N hN
  let a := ENNReal.ofReal (Real.exp (-β * (finiteCircularHamiltonian N U B +
    finiteCircularInteraction N Λ.carrier (circularCell N \ Λ.carrier) (r j) B)))
  let d : ExteriorCount := (B, j)
  let w := finiteCircularExteriorWeight β N Λ r d
  let Z := finiteCircularExteriorPartition β N Λ r d
  let f : Configuration → ℝ≥0∞ := fun η => F (η.add B)
  let T := ∫⁻ η, w η * f η ∂binomial Λ j
  have hBc := finiteCircular_inside_middle_compl hB
  have hw : Measurable w := (measurable_finiteCircularExteriorWeight β N Λ r).comp measurable_prodMk_left
  have hadd : Measurable (fun η : Configuration => η.add B) :=
    Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable f := hF.comp hadd
  obtain ⟨hZpos, hZtop⟩ := finiteCircularExteriorPartition_pos_lt_top hβ N Λ r d
  have hLaw (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier j) :
      finiteCircularInteriorKernel β N Λ r (A.add B) = Z⁻¹ • (binomial Λ j).withDensity w := by
    have hD : exteriorCountDatum Λ (A.add B) = d :=
      Prod.ext (windowDescent_restrict_add_outside Λ.measurable hA.1 hBc) (count_glue_of_exterior hA hBc)
    change finiteCircularMarkedKernel β N Λ r (exteriorCountDatum Λ (A.add B)) = _
    rw [hD, finiteCircularMarkedKernel_apply]
  have hQ (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier j) :
      ∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r (A.add B) = Z⁻¹ * T := by
    rw [finiteCircularFullKernel_apply hβ,
      windowDescent_restrict_add_outside Λ.measurable hA.1 hBc, lintegral_map hF hadd,
      hLaw A hA, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    rfl
  have hFactor (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier j) (hAs : A.Simple) :
      finiteCircularWeight β N U 0 (A.add B) = a * w A :=
    finiteCircularWeight_split β N hN hΛ r j hA.1 hAs hB hBs
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  change (∫⁻ A, finiteCircularWeight β N U 0 (A.add B) *
      (∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r (A.add B)) ∂binomial Λ j) =
    ∫⁻ A, finiteCircularWeight β N U 0 (A.add B) * f A ∂binomial Λ j
  calc
    _ = ∫⁻ A, a * (w A * (Z⁻¹ * T)) ∂binomial Λ j := by
      apply lintegral_congr_ae
      filter_upwards [ae_binomial_mem_fibre Λ j, ae_binomial_simple Λ j] with A hA hAs
      rw [hQ A hA, hFactor A hA hAs, mul_assoc]
    _ = a * T := by
      rw [lintegral_const_mul' _ _ hat, lintegral_mul_const _ hw]
      change a * (Z * (Z⁻¹ * T)) = a * T
      rw [← mul_assoc Z, ENNReal.mul_inv_cancel hZpos.ne' hZtop.ne, one_mul]
    _ = _ := by
      rw [show a * T = ∫⁻ A, a * (w A * f A) ∂binomial Λ j from (lintegral_const_mul' _ _ hat).symm]
      apply lintegral_congr_ae
      filter_upwards [ae_binomial_mem_fibre Λ j, ae_binomial_simple Λ j] with A hA hAs
      rw [hFactor A hA hAs, mul_assoc]

private theorem finiteCircular_weighted_resampling {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (hN : 0 < N) {Λ : Window} (hΛ : Λ.carrier ⊆ circularCell N) (r : ℕ → Configuration)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ η, finiteCircularWeight β N (finiteCircularWindow N hN) 0 η *
      (∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r η) ∂binomial (finiteCircularWindow N hN) N) =
      ∫⁻ η, finiteCircularWeight β N (finiteCircularWindow N hN) 0 η *
        F η ∂binomial (finiteCircularWindow N hN) N := by
  let := isMarkovKernel_finiteCircularFullKernel hβ N Λ r
  let U := finiteCircularWindow N hN
  let w := finiteCircularWeight β N U 0
  let G : Configuration → ℝ≥0∞ := fun η => ∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r η
  let g : Configuration → ℝ≥0∞ := fun η => w η * G η
  let f : Configuration → ℝ≥0∞ := fun η => w η * F η
  have hw : Measurable w := measurable_finiteCircularWeight β N U measurable_const
  have hg : Measurable g := hw.mul hF.lintegral_kernel
  have hf : Measurable f := hw.mul hF
  change ∫⁻ η, g η ∂binomial U N = ∫⁻ η, f η ∂binomial U N
  rw [binomial_windowDescent_split (show Λ.carrier ⊆ U.carrier from hΛ)]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have hgp : Measurable (fun p : Configuration × Configuration => g (p.1.add p.2)) :=
    hg.comp Configuration.measurable_add
  have hfp : Measurable (fun p : Configuration × Configuration => f (p.1.add p.2)) :=
    hf.comp Configuration.measurable_add
  rw [lintegral_map hg Configuration.measurable_add, lintegral_map hf Configuration.measurable_add,
    lintegral_prod_symm _ hgp.aemeasurable, lintegral_prod_symm _ hfp.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_windowDescentMiddleReference_fibre U Λ (windowDescentMiddleCount a),
    ae_windowDescentMiddleReference_simple U Λ (windowDescentMiddleCount a)] with B hB hBs
  exact finiteCircular_fixed_middle hβ N hN hΛ r (windowDescentInnerCount a) hB.1 hBs hF

/-- The actual centered circular configuration law is invariant under the
exact finite log-sine update retaining the observed local count and exterior. -/
theorem finiteCircularFullKernel_invariant {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    {Λ : Window} (hΛ : Λ.carrier ⊆ circularCell N) (r : ℕ → Configuration) :
    finiteCircularFullKernel β N Λ r ∘ₘ circularConfigurationLaw β N =
      circularConfigurationLaw β N := by
  let := isMarkovKernel_finiteCircularFullKernel hβ N Λ r
  let U := finiteCircularWindow N hN
  let w := finiteCircularWeight β N U 0
  have hw : Measurable w := measurable_finiteCircularWeight β N U measurable_const
  apply Measure.ext_of_lintegral
  intro F hF
  let G : Configuration → ℝ≥0∞ := fun η => ∫⁻ y, F y ∂finiteCircularFullKernel β N Λ r η
  have hG : Measurable G := hF.lintegral_kernel
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable,
    circularConfigurationLaw_eq_finiteCircularDensity β N hN,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  change (periodicCoordinatePartition β N)⁻¹ * (∫⁻ η, G η ∂(binomial U N).withDensity w) =
    (periodicCoordinatePartition β N)⁻¹ * ∫⁻ η, F η ∂(binomial U N).withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hG, lintegral_withDensity_eq_lintegral_mul _ hw hF]
  exact congrArg (fun t => (periodicCoordinatePartition β N)⁻¹ * t)
    (finiteCircular_weighted_resampling hβ N hN hΛ r hF)

/-- The finite same-count resampling identity for any bounded measurable real
test, in particular for the compact-local tests used to pass to the limit. -/
theorem integral_finiteCircular_resampling {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    {Λ : Window} (hΛ : Λ.carrier ⊆ circularCell N) (r : ℕ → Configuration)
    {F : Configuration → ℝ} (hF : Measurable F) (hBound : Bornology.IsBounded (range F)) :
    (∫ γ, F γ ∂circularConfigurationLaw β N) = ∫ γ,
      (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂finiteCircularInteriorKernel β N Λ r γ)
        ∂circularConfigurationLaw β N := by
  let μ := circularConfigurationLaw β N
  let κ := finiteCircularFullKernel β N Λ r
  have : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let := isMarkovKernel_finiteCircularFullKernel hβ N Λ r
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hBound
  have hInt : Integrable F (κ ∘ₘ μ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun γ => hC _ (mem_range_self γ))
  have hComp : (∫ γ, F γ ∂(κ ∘ₘ μ)) = ∫ γ, (∫ y, F y ∂κ γ) ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hInt
  have hEach (γ : Configuration) : (∫ y, F y ∂κ γ) =
      ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂finiteCircularInteriorKernel β N Λ r γ := by
    have hMap : Measurable (fun η : Configuration => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :=
      Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
    change (∫ y, F y ∂finiteCircularFullKernel β N Λ r γ) = _
    rw [finiteCircularFullKernel_apply hβ, integral_map_of_stronglyMeasurable hMap hF.stronglyMeasurable]
  have hInv : κ ∘ₘ μ = μ := finiteCircularFullKernel_invariant hβ N hN hΛ r
  rw [hInv] at hComp
  exact hComp.trans (integral_congr_ae (ae_of_all _ hEach))

end
end SineBetaDLR
end
