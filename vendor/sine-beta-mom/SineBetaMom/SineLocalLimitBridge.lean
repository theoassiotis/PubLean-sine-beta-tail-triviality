module

public import SineBetaMom.CorrelationDensityLimit
import SineBetaMom.ZetaPositivity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace SineBetaMom

/-- A common-space version of the local Sineβ spectral coupling. On any
fixed open window whose endpoints miss the limiting spectrum, the tail of
the finite sequence has an exact matching of labels to limit points. The
finite labels carry the circular law in the principal chart. The spectral
input is Valkó–Virág, arXiv:1710.06988, Theorem 1 and Corollary 2. -/
structure SineSpectralCoupling (β : ℝ) (S : PhaseModel) where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  phaseSample : Sample → S.Sample
  phaseLaw : @MeasurePreserving Sample S.Sample space S.space phaseSample law S.law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (circularLaw β N)
  localMatch : ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂law,
    (-R) ∉ phasePoints S (phaseSample ω) → R ∉ phasePoints S (phaseSample ω) →
      ∃ (q L : ℕ) (points : Fin q ↪ ℝ) (labels : (n : ℕ) → Fin q ↪ Fin (n + L)),
        Set.range points = phasePoints S (phaseSample ω) ∩ Ioo (-R) R ∧
        (∀ n, Set.range (labels n) =
          {i | ((n + L : ℕ) : ℝ) * angles (n + L) ω i ∈ Ioo (-R) R}) ∧
        (∀ i : Fin q, Tendsto
          (fun n : ℕ => ((n + L : ℕ) : ℝ) * angles (n + L) ω (labels n i))
          atTop (𝓝 (points i)))

attribute [instance] SineSpectralCoupling.space

/-- The measurable-kernel representation of ordered Sine point tuples. -/
def HasPhaseFactorialKernel (S : PhaseModel) (m : ℕ) : Prop :=
  ∃ κ : Kernel S.Sample (Angles m), ∀ᵐ ω ∂S.law,
    κ ω = (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω)

private theorem compactTest_supported_in_window {m : ℕ} (f : C_c(Angles m, ℝ≥0)) :
    ∃ R : ℝ, 0 < R ∧ Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => Ioo (-R) R) := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Angles m)).mp
    f.hasCompactSupport.isBounded
  let R := max 1 (D + 1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hDR : D < R := (lt_add_one D).trans_le (le_max_right _ _)
  refine ⟨R, hR, ?_⟩
  intro x hx
  apply mem_univ_pi.mpr
  intro i
  have hNorm : ‖x‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hD (subset_tsupport f hx)
  exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm x i).trans hNorm).trans_lt hDR)

private theorem sum_factorial_eq_matched {m N q : ℕ} {A : Set ℝ}
    (f : C_c(Angles m, ℝ≥0)) (hf : Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => A))
    (points : Fin N → ℝ) (labels : Fin q ↪ Fin N)
    (hLabels : Set.range labels = {i | points i ∈ A}) :
    (∑ e : Fin m ↪ Fin N, (f (points ∘ e) : ℝ)) =
      ∑ e : Fin m ↪ Fin q, (f (points ∘ labels ∘ e) : ℝ) := by
  classical
  let G : (Fin m ↪ Fin q) ↪ (Fin m ↪ Fin N) :=
    ⟨fun e => e.trans labels, by
      intro e e' h
      apply Function.Embedding.ext
      intro i
      apply labels.injective
      exact congrArg (fun a : Fin m ↪ Fin N => a i) h⟩
  let s := Finset.univ.map G
  have hZero (e : Fin m ↪ Fin N) (hne : e ∉ s) : (f (points ∘ e) : ℝ) = 0 := by
    by_contra hNonzero
    have hSupp : points ∘ e ∈ Function.support f := by
      exact fun hz => hNonzero (by rw [hz, NNReal.coe_zero])
    have hAll : ∀ i, ∃ j, labels j = e i := by
      intro i
      change e i ∈ Set.range labels
      rw [hLabels]
      exact mem_univ_pi.mp (hf hSupp) i
    choose back hBack using hAll
    let b : Fin m ↪ Fin q := ⟨back, fun i j hij =>
      e.injective (by simpa only [hBack i, hBack j] using congrArg labels hij)⟩
    apply hne
    refine Finset.mem_map.mpr ⟨b, Finset.mem_univ _, ?_⟩
    apply Function.Embedding.ext
    intro i
    exact hBack i
  calc
    _ = ∑ e ∈ s, (f (points ∘ e) : ℝ) := (Finset.sum_subset (Finset.subset_univ _)
      (fun e _ hne => hZero e hne)).symm
    _ = _ := Finset.sum_map _ _ _

private theorem phaseFactorialTest_eq_windowSum {m q : ℕ} {S : PhaseModel}
    {ω : S.Sample} {κ : Kernel S.Sample (Angles m)} {A : Set ℝ} (hA : MeasurableSet A)
    (hRealizes : κ ω = (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω))
    (f : C_c(Angles m, ℝ≥0)) (hf : Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => A))
    (points : Fin q ↪ ℝ) (hPoints : Set.range points = phasePoints S ω ∩ A) :
    phaseFactorialTest κ f ω = ∑ e : Fin m ↪ Fin q, (f (points ∘ e) : ℝ) := by
  classical
  let W := Set.pi Set.univ (fun _ : Fin m => A)
  let G : (Fin m ↪ Fin q) ↪ Angles m :=
    ⟨fun e => points ∘ e, by
      intro e e' h
      apply Function.Embedding.ext
      intro i
      exact points.injective (congrFun h i)⟩
  let s := Finset.univ.map G
  have hSet : W ∩ phaseOrderedDistinctTuples S ω = (s : Set (Angles m)) := by
    ext x
    constructor
    · intro hx
      have hs (i : Fin m) : x i ∈ Set.range points := by
        rw [hPoints]
        exact ⟨hx.2.2 i, mem_univ_pi.mp hx.1 i⟩
      choose back hBack using hs
      let e : Fin m ↪ Fin q := ⟨back, fun i j hij =>
        hx.2.1 (by simpa only [hBack i, hBack j] using congrArg points hij)⟩
      exact Finset.mem_map.mpr ⟨e, Finset.mem_univ _, funext hBack⟩
    · intro hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
      have hs (i : Fin m) : points (e i) ∈ phasePoints S ω ∩ A := by
        rw [← hPoints]
        exact Set.mem_range_self _
      refine ⟨mem_univ_pi.mpr (fun i => (hs i).2), ?_⟩
      exact ⟨points.injective.comp e.injective, fun i => (hs i).1⟩
  have hSupp : Function.support (fun x => (f x : ℝ≥0∞)) ⊆ W := fun x hx =>
    hf (fun hz => hx (by change (f x : ℝ≥0∞) = 0; rw [hz, ENNReal.coe_zero]))
  have hW : MeasurableSet W := MeasurableSet.univ_pi (fun _ => hA)
  unfold phaseFactorialTest
  rw [← setLIntegral_eq_of_support_subset hSupp, hRealizes, Measure.restrict_restrict hW, hSet,
    lintegral_finset]
  simp only [Measure.count_singleton, mul_one]
  rw [Finset.sum_map, ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

private theorem finiteTest_tendsto_of_match {β : ℝ} {S : PhaseModel}
    (C : SineSpectralCoupling β S) {ω : C.Sample} {m q L : ℕ}
    {κ : Kernel S.Sample (Angles m)} {R : ℝ}
    (f : C_c(Angles m, ℝ≥0))
    (hf : Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => Ioo (-R) R))
    (hRealizes : κ (C.phaseSample ω) =
      (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S (C.phaseSample ω)))
    (points : Fin q ↪ ℝ) (labels : (n : ℕ) → Fin q ↪ Fin (n + L))
    (hPoints : Set.range points = phasePoints S (C.phaseSample ω) ∩ Ioo (-R) R)
    (hLabels : ∀ n, Set.range (labels n) =
          {i | ((n + L : ℕ) : ℝ) * C.angles (n + L) ω i ∈ Ioo (-R) R})
    (hMove : ∀ i : Fin q, Tendsto
      (fun n : ℕ => ((n + L : ℕ) : ℝ) * C.angles (n + L) ω (labels n i))
      atTop (𝓝 (points i))) :
    Tendsto (fun N : ℕ => finiteCorrelationTest (N := N) f (C.angles N ω)) atTop
      (𝓝 (phaseFactorialTest κ f (C.phaseSample ω))) := by
  rw [phaseFactorialTest_eq_windowSum measurableSet_Ioo hRealizes f hf points hPoints]
  apply (tendsto_add_atTop_iff_nat L).mp
  let values (n : ℕ) (i : Fin (n + L)) : ℝ := ((n + L : ℕ) : ℝ) * C.angles (n + L) ω i
  have hlim (e : Fin m ↪ Fin q) :
      Tendsto (fun n => (f (values n ∘ labels n ∘ e) : ℝ)) atTop
        (𝓝 (f (points ∘ e) : ℝ)) := by
    have hTuple : Tendsto (fun n => values n ∘ labels n ∘ e) atTop (𝓝 (points ∘ e)) :=
      tendsto_pi_nhds.mpr fun i => hMove (e i)
    exact ((NNReal.continuous_coe.comp f.continuous).tendsto (points ∘ e)).comp hTuple
  have H := tendsto_finsetSum Finset.univ (fun e _ => hlim e)
  apply H.congr
  intro n
  exact (sum_factorial_eq_matched f hf (values n) (labels n) (hLabels n)).symm

private theorem ae_finiteTest_tendsto_of_spectralCoupling {β : ℝ} {S : PhaseModel}
    (C : SineSpectralCoupling β S) (hS : IsPhaseModel S β 0) {m : ℕ}
    {κ : Kernel S.Sample (Angles m)}
    (hRealizes : ∀ᵐ ω ∂S.law, κ ω =
      (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω))
    (f : C_c(Angles m, ℝ≥0)) :
    ∀ᵐ ω ∂C.law, Tendsto (fun N : ℕ => finiteCorrelationTest (N := N) f (C.angles N ω)) atTop
      (𝓝 (phaseFactorialTest κ f (C.phaseSample ω))) := by
  obtain ⟨R, hR, hf⟩ := compactTest_supported_in_window f
  have hminus := C.phaseLaw.quasiMeasurePreserving.ae (ae_notMem_phasePoints hS (-R))
  have hplus := C.phaseLaw.quasiMeasurePreserving.ae (ae_notMem_phasePoints hS R)
  have hKernel := C.phaseLaw.quasiMeasurePreserving.ae hRealizes
  filter_upwards [C.localMatch R hR, hminus, hplus, hKernel] with ω hω hm hp hk
  obtain ⟨q, L, points, labels, hP, hL, hT⟩ := hω hm hp
  exact finiteTest_tendsto_of_match C f hf hk points labels hP hL hT

private theorem measurable_spectralCoupling_angles {β : ℝ} {S : PhaseModel}
    (C : SineSpectralCoupling β S) (N : ℕ) : Measurable (C.angles N) := by
  cases N with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n => exact (C.finiteLaw (n + 1) (Nat.succ_pos n)).measurable

/-- The common-space indexed spectral convergence implies the factorial
test local limit, by exact reindexing on a compact window and bounded convergence. -/
theorem sineBetaFactorialLocalLimit_of_spectralCoupling {β : ℝ} {S : PhaseModel}
    (C : SineSpectralCoupling β S) (hS : IsPhaseModel S β 0) {m : ℕ}
    (hκ : HasPhaseFactorialKernel S m) : Nonempty (SineBetaFactorialLocalLimit β m S) := by
  obtain ⟨κ, hκ⟩ := hκ
  refine ⟨⟨κ, hκ, ?_⟩⟩
  intro f g
  have := hS.1
  have : IsProbabilityMeasure C.law :=
    ⟨by
      simpa only [C.phaseLaw.map_eq, measure_univ, preimage_univ] using
        (Measure.map_apply (μ := C.law) C.phaseLaw.measurable (MeasurableSet.univ (α := S.Sample))).symm⟩
  have hX (N : ℕ) : Measurable (finiteCorrelationTest (N := N) f) :=
    (continuous_finiteFactorialSum (NNReal.continuous_coe.comp f.continuous)).measurable
  have hY : Measurable (phaseFactorialTest κ f) :=
    (ENNReal.continuous_coe.measurable.comp f.continuous.measurable).lintegral_kernel.ennreal_toReal
  have hAE := ae_finiteTest_tendsto_of_spectralCoupling C hS hκ f
  have H : Tendsto (fun N : ℕ => ∫ ω, g (finiteCorrelationTest (N := N) f (C.angles N ω)) ∂C.law)
      atTop (𝓝 (∫ ω, g (phaseFactorialTest κ f (C.phaseSample ω)) ∂C.law)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    · exact Eventually.of_forall fun N =>
        (g.continuous.measurable.comp ((hX N).comp (measurable_spectralCoupling_angles C N))).aestronglyMeasurable
    · exact Eventually.of_forall fun N => Eventually.of_forall fun ω =>
        BoundedContinuousFunction.norm_coe_le_norm g _
    · exact integrable_const _
    · exact hAE.mono (fun ω hω => (g.continuous.tendsto _).comp hω)
  have hTarget :
      (∫ ω, g (phaseFactorialTest κ f (C.phaseSample ω)) ∂C.law) =
        ∫ ω, g (phaseFactorialTest κ f ω) ∂S.law := by
    have hMap := (integral_map (μ := C.law) C.phaseLaw.measurable.aemeasurable
      (g.continuous.measurable.comp hY).aestronglyMeasurable).symm
    simpa only [Function.comp_apply, C.phaseLaw.map_eq] using hMap
  rw [hTarget] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have h := C.finiteLaw N hN
  have hMap := (integral_map (μ := C.law) h.measurable.aemeasurable
    (g.continuous.measurable.comp (hX N)).aestronglyMeasurable).symm
  simpa only [Function.comp_apply, h.map_eq] using hMap

end SineBetaMom

end
