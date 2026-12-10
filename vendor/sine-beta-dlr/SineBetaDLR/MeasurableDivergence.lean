module

public import SineBetaDLR.MeasurableLocalField
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Actual smooth compact tests with a common compact support bound. -/
structure SmoothBallTest (n : ℕ) where
  toFun : Plane → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  support_subset : tsupport toFun ⊆ localFieldBall n

instance (n : ℕ) : CoeFun (SmoothBallTest n) (fun _ => Plane → ℝ) := ⟨SmoothBallTest.toFun⟩

theorem SmoothBallTest.hasCompactSupport {n : ℕ} (t : SmoothBallTest n) : HasCompactSupport t :=
  (isCompact_closedBall (0 : Plane) ((n : ℝ) + 1)).of_isClosed_subset
    (isClosed_tsupport _) t.support_subset

def smoothBallTestJet {n : ℕ} (t : SmoothBallTest n) :
    C(Plane, ℝ) × C(Plane, Plane →L[ℝ] ℝ) :=
  (⟨t, t.smooth.continuous⟩, ⟨fderiv ℝ t, t.smooth.continuous_fderiv (by simp)⟩)

instance smoothBallTestTopology (n : ℕ) : TopologicalSpace (SmoothBallTest n) :=
  .induced smoothBallTestJet inferInstance

instance smoothBallTestSecondCountable (n : ℕ) : SecondCountableTopology (SmoothBallTest n) :=
  (show Topology.IsInducing (@smoothBallTestJet n) from ⟨rfl⟩).secondCountableTopology

instance smoothBallTestNonempty (n : ℕ) : Nonempty (SmoothBallTest n) :=
  ⟨⟨0, contDiff_const, by simp⟩⟩

theorem continuous_smoothBallTest_value (n : ℕ) :
    Continuous (fun p : SmoothBallTest n × Plane => p.1 p.2) := by
  have hj : Continuous (@smoothBallTestJet n) := continuous_induced_dom
  exact continuous_eval.comp ((continuous_fst.comp hj).comp continuous_fst |>.prodMk continuous_snd)

theorem continuous_smoothBallTest_fderiv (n : ℕ) :
    Continuous (fun p : SmoothBallTest n × Plane => fderiv ℝ p.1.toFun p.2) := by
  have hj : Continuous (@smoothBallTestJet n) := continuous_induced_dom
  exact continuous_eval.comp ((continuous_snd.comp hj).comp continuous_fst |>.prodMk continuous_snd)

/-- A countable family of source-smooth tests, dense for values and first
derivatives uniformly on compact sets, with the support bound retained. -/
def determiningBallTest (n i : ℕ) : SmoothBallTest n := denseSeq (SmoothBallTest n) i

theorem denseRange_determiningBallTest (n : ℕ) : DenseRange (determiningBallTest n) :=
  denseRange_denseSeq _

def divergenceResidual (γ : Configuration) (E : Plane → Plane) (φ : Plane → ℝ) : ℝ :=
  (∫ X, fderiv ℝ φ X (E X)) -
    2 * Real.pi * ((∫ x, φ (onAxis x) ∂γ.measure) - ∫ x, φ (onAxis x))

private theorem continuous_test_charge_integral (n : ℕ) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    Continuous (fun t : SmoothBallTest n => ∫ x, t (onAxis x) ∂μ) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support
    (k := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) (isCompact_Icc)
  · exact ((continuous_smoothBallTest_value n).comp
      (continuous_fst.prodMk (continuous_onAxis.comp continuous_snd))).continuousOn
  · intro t x _ hx
    have hax : onAxis x ∉ localFieldBall n := by
      simpa [localFieldBall, Metric.mem_closedBall, dist_zero_right, norm_onAxis, abs_le] using hx
    exact image_eq_zero_of_notMem_tsupport (fun ht => hax (t.support_subset ht))

theorem continuous_test_divergenceResidual (n : ℕ) (γ : Configuration)
    (E : Plane → Plane) (hE : LocallyIntegrable E volume) :
    Continuous (fun t : SmoothBallTest n => divergenceResidual γ E t) := by
  have hk : IsCompact (localFieldBall n) := isCompact_closedBall _ _
  have hfield : Continuous (fun t : SmoothBallTest n => ∫ X, fderiv ℝ t.toFun X (E X)) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (g := E) (f := fun (t : SmoothBallTest n) X => fderiv ℝ t.toFun X)
      (μ := (volume : Measure Plane)) (s := univ)
      (ContinuousLinearMap.apply ℝ ℝ) hk
    · exact (continuous_smoothBallTest_fderiv n).continuousOn
    · intro t X _ hX
      exact fderiv_of_notMem_tsupport ℝ (fun ht => hX (t.support_subset ht))
    · exact hE.integrableOn_isCompact hk
  exact hfield.sub (continuous_const.mul
    ((continuous_test_charge_integral n γ.measure).sub (continuous_test_charge_integral n volume)))

/-- Testing the countable family is exactly the original distributional
equation, with no change to the permitted smooth compact tests. -/
theorem divergenceCompatible_iff_determiningBallTest (γ : Configuration)
    (E : Plane → Plane) (hE : LocallyIntegrable E volume) :
    DivergenceCompatible γ E ↔ ∀ n i : ℕ, divergenceResidual γ E (determiningBallTest n i) = 0 := by
  constructor
  · intro h n i
    exact sub_eq_zero.mpr (h _ (determiningBallTest n i).smooth
      (determiningBallTest n i).hasCompactSupport)
  · intro h φ hs hc
    obtain ⟨r, _, hr⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    let t : SmoothBallTest n := ⟨φ, hs, hr.trans
      (Metric.closedBall_subset_closedBall (by linarith : r ≤ (n : ℝ) + 1))⟩
    have hall : (fun t : SmoothBallTest n => divergenceResidual γ E t) = fun _ => 0 := by
      apply (denseRange_determiningBallTest n).equalizer
        (continuous_test_divergenceResidual n γ E hE) continuous_const
      funext i
      exact h n i
    have ht := congrFun hall t
    exact sub_eq_zero.mp ht

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

def codeDivergenceResidual (φ : Plane → ℝ) (p : Configuration × CompatibleLocalFieldCode q) : ℝ :=
  divergenceResidual p.1 (fun X => borelLocalFieldRepresentative q (p.2, X)) φ

theorem measurable_codeDivergenceResidual (φ : Plane → ℝ)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    Measurable (codeDivergenceResidual q φ) := by
  have hder : Measurable (fderiv ℝ φ) := (hs.continuous_fderiv (by simp)).measurable
  have hm : Measurable (fun p : CompatibleLocalFieldCode q × Plane =>
      fderiv ℝ φ p.2 (borelLocalFieldRepresentative q p)) := by
    have happ : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happ.measurable.comp
      ((hder.comp measurable_snd).prodMk (measurable_borelLocalFieldRepresentative q))
  have hi : Measurable (fun ξ : CompatibleLocalFieldCode q =>
      ∫ X, fderiv ℝ φ X (borelLocalFieldRepresentative q (ξ, X))) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable (fun γ : Configuration => ∫ x, φ (onAxis x) ∂γ.measure) :=
    measurable_counting_integral (hs.continuous.comp continuous_onAxis).measurable
  exact (hi.comp measurable_snd).sub
    (measurable_const.mul ((hc.comp measurable_fst).sub measurable_const))

/-- The Borel graph of the exact divergence equation on configurations and
the compatible local Lq code space. No measurable point-energy assertion is used. -/
theorem measurableSet_divergenceCompatible_code :
    MeasurableSet {p : Configuration × CompatibleLocalFieldCode q |
      DivergenceCompatible p.1 (fun X => borelLocalFieldRepresentative q (p.2, X))} := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  have he : {p : Configuration × CompatibleLocalFieldCode q |
      DivergenceCompatible p.1 (fun X => borelLocalFieldRepresentative q (p.2, X))} =
      ⋂ n : ℕ, ⋂ i : ℕ,
        {p : Configuration × CompatibleLocalFieldCode q |
          codeDivergenceResidual q (determiningBallTest n i) p = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact divergenceCompatible_iff_determiningBallTest p.1 _
      ((locallyLq_borelLocalFieldRepresentative q p.2).locallyIntegrable hq)
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (measurable_codeDivergenceResidual q _ (determiningBallTest n i).smooth)
      measurable_const

/-- The graph describes the original weak divergence condition on field
classes; passing to the jointly Borel representative does not change it. -/
theorem divergenceCompatible_borelRepresentative_code_iff (γ : Configuration)
    (E : Plane → Plane) (hE : LocallyLq q E) :
    DivergenceCompatible γ
      (fun X => borelLocalFieldRepresentative q (codeLocalField q E hE, X)) ↔
      DivergenceCompatible γ E := by
  have hae := borelLocalFieldRepresentative_code_ae q E hE
  exact ⟨fun h => h.congr_ae hae, fun h => h.congr_ae hae.symm⟩

end
end SineBetaDLR
end
