module

public import SineBetaMom.HyperbolicWeightedStep
public import SineBetaMom.HyperbolicBrownianPath
import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Instances.Rat

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace SineBetaMom

private abbrev SourceNonnegRat := {q : ℚ // 0 ≤ q}

private noncomputable def sourceEarlierRat (t : ℝ) (n : ℕ) : SourceNonnegRat :=
  ⟨max ((Real.exists_seq_rat_strictMono_tendsto t).choose n) 0, le_max_right _ _⟩

private theorem sourceEarlierRat_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ((sourceEarlierRat t n).val : ℝ) ≤ t := by
  rw [sourceEarlierRat, Rat.cast_max, Rat.cast_zero]
  exact max_le ((Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.1 n).le ht

private theorem sourceEarlierRat_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ((sourceEarlierRat t n).val : ℝ)) atTop (𝓝 t) := by
  have h := (Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.2
  simpa only [sourceEarlierRat, Rat.cast_max, Rat.cast_zero, max_eq_left ht] using
    h.max (tendsto_const_nhds (x := (0 : ℝ)))

/-- A continuous horizontal observation whose initial sums converge in
probability admits a pointwise-zero, raw-past adapted version. Agreement
holds on one full-measure event for every real time. -/
theorem exists_hyperbolicEndpointSourceAdaptedVersion {P : PhaseModel} (c : ℝ)
    {H : P.Sample → OneSidedRealPath} (hH0 : ∀ᵐ p ∂P.law, H p 0 = 0)
    (hLeft : ∀ t ≥ 0, TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P c 0 t)
      atTop (fun p => H p t.toNNReal)) :
    ∃ X : ℝ → P.Sample → ℝ,
      (∀ p, X 0 p = 0) ∧
      (∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) inferInstance (X t)) ∧
      ∀ᵐ p ∂P.law, ∀ t : ℝ, X t p = H p t.toNNReal := by
  classical
  have hVersion (q : SourceNonnegRat) :
      ∃ F : P.Sample → ℝ, @Measurable P.Sample ℝ (noisePast P (q.val : ℝ)) inferInstance F ∧
        F =ᵐ[P.law] fun p => H p (q.val : ℝ).toNNReal := by
    have hq : (0 : ℝ) ≤ q.val := by exact_mod_cast q.property
    obtain ⟨k,_,hk⟩ := (hLeft q.val hq).exists_seq_tendsto_ae
    let F (p : P.Sample) := limUnder atTop (fun n => hyperbolicNormalizedLeftSum P c 0 q.val (k n) p)
    refine ⟨F,?_,hk.mono fun _ hp => hp.limUnder_eq⟩
    let _ : MeasurableSpace P.Sample := noisePast P (q.val : ℝ)
    exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (measurable_hyperbolicNormalizedLeftSum_past P c hq le_rfl (k n)).stronglyMeasurable).measurable
  choose F hF hFE using hVersion
  let X (t : ℝ) (p : P.Sample) := if 0 < t then limUnder atTop (fun n => F (sourceEarlierRat t n) p) else 0
  refine ⟨X,fun p => by simp [X],?_,?_⟩
  · intro t ht
    by_cases htp : 0 < t
    · let _ : MeasurableSpace P.Sample := noisePast P t
      have hFm (n : ℕ) : Measurable (F (sourceEarlierRat t n)) :=
        (hF _).mono (monotone_noisePast P (sourceEarlierRat_le ht n)) le_rfl
      simpa only [X,ite_eq_left htp] using
        (StronglyMeasurable.limUnder (l := atTop) fun n => (hFm n).stronglyMeasurable).measurable
    · let _ : MeasurableSpace P.Sample := noisePast P t
      simpa only [X,ite_eq_right htp] using (measurable_const (a := (0 : ℝ)))
  · have hEvent : ∀ᵐ p ∂P.law, ∀ q : SourceNonnegRat, F q p = H p (q.val : ℝ).toNNReal :=
      ae_all_iff.mpr hFE
    filter_upwards [hH0,hEvent] with p hp hq t
    by_cases ht : 0 < t
    · simp only [X,ite_eq_left ht,hq]
      exact (((continuous_extendOneSidedPath (H p)).continuousAt.tendsto).comp
        (sourceEarlierRat_tendsto ht.le)).limUnder_eq
    · simp only [X,ite_eq_right ht, Real.toNNReal_of_nonpos (not_lt.mp ht), hp]

end SineBetaMom

end
