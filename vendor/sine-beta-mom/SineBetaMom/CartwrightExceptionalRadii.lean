module

public import SineBetaMom.CartwrightGoodRadii
import Mathlib.Data.Finset.CastCard
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

@[expose] public section

open ENNReal Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Removing a set of finite logarithmic length leaves good radii within
every fixed relative tolerance of a sufficiently large cutoff. -/
theorem hasNearbyGoodZeroRadii_of_finite_logarithmic_length {good : Set ℝ}
    (hMeas : MeasurableSet good)
    (hFin : (∫⁻ r in goodᶜ ∩ Ici (1 : ℝ), ENNReal.ofReal r⁻¹) < ⊤) :
    hasNearbyGoodZeroRadii good := by
  intro η hη
  let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r⁻¹
  let B := goodᶜ ∩ Ici (1 : ℝ)
  have hB : MeasurableSet B := hMeas.compl.inter measurableSet_Ici
  let μ : Measure ℝ := volume.withDensity w
  let ν := μ.restrict B
  have hν : ν univ < ⊤ := by
    rw [show ν univ = μ B from Measure.restrict_apply_univ B]
    exact (withDensity_apply w hB).trans_lt hFin
  have hI : (⋂ M : ℝ, Ici M) = (∅ : Set ℝ) := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have h := (mem_iInter.mp hx) (x + 1)
    linarith [(show x + 1 ≤ x from h)]
  have hTail : Tendsto (fun M : ℝ => ν (Ici M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun M : ℝ => Ici M)
      (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ => Ici_subset_Ici.mpr)
      ⟨1, ne_top_of_le_ne_top hν.ne (measure_mono (subset_univ _))⟩
    rw [hI, measure_empty] at h
    exact h
  let δ := η / (1 + η)
  have hη₀ : 0 < 1 + η := by positivity
  have hδ : 0 < δ := div_pos hη hη₀
  obtain ⟨M, hM⟩ := (hTail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  let a₀ := max 1 M
  filter_upwards [eventually_ge_atTop ((1 + η) * a₀)] with R hR
  let a := R / (1 + η)
  have ha : a₀ ≤ a := (le_div_iff₀ hη₀).mpr (by linarith)
  have ha₁ : 1 ≤ a := (le_max_left ..).trans ha
  have haM : M ≤ a := (le_max_right ..).trans ha
  have hR₀ : 0 < R := lt_of_lt_of_le (mul_pos hη₀ (zero_lt_one.trans_le (le_max_left 1 M))) hR
  have haR : a < R := (div_lt_iff₀ hη₀).mpr (by nlinarith)
  by_contra hNone
  have hBAD : Ioc a R ⊆ Ici M ∩ B := by
    intro x hx
    refine ⟨haM.trans hx.1.le, ?_, ha₁.trans hx.1.le⟩
    exact fun hxG => hNone ⟨x, hxG, hx.1.le, hx.2⟩
  have hBelow : μ (Ioc a R) ≤ ν (Ici M) := by
    rw [show ν (Ici M) = μ (Ici M ∩ B) from Measure.restrict_apply measurableSet_Ici]
    exact measure_mono hBAD
  have hAbove : ENNReal.ofReal δ ≤ μ (Ioc a R) := by
    have hV : (∫⁻ _x in Ioc a R, ENNReal.ofReal R⁻¹) ≤ ∫⁻ x in Ioc a R, w x := by
      apply lintegral_mono_ae
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ hR₀ (zero_lt_one.trans_le (ha₁.trans hx.1.le))).mpr hx.2)
    rw [withDensity_apply _ measurableSet_Ioc, ← show
      (∫⁻ _x in Ioc a R, ENNReal.ofReal R⁻¹) = ENNReal.ofReal δ from by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR₀.le)]
        congr 1
        dsimp [a, δ]
        field_simp
        ring]
    exact hV
  exact (not_le_of_gt hM) (hAbove.trans hBelow)

/-- The uniform Cartwright indicator asymptotic outside the exceptional
disks implies exactly the circle-averaged error used in the factorization. -/
theorem tendsto_cartwrightIndicatorError_of_uniform {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (σ : ℝ) {l : Filter ℝ} (hR : ∀ᶠ R in l, 0 < R)
    (hError : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in l, ∀ z ∈ sphere (0 : ℂ) R,
      abs (Real.log ‖f z‖ - σ * |z.im|) / R ≤ ε) :
    Tendsto (fun R => Real.circleAverage (fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R)
      0 R) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR, hError (ε / 2) (half_pos hε)] with R hR he
  let v : ℂ → ℝ := fun z => abs (Real.log ‖f z‖ - σ * |z.im|) / R
  have hL : CircleIntegrable (fun z : ℂ => Real.log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => (hf.analyticAt z).meromorphicAt)
  have hC : Continuous (fun z : ℂ => σ * |z.im|) := by fun_prop
  have hP : CircleIntegrable (fun z : ℂ => σ * |z.im|) 0 R :=
    (hC.comp (continuous_circleMap 0 R)).intervalIntegrable 0 _
  have hV : CircleIntegrable v 0 R := (hL.sub hP).abs.div_const _
  have hV₀ : 0 ≤ Real.circleAverage v 0 R := Real.circleAverage_nonneg_of_nonneg fun _ _ => by
    exact div_nonneg (abs_nonneg _) hR.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hV₀]
  exact (Real.circleAverage_mono_on_of_le_circle hV fun z hz => he z (by rwa [abs_of_pos hR] at hz)).trans_lt
    (half_lt_self hε)

/-- Replacing Levin's closed cutoffs by strict ones changes each real count
by at most two. The limiting count divided by the radius is the same. -/
theorem tendsto_strictZeroCount_of_closed {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (P : ℝ → Prop) [DecidablePred P] {d : ℝ}
    (hCount : Tendsto (fun R => (((hLocal R).toFinset.filter P).card : ℝ) / R) atTop (𝓝 d)) :
    Tendsto (fun R => (((symmetricTruncation points R).filter P).card : ℝ) / R) atTop (𝓝 d) := by
  classical
  let s (R : ℝ) := (symmetricTruncation points R).filter P
  let u (R : ℝ) := (hLocal R).toFinset.filter P
  have hCount' : Tendsto (fun R => (u R).card / R) atTop (𝓝 d) := hCount
  have hB : ∀ᶠ R : ℝ in atTop, ‖((u R).card : ℝ) / R - ((s R).card : ℝ) / R‖ ≤ 2 * R⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hSub : s R ⊆ u R := by
      intro x hx
      obtain ⟨hxP, hxA⟩ := (mem_symmetricTruncation_of_finite (hLocal R)).mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨(hLocal R).mem_toFinset.mpr ⟨hxP, abs_le.mp hxA.le⟩, (Finset.mem_filter.mp hx).2⟩
    have hDiff : u R \ s R ⊆ ({-R, R} : Finset ℝ) := by
      intro x hx
      obtain ⟨hU, hS⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hD, hPred⟩ := Finset.mem_filter.mp hU
      have hxP := ((hLocal R).mem_toFinset.mp hD).1
      have hxB := abs_le.mpr ((hLocal R).mem_toFinset.mp hD).2
      have hxL : R ≤ |x| := not_lt.mp (fun h => hS (Finset.mem_filter.mpr
        ⟨(mem_symmetricTruncation_of_finite (hLocal R)).mpr ⟨hxP, h⟩, hPred⟩))
      have he := le_antisymm hxB hxL
      rcases le_or_gt 0 x with hpos | hneg
      · rw [abs_of_nonneg hpos] at he
        simp [he]
      · rw [abs_of_neg hneg] at he
        simp [neg_eq_iff_eq_neg.mp he]
    have hC : (u R \ s R).card ≤ 2 := (Finset.card_le_card hDiff).trans Finset.card_le_two
    rw [Real.norm_eq_abs, ← sub_div, ← Finset.cast_card_sdiff hSub, abs_of_nonneg (by positivity),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (inv_nonneg.mpr hR.le)
  have hLim : Tendsto (fun R => ((u R).card : ℝ) / R - ((s R).card : ℝ) / R) atTop (𝓝 0) :=
    squeeze_zero_norm' hB (by simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
  rw [← sub_zero d]
  exact (hCount'.sub hLim).congr fun R => by ring

end SineBetaMom

end
