module

public import SineBetaMom.HyperbolicEndpointPearson
import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- A one-sided continuous path restarted from its value at a fixed time. -/
def oneSidedBrownianShift (t : ℝ≥0) (b : OneSidedRealPath) : OneSidedRealPath where
  toFun u := b (t+u) - b t
  continuous_toFun := (b.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

@[simp] theorem oneSidedBrownianShift_apply (t : ℝ≥0) (b : OneSidedRealPath) (u : ℝ≥0) :
    oneSidedBrownianShift t b u = b (t+u)-b t := rfl

private theorem extend_oneSidedBrownianShift (t : ℝ≥0) (b : OneSidedRealPath) {u : ℝ} (hu : 0 ≤ u) :
    extendOneSidedPath (oneSidedBrownianShift t b) u =
      extendOneSidedPath b ((t:ℝ)+u) - extendOneSidedPath b (t:ℝ) := by
  unfold extendOneSidedPath
  rw [oneSidedBrownianShift_apply, Real.toNNReal_add (NNReal.coe_nonneg t) hu, Real.toNNReal_coe]

private theorem hyperbolicHeight_restart_mul (c t u : ℝ) (B : ℝ → ℝ) :
    hyperbolicHeight c B (t+u) = hyperbolicHeight c B t *
      hyperbolicHeight c (fun s => B (t+s) - B t) u := by
  unfold hyperbolicHeight
  rw [← Real.exp_add]
  congr 1
  ring

/-- Splitting the total variance clock at a nonnegative time gives the
square of the current height times the total clock of the restarted path. -/
theorem hyperbolicTotalClock_sub_clock_eq_restarted {c : ℝ} {b : OneSidedRealPath} (t : ℝ≥0)
    (hI : IntegrableOn (fun s => (hyperbolicHeight c (extendOneSidedPath b) s)^2) (Ioi (0:ℝ))) :
    hyperbolicTotalClock c (extendOneSidedPath b) - hyperbolicClock c (extendOneSidedPath b) (t:ℝ) =
      (hyperbolicHeight c (extendOneSidedPath b) (t:ℝ))^2 *
        hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b)) := by
  let B := extendOneSidedPath b
  let F (u : ℝ) := (hyperbolicHeight c B u)^2
  have ht := NNReal.coe_nonneg t
  have hTail : IntegrableOn F (Ioi (t:ℝ)) := hI.mono_set fun _ h => ht.trans_lt h
  have hPast : IntegrableOn F (Ioc (0:ℝ) (t:ℝ)) := hI.mono_set fun _ h => h.1
  have hSplit : hyperbolicTotalClock c B - hyperbolicClock c B (t:ℝ) = ∫ u in Ioi (t:ℝ), F u := by
    rw [hyperbolicTotalClock, hyperbolicClock, intervalIntegral.integral_of_le ht,
      ← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hPast hTail]
    ring
  let e := MeasurableEquiv.addLeft (t:ℝ)
  have hMap : (volume : Measure ℝ).map e = volume := map_add_left_eq_self volume _
  have hPre : e ⁻¹' Ioi (t:ℝ) = Ioi 0 := by
    ext s
    change (t:ℝ) < (t:ℝ)+s ↔ 0 < s
    constructor <;> intro h <;> linarith
  have hTrans : (∫ u in Ioi (t:ℝ), F u) = ∫ s in Ioi (0:ℝ), F ((t:ℝ)+s) := by
    have h := setIntegral_map_equiv (μ := volume) e F (Ioi (t:ℝ))
    rw [hMap,hPre] at h
    exact h
  rw [hSplit,hTrans,hyperbolicTotalClock, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change (hyperbolicHeight c B ((t:ℝ)+u))^2 =
    (hyperbolicHeight c B (t:ℝ))^2 * (hyperbolicHeight c (extendOneSidedPath (oneSidedBrownianShift t b)) u)^2
  have hVal : hyperbolicHeight c (extendOneSidedPath (oneSidedBrownianShift t b)) u =
      hyperbolicHeight c (fun s => B ((t:ℝ)+s)-B (t:ℝ)) u := by
    unfold hyperbolicHeight
    rw [extend_oneSidedBrownianShift t b hu.le]
  rw [hyperbolicHeight_restart_mul, mul_pow, hVal]

/-- Every nonempty positive-time tail has strictly positive variance when
the total variance integral is finite. -/
theorem hyperbolicClock_lt_totalClock {c : ℝ} {b : OneSidedRealPath} (t : ℝ≥0)
    (hI : IntegrableOn (fun u => (hyperbolicHeight c (extendOneSidedPath b) u)^2) (Ioi (0:ℝ))) :
    hyperbolicClock c (extendOneSidedPath b) (t:ℝ) < hyperbolicTotalClock c (extendOneSidedPath b) := by
  let F (u : ℝ) := (hyperbolicHeight c (extendOneSidedPath b) u)^2
  have ht := NNReal.coe_nonneg t
  have hTail : IntegrableOn F (Ioi (t:ℝ)) := hI.mono_set fun _ h => ht.trans_lt h
  have hPast : IntegrableOn F (Ioc (0:ℝ) (t:ℝ)) := hI.mono_set fun _ h => h.1
  have hSup : Function.support F = univ := by
    ext u
    simp [Function.mem_support, F, hyperbolicHeight, Real.exp_ne_zero]
  have hPositive : 0 < ∫ u in Ioi (t:ℝ), F u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hTail,
      hSup, univ_inter]
    exact isOpen_Ioi.measure_pos volume ⟨(t:ℝ)+1, by simp⟩
  unfold hyperbolicClock hyperbolicTotalClock
  rw [intervalIntegral.integral_of_le ht, ← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hPast hTail]
  exact lt_add_of_pos_right _ hPositive

/-- On one full-measure event a Brownian clock is finite, every interval
starting at zero is below the strictly positive total variation, and the
exact restart identity holds simultaneously at every time. -/
theorem ae_hyperbolicEndpointRestartClock {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ b ∂μ, IntegrableOn (fun u => (hyperbolicHeight c (extendOneSidedPath b) u)^2) (Ioi (0:ℝ)) ∧
      ∀ t : ℝ≥0, 0 ≤ hyperbolicClock c (extendOneSidedPath b) (t:ℝ) ∧
        hyperbolicClock c (extendOneSidedPath b) (t:ℝ) < hyperbolicTotalClock c (extendOneSidedPath b) ∧
        hyperbolicTotalClock c (extendOneSidedPath b) - hyperbolicClock c (extendOneSidedPath b) (t:ℝ) =
          (hyperbolicHeight c (extendOneSidedPath b) (t:ℝ))^2 *
            hyperbolicTotalClock c (extendOneSidedPath (oneSidedBrownianShift t b)) := by
  filter_upwards [ae_oneSidedBrownian_sublinear hB] with b hb
  have hC := continuous_extendOneSidedPath b
  obtain ⟨M, _, hM⟩ := eventually_bounded_by_linear_of_sublinear hC
    (tendsto_div_extendOneSidedPath hb) (c/2) (by positivity)
  have hI := integrableOn_hyperbolicHeight_sq hC (show c/2<c by linarith) hM 0 le_rfl
  exact ⟨hI, fun t => ⟨hyperbolicClock_nonneg _ _ t.coe_nonneg,
    hyperbolicClock_lt_totalClock t hI, hyperbolicTotalClock_sub_clock_eq_restarted t hI⟩⟩

end SineBetaMom

end
