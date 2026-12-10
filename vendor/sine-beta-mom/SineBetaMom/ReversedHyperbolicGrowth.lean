module

public import SineBetaMom.HyperbolicBrownianPath
public import SineBetaMom.BrownianGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Positive physical time corresponding to the negative log time. -/
noncomputable def reversedHyperbolicPhysicalTime (β t : ℝ) : ℝ :=
  -(4/β) * Real.log t

/-- The upward Brownian height in the real-tilt reversed reference. -/
noncomputable def reversedHyperbolicUpwardY (β δ : ℝ) (B : OneSidedRealPath) (t : ℝ) : ℝ :=
  hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath B) (reversedHyperbolicPhysicalTime β t)

/-- The horizontal coordinate from the independent Brownian variance clock. -/
noncomputable def reversedHyperbolicUpwardX (β δ : ℝ) (B W : OneSidedRealPath) (t : ℝ) : ℝ :=
  W (hyperbolicClock (-(δ+1/2)) (extendOneSidedPath B)
    (reversedHyperbolicPhysicalTime β t)).toNNReal

theorem reversedHyperbolicPhysicalTime_nonneg {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ reversedHyperbolicPhysicalTime β t := by
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (Real.log_nonpos ht.1.le ht.2)

theorem exp_neg_reversedHyperbolicPhysicalTime {β t : ℝ} (ht : 0 < t) (r : ℝ) :
    Real.exp (-r * reversedHyperbolicPhysicalTime β t) = t^(4*r/β) := by
  rw [Real.rpow_def_of_pos ht]
  congr 1
  unfold reversedHyperbolicPhysicalTime
  ring

theorem exists_reversedHyperbolicUpwardY_bounds_of_sublinear
    {β δ η : ℝ} (hβ : 0 < β) (hη : 0 < η) {B : OneSidedRealPath}
    (hB : Tendsto (fun u : ℝ≥0 => B u/(u : ℝ)) atTop (𝓝 0)) :
    ∃ C ≥ 1, ∀ t ∈ Ioc (0:ℝ) 1,
      C⁻¹*t^(-hyperbolicDecayRate β δ+η) ≤ reversedHyperbolicUpwardY β δ B t ∧
      reversedHyperbolicUpwardY β δ B t ≤ C*t^(-hyperbolicDecayRate β δ-η) := by
  let c := δ+1/2
  let ε := β*η/4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨M,hM⟩ := exists_oneSidedPath_abs_le_add_mul hB hε
  refine ⟨Real.exp (M : ℝ), Real.one_le_exp M.coe_nonneg, fun t ht => ?_⟩
  let v := reversedHyperbolicPhysicalTime β t
  have hv : 0 ≤ v := reversedHyperbolicPhysicalTime_nonneg hβ ht
  have hBv : |extendOneSidedPath B v| ≤ (M : ℝ) + ε*v := by
    simpa only [extendOneSidedPath, Real.coe_toNNReal _ hv] using hM v.toNNReal
  have hBound := hyperbolicHeight_bounds (c := -c) hBv
  rw [exp_neg_reversedHyperbolicPhysicalTime ht.1,exp_neg_reversedHyperbolicPhysicalTime ht.1] at hBound
  have hLower : 4*(-c+ε)/β = -hyperbolicDecayRate β δ+η := by
    unfold c ε hyperbolicDecayRate
    field_simp [hβ.ne']
  have hUpper : 4*(-c-ε)/β = -hyperbolicDecayRate β δ-η := by
    unfold c ε hyperbolicDecayRate
    field_simp [hβ.ne']
  change _ ≤ hyperbolicHeight (-c) (extendOneSidedPath B) v ∧
    hyperbolicHeight (-c) (extendOneSidedPath B) v ≤ _
  rw [← Real.exp_neg]
  simpa only [hLower,hUpper] using hBound

/-- Almost surely, the upward reference height has the exact two-sided
power estimates throughout ((0,1]). -/
theorem ae_reversedHyperbolicUpwardY_bounds {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (B : OneSidedRealPath) => B u) μ)
    {β δ η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∀ᵐ B ∂μ, ∃ C ≥ 1, ∀ t ∈ Ioc (0:ℝ) 1,
      C⁻¹*t^(-hyperbolicDecayRate β δ+η) ≤ reversedHyperbolicUpwardY β δ B t ∧
      reversedHyperbolicUpwardY β δ B t ≤ C*t^(-hyperbolicDecayRate β δ-η) :=
  (ae_oneSidedBrownian_sublinear hB).mono fun _ h =>
    exists_reversedHyperbolicUpwardY_bounds_of_sublinear hβ hη h

end SineBetaMom

end
