module

public import SineBetaMom.ReversedCanonicalMeasurability

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

private theorem reversedCanonicalMeasurability_iterate_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (n : ℕ) (x y : E) :
    ((reversedCanonicalPicard L u z)^[n]) x - ((reversedCanonicalPicard L u z)^[n]) y =
      z^n • ((L : E → E)^[n]) (x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have h (x y : E) : reversedCanonicalPicard L u z x - reversedCanonicalPicard L u z y =
        z • L (x-y) := by simp [reversedCanonicalPicard, map_sub, smul_sub]
    rw [h, ih, map_smul, smul_smul, pow_succ, mul_comm (z^n) z]

/-- The factorial Volterra bound implies convergence of the full Picard
sequence, without a smallness restriction on the coefficient or spectrum. -/
theorem tendsto_reversedCanonicalPicard_of_fixedPoint {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {A : ℝ → ReversedCanonicalCoefficient}
    (hA : IntervalIntegrable A volume 0 T) (u : ReversedCanonicalPath T) (z : ℝ)
    (g : ReversedCanonicalPath T)
    (hg : g = u + z • reversedCanonicalVolterra ha hT hA g)
    (x : ReversedCanonicalPath T) :
    Tendsto (fun n : ℕ ↦ ((reversedCanonicalPicard
      (reversedCanonicalVolterra ha hT hA) u z)^[n]) x) atTop (𝓝 g) := by
  let L := reversedCanonicalVolterra ha hT hA
  let f := reversedCanonicalPicard L u z
  let D := ∫ s in 0..T, ‖A s‖
  have hD : 0 ≤ D := reversedCanonicalVolterraMass_nonneg hT A
  have hfix : IsFixedPt f g := hg.symm
  have hbound (n : ℕ) : dist ((f^[n]) x) g ≤
      (|z| * D)^n / (n.factorial : ℝ) * ‖x-g‖ := by
    have hgn : (f^[n]) g = g := (hfix.iterate n).eq
    have heq := reversedCanonicalMeasurability_iterate_sub L u z n x g
    change (f^[n]) x - (f^[n]) g = _ at heq
    rw [hgn] at heq
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_pow]
    calc
      _ ≤ |z|^n * (D^n/(n.factorial : ℝ)*‖x-g‖) :=
        mul_le_mul_of_nonneg_left (norm_reversedCanonicalVolterra_iterate_le ha hT hA n (x-g))
          (pow_nonneg (abs_nonneg _) _)
      _ = _ := by rw [mul_pow]; ring
  have hsmall : Tendsto (fun n : ℕ ↦ (|z| * D)^n / (n.factorial : ℝ) * ‖x-g‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (|z| * D)).mul_const ‖x-g‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsmall.eventually_lt_const hε] with n hn
  exact (hbound n).trans_lt hn

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_reversedCanonicalPicard_iterate_family {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {A : Ω → ℝ → ReversedCanonicalCoefficient}
    (hAm : Measurable (Function.uncurry A))
    (hA : ∀ ω, IntervalIntegrable (A ω) volume 0 T)
    {u x : Ω → ReversedCanonicalPath T} (hum : Measurable u) (hxm : Measurable x)
    {z : Ω → ℝ} (hzm : Measurable z) (n : ℕ) :
    Measurable (fun ω ↦ ((reversedCanonicalPicard
      (reversedCanonicalVolterra ha hT (hA ω)) (u ω) (z ω))^[n]) (x ω)) := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using hxm
  | succ n ih =>
    simp only [Function.iterate_succ_apply', reversedCanonicalPicard]
    exact hum.add (hzm.smul (measurable_reversedCanonicalVolterra_family ha hT hAm hA ih))

/-- A family of normalized Volterra solutions is measurable into the
continuous-path space whenever its random coefficient is jointly measurable.
The fixed-point identity is the already checked characterization of the
global solution, not a convergence or measurability assumption. -/
theorem measurable_reversedCanonical_solution_of_fixedPoint {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {A : Ω → ℝ → ReversedCanonicalCoefficient}
    (hAm : Measurable (Function.uncurry A))
    (hA : ∀ ω, IntervalIntegrable (A ω) volume 0 T)
    {u : Ω → ReversedCanonicalPath T} (hum : Measurable u)
    {z : Ω → ℝ} (hzm : Measurable z) (g : Ω → ReversedCanonicalPath T)
    (hg : ∀ ω, g ω = u ω + z ω • reversedCanonicalVolterra ha hT (hA ω) (g ω)) :
    Measurable g := by
  apply measurable_of_tendsto_metrizable
    (fun n ↦ measurable_reversedCanonicalPicard_iterate_family ha hT hAm hA hum hum hzm n)
  apply tendsto_pi_nhds.mpr
  intro ω
  exact tendsto_reversedCanonicalPicard_of_fixedPoint ha hT (hA ω) (u ω) (z ω) (g ω)
    (hg ω) (u ω)

end SineBetaMom

end
