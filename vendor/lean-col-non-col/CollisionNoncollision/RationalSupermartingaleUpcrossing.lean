module

public import CollisionNoncollision.RationalSupermartingale
public import Mathlib.Probability.Martingale.Convergence

/-! Uniform finite-list upcrossing estimates for sampled supermartingales. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Every increasing finite observation list satisfies a uniform upcrossing
estimate for the negative of a bounded supermartingale. The bound is
independent of the list and its length. -/
theorem supermartingale_sample_upcrossing_bound {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C)
    (r : ℕ → ι) (hr : Monotone r) (a b : ℝ) (N : ℕ) :
    (b - a) * (∫ ω, (upcrossingsBefore a b (fun n ω => -Y (r n) ω) N ω : ℝ) ∂ν) ≤
      (C + |a|) * (ν univ).toReal := by
  have hsub := (supermartingale_timeChange hY r hr).neg
  have hFirst := hsub.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
  have hInt : Integrable (fun ω => (-Y (r N) ω - a)⁺) ν :=
    ((hsub.sub_martingale (martingale_const _ _ a)).pos).integrable N
  have hb : (fun ω => (-Y (r N) ω - a)⁺) ≤ᵐ[ν] (fun _ => C + |a|) := by
    filter_upwards [hBound (r N)] with ω hω
    change max (-Y (r N) ω - a) 0 ≤ C + |a|
    have hC : 0 ≤ C := (abs_nonneg _).trans hω
    exact max_le (by linarith [neg_le_abs (Y (r N) ω), neg_le_abs a]) (by positivity)
  refine hFirst.trans ((integral_mono_ae hInt (integrable_const _) hb).trans_eq ?_)
  simp only [integral_const, measureReal_def, smul_eq_mul, mul_comm]

/-- Along each supplied increasing observation sequence, a bounded
supermartingale has a finite almost-everywhere limit. This statement keeps
the sequence fixed before the sample-null exceptional set is selected. -/
theorem supermartingale_sample_ae_exists_limit {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] {ν : Measure Ω} [IsFiniteMeasure ν]
    {ℱ : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Supermartingale Y ℱ ν)
    {C : ℝ} (hBound : ∀ t, ∀ᵐ ω ∂ν, |Y t ω| ≤ C)
    (r : ℕ → ι) (hr : Monotone r) :
    ∀ᵐ ω ∂ν, ∃ c : ℝ, Tendsto (fun n => Y (r n) ω) atTop (𝓝 c) := by
  let B := ENNReal.ofReal C * ν univ
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let R := B.toNNReal
  have hsub := (supermartingale_timeChange hY r hr).neg
  have hLp (n : ℕ) : eLpNorm ((-fun n => Y (r n)) n) 1 ν ≤ (R : ℝ≥0∞) := by
    rw [show (R : ℝ≥0∞) = B from ENNReal.coe_toNNReal hB]
    rw [eLpNorm_one_eq_lintegral_enorm (hsub.integrable n).aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal C ∂ν := lintegral_mono_ae ((hBound (r n)).mono fun ω hω => by
        simpa only [Pi.neg_apply, Real.enorm_eq_ofReal_abs, abs_neg] using ENNReal.ofReal_le_ofReal hω)
      _ = B := by simp only [lintegral_const, B]
  filter_upwards [hsub.exists_ae_tendsto_of_bdd hLp] with ω hω
  obtain ⟨c, hc⟩ := hω
  refine ⟨-c, ?_⟩
  simpa only [Pi.neg_apply, neg_neg] using hc.neg

end
end CollisionNoncollision
end
