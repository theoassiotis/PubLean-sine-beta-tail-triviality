module

public import CollisionNoncollision.WeightedTrace
public import Mathlib.MeasureTheory.Integral.Prod

/-! The slice-then-integrate step in arXiv:2607.22333v1, Lemma 3.2.

Coordinates, Jacobians, and identification of sector graph domains with these
explicit slice limits are separate obligations. This file integrates the
one-dimensional estimate once those slice limits and admissibility are supplied.
-/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Explicit positive-half weighted graph-limit data for one slice. The
approximants satisfy FTC, their function components converge in `L²(w)`,
and their derivative errors converge in weighted squared integral. -/
def HasWeightedTraceGraphLimit (β R : ℝ) (f g : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Ioc 0 R)) ∧
  IntegrableOn (fun t => g t ^ 2 * t ^ β) (Ioc 0 R) ∧
  ∃ u v : ℕ → ℝ → ℝ,
    (∀ n, HasTraceFTC R (u n) (v n)) ∧
    (∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc 0 R))) ∧
    (∀ n, IntegrableOn (fun t => (v n t - g t) ^ 2 * t ^ β) (Ioc 0 R)) ∧
    Tendsto (fun n => eLpNorm (u n - f) 2 (traceMeasure β (Ioc 0 R))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in Ioc 0 R, (v n t - g t) ^ 2 * t ^ β) atTop (𝓝 0)

/-- The original weighted-a.e. slice is at least one in some neighborhood
of zero. The width is allowed to vary from slice to slice. -/
def IsTraceAdmissible (β R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ᵐ t ∂traceMeasure β (Ioc 0 ε), 1 ≤ f t

/-- The nonnegative energy density in the midpoint/separation coordinates.
The coordinate derivative itself is supplied by the caller. -/
def sliceWeightedEnergy (β : ℝ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (F p ^ 2 + G p ^ 2) * traceWeight β p.2

theorem sliceWeightedEnergy_nonneg (β : ℝ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ sliceWeightedEnergy β F G p :=
  mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- The 1D graph-limit bound, expressed as a symmetric nonnegative integral.
No finiteness is required on the negative half interval. -/
theorem weightedGraphSlice_lintegral_lowerBound {β R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) {f g : ℝ → ℝ}
    (hgraph : HasWeightedTraceGraphLimit β R f g)
    (hadm : IsTraceAdmissible β R f) :
    ENNReal.ofReal (1 / weightedTraceConstant β R) ≤
      ∫⁻ t in Icc (-R) R, ENNReal.ofReal ((f t ^ 2 + g t ^ 2) * traceWeight β t) := by
  obtain ⟨hg, hD, u, v, hFTC, hv, hDiff, hflim, hglim⟩ := hgraph
  obtain ⟨ε, hε, hεR, hlower⟩ := hadm
  have hbound := oneDimensional_weightedTraceLowerBound_graphLimit
    hβ0 hβ1 hR hε hεR hFTC hg hD hv hDiff hflim hglim hlower
  obtain ⟨F, hF, hFf⟩ := exists_traceFTCRepresentative_of_weightedGraphLimit
    hβ1 hR hFTC hg hD hv hDiff hflim hglim
  have heq : F =ᵐ[volume.restrict (Ioc 0 R)] f := traceMeasure_ae_iff.1 hFf
  have hL1 := (trace_weighted_cauchySchwarz hβ1 hR.le hg hD).1
  have hc := hF.continuousOn hR.le hL1
  have hMF : IntegrableOn (fun t => F t ^ 2 * t ^ β) (Ioc 0 R) :=
    ((hc.pow 2).mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hβ0))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hMf : IntegrableOn (fun t => f t ^ 2 * t ^ β) (Ioc 0 R) := by
    apply hMF.congr
    filter_upwards [heq] with t ht
    rw [ht]
  have hE : IntegrableOn (fun t => (f t ^ 2 + g t ^ 2) * t ^ β) (Ioc 0 R) := by
    simpa only [Pi.add_def, add_mul] using hMf.add hD
  have hE0 : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun t => (f t ^ 2 + g t ^ 2) * t ^ β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg ht.1.le _)
  have hb := ENNReal.ofReal_le_ofReal hbound
  rw [ofReal_integral_eq_lintegral_ofReal hE hE0] at hb
  have he : (∫⁻ t in Ioc 0 R, ENNReal.ofReal ((f t ^ 2 + g t ^ 2) * t ^ β)) =
      ∫⁻ t in Ioc 0 R, ENNReal.ofReal ((f t ^ 2 + g t ^ 2) * traceWeight β t) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [traceWeight, abs_of_pos ht.1]
  rw [he] at hb
  apply hb.trans
  apply lintegral_mono_set
  intro t ht
  exact ⟨by linarith [ht.1], ht.2⟩

/-- Weighted energy on a fixed compact midpoint strip. -/
def weightedStripEnergy (β R a b : ℝ) (F G : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (sliceWeightedEnergy β F G p)
    ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-R) R)))

/-- Slice (3.2), then apply Tonelli. The graph approximation and near-zero
admissibility are explicit a.e. slice premises; the coordinate map and
sector-domain disintegration are not hidden in this statement. -/
theorem weightedStripEnergy_lowerBound {β R a b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R)
    {F G : ℝ × ℝ → ℝ}
    (hEnergy : AEMeasurable (fun p => ENNReal.ofReal (sliceWeightedEnergy β F G p))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-R) R))))
    (hgraph : ∀ᵐ m ∂(volume.restrict (Icc a b)),
      HasWeightedTraceGraphLimit β R (fun t => F (m, t)) (fun t => G (m, t)))
    (hadm : ∀ᵐ m ∂(volume.restrict (Icc a b)),
      IsTraceAdmissible β R (fun t => F (m, t))) :
    ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R) ≤
      weightedStripEnergy β R a b F G := by
  unfold weightedStripEnergy
  rw [lintegral_prod _ hEnergy]
  calc
    ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R) =
        ∫⁻ _m in Icc a b, ENNReal.ofReal (1 / weightedTraceConstant β R) := by
      simp [Real.volume_Icc, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hgraph, hadm] with m hmgraph hmadm
      exact weightedGraphSlice_lintegral_lowerBound hβ0 hβ1 hR hmgraph hmadm

/-- Positive midpoint length makes the uniform integrated lower bound positive. -/
theorem weightedStripEnergy_pos {β R a b : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hab : a < b)
    {F G : ℝ × ℝ → ℝ}
    (hEnergy : AEMeasurable (fun p => ENNReal.ofReal (sliceWeightedEnergy β F G p))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-R) R))))
    (hgraph : ∀ᵐ m ∂(volume.restrict (Icc a b)),
      HasWeightedTraceGraphLimit β R (fun t => F (m, t)) (fun t => G (m, t)))
    (hadm : ∀ᵐ m ∂(volume.restrict (Icc a b)),
      IsTraceAdmissible β R (fun t => F (m, t))) :
    0 < weightedStripEnergy β R a b F G := by
  have hc : 0 < 1 / weightedTraceConstant β R :=
    one_div_pos.2 (weightedTraceConstant_pos hβ1 hR)
  have hp : 0 < ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R) := by
    exact pos_iff_ne_zero.2 (mul_ne_zero
      (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab)) (ENNReal.ofReal_ne_zero_iff.2 hc))
  exact hp.trans_le (weightedStripEnergy_lowerBound hβ0 hβ1 hR hEnergy hgraph hadm)

end
end CollisionNoncollision
