module

public import SineBetaDLR.EnergyPairing
public import SineBetaDLR.CoulombTruncation
public import SineBetaDLR.ConfigurationVague
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace SineBetaDLR

noncomputable section

/-- The Coulomb gradient subtracted at the given cutoff in (19). -/
def cutoffCorrection (γ : Configuration) (ε : ℝ) (X : Plane) : Plane :=
  ∫ x, truncationGradient ε (X - onAxis x) ∂γ.measure

theorem measurable_cutoffCorrection (ε : ℝ) :
    Measurable (fun p : Configuration × Plane => cutoffCorrection p.1 ε p.2) := by
  let κ : Kernel (Configuration × Plane) ℝ := countingKernel.comap Prod.fst measurable_fst
  have hm : Measurable (fun p : (Configuration × Plane) × ℝ =>
      truncationGradient ε (p.1.2 - onAxis p.2)) :=
    (measurable_truncationGradient ε).comp
      (measurable_fst.snd.sub (continuous_onAxis.measurable.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem measurable_cutoffCorrection_field (γ : Configuration) (ε : ℝ) :
    Measurable (cutoffCorrection γ ε) :=
  (measurable_cutoffCorrection ε).comp (measurable_const.prodMk measurable_id)

private theorem norm_onAxis_le_norm_add {ε : ℝ} {X : Plane} {x : ℝ}
    (hx : ‖X - onAxis x‖ < ε) : |x| < ‖X‖ + ε := by
  have h := norm_le_norm_add_norm_sub X (onAxis x)
  rw [norm_onAxis] at h
  linarith

theorem cutoffCorrection_term_eq_zero_of_outside {ε r : ℝ}
    {X : Plane} (hX : ‖X‖ + ε ≤ r) {x : ℝ} (hx : x ∉ Icc (-r) r) :
    truncationGradient ε (X - onAxis x) = 0 := by
  have hn : ¬ ‖X - onAxis x‖ < ε := by
    intro hi
    exact hx (abs_le.mp ((norm_onAxis_le_norm_add hi).le.trans hX))
  simp [truncationGradient, hn]

theorem cutoffCorrection_eq_integral_restrict {ε r : ℝ} (γ : Configuration)
    {X : Plane} (hX : ‖X‖ + ε ≤ r) :
    cutoffCorrection γ ε X =
      ∫ x in Icc (-r) r, truncationGradient ε (X - onAxis x) ∂γ.measure := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    cutoffCorrection_term_eq_zero_of_outside hX hx).symm

theorem integrable_cutoffCorrection_term (γ : Configuration) (ε : ℝ) (X : Plane) :
    Integrable (fun x => truncationGradient ε (X - onAxis x)) γ.measure := by
  let r := ‖X‖ + ε
  have hs : Function.support (fun x => truncationGradient ε (X - onAxis x)) ⊆ Icc (-r) r := by
    intro x hMem
    by_contra hX
    exact hMem (cutoffCorrection_term_eq_zero_of_outside (le_refl r) hX)
  change Integrable (fun x => truncationGradient ε (X - onAxis x)) γ.measure
  exact (integrableOn_iff_integrable_of_support_subset (μ := γ.measure) hs).mp
    (γ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc (-r) r) _)

/-- The truncation correction is a finite sum of translated Coulomb
gradients on every bounded ball, including configurations with multiplicity. -/
theorem locallyLq_cutoffCorrection (γ : Configuration) (ε : ℝ) {q : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) : LocallyLq q (cutoffCorrection γ ε) := by
  intro R _
  let r := R + ε
  let I := Icc (-r) r
  let η := γ.restrict I measurableSet_Icc
  obtain ⟨xs, hxs⟩ := Configuration.exists_tuple_of_mem_fibre measurableSet_Icc
    (γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc (-r) r))
  have hxs' : Configuration.ofTuple (fun i => (xs i : ℝ)) = η := hxs
  let T := fun X : Plane => ∑ i, truncationGradient ε (X - onAxis (xs i : ℝ))
  have hT : MemLp T (ENNReal.ofReal q) volume := by
    apply memLp_finsetSum
    intro i _
    have hshift : MeasurePreserving (fun X : Plane => X - onAxis (xs i : ℝ)) volume volume :=
      measurePreserving_sub_right volume _
    exact (memLp_truncationGradient ε hq hq₂).comp_measurePreserving hshift
  apply (hT.mono_measure Measure.restrict_le_self).ae_eq
  filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0 : Plane)) (ε := R))]
    with X hX
  have hX' : ‖X‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hX
  have hBound : ‖X‖ + ε ≤ r := by dsimp [r]; linarith
  rw [cutoffCorrection_eq_integral_restrict γ hBound]
  change T X = ∫ x, truncationGradient ε (X - onAxis x) ∂η.measure
  rw [← hxs', Configuration.integral_ofTuple]

theorem LocallyLq.truncatedField {γ : Configuration} {q ε : ℝ} {E : Plane → Plane}
    (hE : LocallyLq q E) (hq : 0 < q) (hq₂ : q < 2) :
    LocallyLq q (truncatedField γ E ε) := by
  intro R hR
  exact (hE R hR).sub (locallyLq_cutoffCorrection γ ε hq hq₂ R hR)

theorem truncatedField_congr_ae {E F : Plane → Plane} (h : E =ᵐ[volume] F)
    (γ : Configuration) (ε : ℝ) : truncatedField γ E ε =ᵐ[volume] truncatedField γ F ε :=
  h.mono fun X hX => by simp only [truncatedField, hX]

theorem stripEnergy_congr_ae {E F : Plane → Plane} (h : E =ᵐ[volume] F)
    (γ : Configuration) (ε R : ℝ) : stripEnergy γ E ε R = stripEnergy γ F ε R := by
  unfold stripEnergy
  rw [lintegral_congr_ae (ae_restrict_of_ae ((truncatedField_congr_ae h γ ε).mono (fun X hX => by
    rw [hX])))]

theorem cutoffEnergy_congr_ae {E F : Plane → Plane} (h : E =ᵐ[volume] F)
    (γ : Configuration) (ε : ℝ) : cutoffEnergy γ E ε = cutoffEnergy γ F ε := by
  unfold cutoffEnergy
  rw [funext (stripEnergy_congr_ae h γ ε)]

theorem IsFieldEnergy.congr_ae {γ : Configuration} {E F : Plane → Plane} {e : EReal}
    (h : IsFieldEnergy γ E e) (hEF : E =ᵐ[volume] F) : IsFieldEnergy γ F e := by
  unfold IsFieldEnergy at h ⊢
  rw [← funext (cutoffEnergy_congr_ae hEF γ)]
  exact h

end

end SineBetaDLR

end
