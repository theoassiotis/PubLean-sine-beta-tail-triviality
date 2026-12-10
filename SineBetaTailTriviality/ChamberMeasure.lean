module

public import SineBetaTailTriviality.ConnectedLocalConstancy
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

/-- Product volume restricted to the whole coordinate cube. -/
theorem labelledInteriorVolume_eq_restrict_cube (W : BoundedRegion) (n : ℕ) :
    labelledInteriorVolume W n = (volume : Measure (Fin n → ℝ)).restrict
      (univ.pi fun _ => W.carrier) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

/-- The closed-window boundary has zero product volume. -/
theorem orderedInteriorVolume_eq_restrict_openOrderedChamber (W : BoundedRegion)
    (n : ℕ) {r : ℝ} (hW : W.carrier = Icc (-r) r) :
    orderedInteriorVolume W n = (volume : Measure (Fin n → ℝ)).restrict (openOrderedChamber n r) := by
  rw [orderedInteriorVolume, labelledInteriorVolume_eq_restrict_cube,
    Measure.restrict_restrict (measurableSet_orderedTupleSet n), hW]
  apply Measure.restrict_congr_set
  have hNoEndpoints : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), ∀ i, x i ≠ -r ∧ x i ≠ r := by
    rw [volume_pi]
    apply ae_all_iff.mpr
    intro i
    exact (Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (-r)).and
      (Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i r)
  filter_upwards [hNoEndpoints] with x hx
  change (StrictMono x ∧ x ∈ univ.pi fun _ => Icc (-r) r) =
    (StrictMono x ∧ ∀ i, x i ∈ Ioo (-r) r)
  apply propext
  rw [mem_univ_pi]
  refine and_congr_right fun _ => ⟨?_, fun h i => Ioo_subset_Icc_self (h i)⟩
  intro hi i
  exact ⟨lt_of_le_of_ne (hi i).1 (Ne.symm (hx i).1), lt_of_le_of_ne (hi i).2 (hx i).2⟩

/-- A uniform density lower bound on a subset gives domination of the
restricted reference measure on that subset. -/
theorem smul_volume_restrict_le_labelled_withDensity {n : ℕ} (W : BoundedRegion)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) (hInside : ∀ x ∈ B, ∀ i, x i ∈ W.carrier)
    {w : (Fin n → ℝ) → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ x ∈ B, c ≤ w x) :
    c • (volume : Measure (Fin n → ℝ)).restrict B ≤ (labelledInteriorVolume W n).withDensity w := by
  have hSub : B ⊆ univ.pi fun _ : Fin n => W.carrier := fun x hx => mem_univ_pi.2 (hInside x hx)
  rw [labelledInteriorVolume_eq_restrict_cube]
  have hRestricted : ((volume : Measure (Fin n → ℝ)).restrict
      (univ.pi fun _ : Fin n => W.carrier)).restrict B = volume.restrict B :=
    Measure.restrict_restrict_of_subset hSub
  calc
    c • (volume : Measure (Fin n → ℝ)).restrict B = (volume.restrict B).withDensity (fun _ => c) :=
      (withDensity_const c).symm
    _ ≤ (volume.restrict B).withDensity w :=
      withDensity_mono ((ae_restrict_mem hB).mono hc)
    _ ≤ (volume.restrict (univ.pi fun _ : Fin n => W.carrier)).withDensity w := by
      rw [← hRestricted, ← restrict_withDensity hB]
      exact Measure.restrict_le_self

/-- Transfer vanishing nonnegative integrals through a positive finite lower bound. -/
theorem tendsto_lintegral_zero_of_smul_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {c : ℝ≥0∞} (hcz : c ≠ 0) (hct : c ≠ ⊤) (hDom : c • μ ≤ ν)
    {u : ℕ → X → ℝ≥0∞} (h : Tendsto (fun k => ∫⁻ x, u k x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, u k x ∂μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => c⁻¹ * ∫⁻ x, u k x ∂ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (a := c⁻¹)
      (Or.inr (ENNReal.inv_ne_top.2 hcz))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro k
  have hLe := lintegral_mono' hDom (f := u k) le_rfl
  rw [lintegral_smul_measure, smul_eq_mul] at hLe
  calc
    (∫⁻ x, u k x ∂μ) = c⁻¹ * (c * ∫⁻ x, u k x ∂μ) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcz hct, one_mul]
    _ ≤ c⁻¹ * ∫⁻ x, u k x ∂ν := mul_le_mul_right hLe _

end SineBetaTailTriviality

end
