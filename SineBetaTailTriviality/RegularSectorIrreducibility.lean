module

public import SineBetaTailTriviality.ChamberEnergy
public import SineBetaTailTriviality.ChamberMeasure
public import SineBetaTailTriviality.FormConditionalConvergence
public import SineBetaTailTriviality.SectorGradient
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal ContDiff Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem regularSector_lintegral_errors_tendsto {P : PointProcess}
    (F : ℕ → CoreFunction P) (f : L2 P) {n : ℕ} (η : Configuration)
    (ν : Measure (Fin n → ℝ))
    (hConv : Tendsto (fun k => ∫⁻ x, coreApproximationDiscrepancy (F k) f
      (η.add (Configuration.ofTuple x)) ∂ν) atTop (𝓝 0)) :
    (Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (((F k).toFun (η.add (Configuration.ofTuple x)) -
      f (η.add (Configuration.ofTuple x))) ^ 2) ∂ν) atTop (𝓝 0)) ∧
    (Tendsto (fun k => ∫⁻ x, ∑ i, ENNReal.ofReal
      ((particleGradient (F k).toFun (η.add (Configuration.ofTuple x)) (x i)) ^ 2) ∂ν)
      atTop (𝓝 0)) := by
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv (fun _ => bot_le)
    intro k
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (((F k).toFun (η.add (Configuration.ofTuple x)) -
      f (η.add (Configuration.ofTuple x))) ^ 2) ≤ coreApproximationDiscrepancy (F k) f _
    unfold coreApproximationDiscrepancy
    simpa only [sq_abs] using (le_self_add : ∀ {a b : ℝ≥0∞}, a ≤ a + b)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv (fun _ => bot_le)
    intro k
    apply lintegral_mono
    intro x
    let γ := η.add (Configuration.ofTuple x)
    have h : (∑ i, ENNReal.ofReal ((particleGradient (F k).toFun γ (x i)) ^ 2)) ≤
        ∫⁻ t, ENNReal.ofReal (|particleGradient (F k).toFun γ t| ^ 2) ∂γ.measure := by
      simpa only [γ, ← particleGradient_eq_sector_deriv, sq_abs] using
        sector_gradient_energy_le (F k).toFun η x
    change _ ≤ coreApproximationDiscrepancy (F k) f γ
    exact h.trans le_add_self

set_option maxHeartbeats 250000 in
/-- Zero weighted gradient on the regular ordered sector implies constancy on
the whole labelled sector using local density bounds. -/
theorem ae_eq_const_of_regularSector_discrepancy {P : PointProcess}
    (F : ℕ → CoreFunction P) (f : L2 P) {n : ℕ} (W : BoundedRegion) {r : ℝ}
    (hr : 0 < r) (hW : W.carrier = Icc (-r) r) {η : Configuration}
    (hη : η ∈ Configuration.Inside W.carrierᶜ) (ρ : (Fin n → ℝ) → ℝ)
    (hLower : ∀ K : Set (Fin n → ℝ), IsCompact K →
      (∀ x ∈ K, ∀ i, x i ∈ W.carrier) → (∀ x ∈ K, Function.Injective x) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ρ x)
    (hConv : Tendsto (fun k => ∫⁻ x, coreApproximationDiscrepancy (F k) f
      (η.add (Configuration.ofTuple x)) ∂(labelledInteriorVolume W n).withDensity
        (fun y => ENNReal.ofReal (ρ y))) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂(labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y)),
      f (η.add (Configuration.ofTuple x)) = c := by
  classical
  let g := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  let u := fun k x => (F k).toFun (g x)
  let v := fun x => f (g x)
  let D := fun k => coordinatePartialDerivative (u k)
  let V := univ.pi (fun _ : Fin n => Ioo (-r) r)
  let O := openOrderedChamber n r
  let ν := (labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y))
  have hg : Measurable g := measurable_glueTuple η n
  have hv : Measurable v := (Lp.stronglyMeasurable f).measurable.comp hg
  have hu (k : ℕ) : Measurable (u k) := (F k).smoothLocal.measurable.comp hg
  have hd (k : ℕ) (i : Fin n) : Measurable (D k i) := measurable_coordinatePartialDerivative (u k) i
  have hV : IsOpen V := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hη' : η ∈ Configuration.Inside (Ioo (-r) r)ᶜ := by
    change η.measure (Ioo (-r) r)ᶜᶜ = 0
    rw [compl_compl]
    have hSub : Ioo (-r) r ⊆ W.carrier := by rw [hW]; exact Ioo_subset_Icc_self
    have hNone : η.measure W.carrier = 0 := by
      simpa only [Configuration.Inside, mem_ofPred_eq, compl_compl] using hη
    exact measure_mono_null hSub hNone
  have hSmooth (k : ℕ) : ContDiffOn ℝ ∞ (u k) V := by
    have hSet : {x : Fin n → ℝ | ∀ i, x i ∈ Ioo (-r) r} = V := by
      ext x
      simp [V]
    rw [← hSet]
    exact (F k).smoothLocal.2.2 r hr η hη' n
  obtain ⟨hErr, hGrad⟩ := regularSector_lintegral_errors_tendsto F f η ν hConv
  have hLoc : ∀ z ∈ O, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧
      ∃ c : ℝ, v =ᵐ[(volume : Measure (Fin n → ℝ)).restrict U] fun _ => c := by
    intro z hz
    obtain ⟨ε, hε, hVol⟩ := Metric.isOpen_iff.1 (isOpen_openOrderedChamber n r) z hz
    let a := fun i => z i - ε / 2
    let b := fun i => z i + ε / 2
    let B := univ.pi (fun i => Icc (a i) (b i))
    let U := univ.pi (fun i => Ioo (a i) (b i))
    have hB : B ⊆ O := by
      have hClosed : Metric.closedBall z (ε / 2) = B := by
        rw [closedBall_pi _ (by positivity : 0 ≤ ε / 2)]
        simp only [Real.closedBall_eq_Icc, a, b, B]
      rw [← hClosed]
      exact (Metric.closedBall_subset_ball (by linarith)).trans hVol
    have hBo : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hUo : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    have hUB : U ⊆ B := fun x hx => mem_univ_pi.2 fun i => Ioo_subset_Icc_self (mem_univ_pi.1 hx i)
    have hzU : z ∈ U := mem_univ_pi.2 fun i => ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hInside (x : Fin n → ℝ) (hx : x ∈ B) (i : Fin n) : x i ∈ W.carrier := by
      rw [hW]
      exact Ioo_subset_Icc_self ((hB hx).2 i)
    obtain ⟨c, hc, hcρ⟩ := hLower B hBo hInside (fun x hx => (hB hx).1.injective)
    have hDom := smul_volume_restrict_le_labelled_withDensity W hBo.measurableSet hInside
      (w := fun y => ENNReal.ofReal (ρ y)) (fun x hx => ENNReal.ofReal_le_ofReal (hcρ x hx))
    have hE0 := tendsto_lintegral_zero_of_smul_le (ENNReal.ofReal_pos.2 hc).ne'
      ENNReal.ofReal_ne_top hDom hErr
    have hE : Tendsto (fun k => ∫⁻ y, ENNReal.ofReal ((v y - u k y) ^ 2) ∂volume.restrict B)
        atTop (𝓝 0) := by
      simpa only [v, u, g, sub_sq_comm] using hE0
    have hG0 := tendsto_lintegral_zero_of_smul_le (ENNReal.ofReal_pos.2 hc).ne'
      ENNReal.ofReal_ne_top hDom hGrad
    have hBV : B ⊆ V := fun y hy => mem_univ_pi.2 (hB hy).2
    have hDeriv (k : ℕ) : CoordinateDerivativesOnBox a b (u k) (D k) :=
      coordinateDerivativesOnBox_of_contDiffOn_open hV (hSmooth k) (by simp) hBV
    have hGradEqual (k : ℕ) :
        (∫⁻ y, ∑ i, ENNReal.ofReal ((D k i y) ^ 2) ∂volume.restrict B) =
          ∫⁻ y, ∑ i, ENNReal.ofReal ((particleGradient (F k).toFun (g y) (y i)) ^ 2)
            ∂volume.restrict B := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hBo.measurableSet] with y hy
      have hDiff := ((hSmooth k).differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hBV hy))
      apply Finset.sum_congr rfl
      intro i _
      have h := particleGradient_eq_sector_fderiv (F k).toFun η y i hDiff
      change ENNReal.ofReal ((coordinatePartialDerivative (u k) i y) ^ 2) = _
      rw [show particleGradient (F k).toFun (g y) (y i) = coordinatePartialDerivative (u k) i y from h]
    have hG : Tendsto (fun k => ∫⁻ y, ∑ i, ENNReal.ofReal ((D k i y) ^ 2) ∂volume.restrict B)
        atTop (𝓝 0) := by
      simp_rw [hGradEqual]
      exact hG0
    have hab (i : Fin n) : a i < b i := by dsimp [a, b]; linarith
    obtain ⟨cv, hcv⟩ := ae_eq_const_of_tendsto_closedBoxEnergy hab hv hu hDeriv hd hE hG
    exact ⟨U, hUo, hzU, hUB.trans hB, cv,
      (Measure.restrict_mono hUB le_rfl).absolutelyContinuous.ae_le hcv⟩
  obtain ⟨c, hc⟩ := ae_eq_const_on_preconnected_of_locally
    (μ := (volume : Measure (Fin n → ℝ))) (isPreconnected_openOrderedChamber n r) hLoc
  refine ⟨c, (withDensity_absolutelyContinuous _ _).ae_le ?_⟩
  apply ae_glueTuple_of_ae_orderedInteriorVolume (n := n) W η (p := fun ζ => f ζ = c)
  rwa [orderedInteriorVolume_eq_restrict_openOrderedChamber W n hW]

end SineBetaTailTriviality

end
