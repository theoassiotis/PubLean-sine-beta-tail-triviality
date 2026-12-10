module

public import CollisionNoncollision.WeightedDiagonal
import all CollisionNoncollision.DiagonalCoordinates -- for the zero-separation coordinate identity
public import Mathlib.Topology.Compactness.Compact

/-! Uniform open tubes and admissibility transfer for arXiv:2607.22333v1,
§3, equations (3.3)--(3.6). -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- An open pair-coordinate neighborhood of a compact diagonal segment
contains a uniform closed separation strip. -/
theorem collisionTube_exists_uniform_strip {L : Set ℝ} (hL : IsCompact L)
    {W : Set (Tuple 2)} (hW : IsOpen W)
    (hdiag : ∀ m ∈ L, diagonalPairUncenter (m, 0) ∈ W)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      diagonalPairUncenter '' (L ×ˢ Icc (-ε) ε) ⊆ W := by
  have hp : L ×ˢ ({0} : Set ℝ) ⊆ diagonalPairUncenter ⁻¹' W := by
    rintro ⟨m, t⟩ ⟨hm, ht⟩
    have ht' : t = 0 := ht
    subst t
    exact hdiag m hm
  obtain ⟨A, B, hA, hB, hLA, hzeroB, hAB⟩ := generalized_tube_lemma hL isCompact_singleton
    (hW.preimage continuous_diagonalPairUncenter) hp
  have hzero : (0 : ℝ) ∈ B := hzeroB (by simp)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds hzero)
  let ε : ℝ := min R (δ / 2)
  have hε : 0 < ε := lt_min hR (by linarith)
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  rintro q ⟨p, hp, rfl⟩
  apply hAB
  refine ⟨hLA hp.1, hδB ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have ht : |p.2| ≤ ε := abs_le.2 hp.2
  exact ht.trans_lt (lt_of_le_of_lt (min_le_right R (δ / 2)) (by linarith))

/-- The positive separation tube used by the one-dimensional trace estimate. -/
theorem collisionTube_exists_uniform_positive_strip {L : Set ℝ} (hL : IsCompact L)
    {W : Set (Tuple 2)} (hW : IsOpen W)
    (hdiag : ∀ m ∈ L, diagonalPairUncenter (m, 0) ∈ W)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      diagonalPairUncenter '' (L ×ˢ Ioc 0 ε) ⊆ W := by
  obtain ⟨ε, hε, hεR, hstrip⟩ := collisionTube_exists_uniform_strip hL hW hdiag hR
  refine ⟨ε, hε, hεR, ?_⟩
  apply Subset.trans (image_mono ?_) hstrip
  intro p hp
  exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩

/-- Positive sector density transfers weighted-a.e. assertions to the
underlying measure. This is independent of the representation of the
remaining sector coordinates. -/
theorem ae_of_withDensity_ae_of_positive {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ρ : X → ℝ≥0∞} (hρ : Measurable ρ)
    (hpos : ∀ᵐ x ∂μ, ρ x ≠ 0) {P : X → Prop}
    (hP : ∀ᵐ x ∂μ.withDensity ρ, P x) : ∀ᵐ x ∂μ, P x := by
  rw [ae_withDensity_iff hρ] at hP
  filter_upwards [hP, hpos] with x hx hp
  exact hx hp

/-- Sector-weighted admissibility passes to actual Lebesgue-a.e. pair
slices, retaining the remaining coordinates as an arbitrary measured
parameter. Density positivity on the positive separation strip is the
explicit input supplied by the local density lower bound. -/
theorem ae_pairSlices_of_sector_admissible
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {a b ε : ℝ} {ρ : Z × Tuple 2 → ℝ≥0∞} {f : Z × Tuple 2 → ℝ}
    (hρ : Measurable ρ) (hf : Measurable f)
    (hpos : ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))), ρ p ≠ 0)
    (hlower : ∀ᵐ p ∂((μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))).withDensity ρ), 1 ≤ f p) :
    ∀ᵐ z ∂μ, ∀ᵐ m ∂(volume.restrict (Icc a b)),
      ∀ᵐ t ∂(volume.restrict (Ioc 0 ε)), 1 ≤ f (z, diagonalPairUncenter (m, t)) := by
  have hplain := ae_of_withDensity_ae_of_positive hρ hpos hlower
  filter_upwards [Measure.ae_ae_of_ae_prod hplain] with z hz
  have hpair := ae_diagonalPair_pullback (measurableSet_Icc.prod measurableSet_Ioc)
    (hf.comp measurable_prodMk_left) hz
  have hprod : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 ε))),
      1 ≤ f (z, diagonalPairUncenter p) := by
    rwa [Measure.prod_restrict]
  exact Measure.ae_ae_of_ae_prod hprod

@[simp] theorem diagonalPairUncenter_zero (m : ℝ) :
    diagonalPairUncenter (m, 0) = ![m, m] := by
  unfold diagonalPairUncenter
  change diagonalUncenter ![m, 0] = ![m, m]
  have hh : diagonalUncenter ![m, 0] = ![m + 0, m - 0] := by rfl
  simpa only [add_zero, sub_zero] using hh

/-- The uniform tube statement with the diagonal written in the paper's
particle coordinates `(m,m)`. -/
theorem collisionTube_exists_uniform_of_diagonal {L : Set ℝ} (hL : IsCompact L)
    {W : Set (Tuple 2)} (hW : IsOpen W) (hdiag : ∀ m ∈ L, (![m, m] : Tuple 2) ∈ W)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      diagonalPairUncenter '' (L ×ˢ Icc (-ε) ε) ⊆ W := by
  exact collisionTube_exists_uniform_strip hL hW (by simpa only [diagonalPairUncenter_zero] using hdiag) hR

/-- The pair weight is strictly positive throughout the positive tube. -/
theorem pairWeight_pos_of_mem_positiveStrip (β : ℝ) {a b ε : ℝ} {q : Tuple 2}
    (hq : q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)) :
    0 < ENNReal.ofReal (|q 0 - q 1| ^ β) := by
  apply ENNReal.ofReal_pos.2
  have ht := hq.2.1
  have he := diagonalPairUncenter_weight β (diagonalPairCenter q)
  simp only [diagonalPairUncenter_center] at he
  rw [he]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) β)
    (Real.rpow_pos_of_pos (abs_pos.2 ht.ne') β)

/-- A positive constant times the pair weight forces sector-density
positivity a.e. on the tube, including arbitrary remaining coordinates. -/
theorem sectorDensity_ne_zero_of_pairLowerBound
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {β a b ε : ℝ} {ρ : Z × Tuple 2 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0)
    (hdom : ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))),
      c * ENNReal.ofReal (|p.2 0 - p.2 1| ^ β) ≤ ρ p) :
    ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))), ρ p ≠ 0 := by
  have hs : MeasurableSet (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)) :=
    measurable_diagonalPairCenter (measurableSet_Icc.prod measurableSet_Ioc)
  have hmem : ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))),
      p.2 ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε) := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd hs)).2
    exact Eventually.of_forall fun _ => ae_restrict_mem hs
  filter_upwards [hdom, hmem] with p hp hpmem
  have hw : ENNReal.ofReal (|p.2 0 - p.2 1| ^ β) ≠ 0 :=
    (pairWeight_pos_of_mem_positiveStrip β hpmem).ne'
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hc hw)) hp).ne'

/-- Direct source-facing admissibility transfer: the local sector-density
lower bound and weighted-a.e. admissibility imply Lebesgue-a.e. pair slices
after the midpoint change of variables. -/
theorem ae_pairSlices_of_sector_pairLowerBound
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {β a b ε : ℝ} {ρ : Z × Tuple 2 → ℝ≥0∞} {f : Z × Tuple 2 → ℝ} {c : ℝ≥0∞}
    (hρ : Measurable ρ) (hf : Measurable f) (hc : c ≠ 0)
    (hdom : ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))),
      c * ENNReal.ofReal (|p.2 0 - p.2 1| ^ β) ≤ ρ p)
    (hlower : ∀ᵐ p ∂((μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))).withDensity ρ), 1 ≤ f p) :
    ∀ᵐ z ∂μ, ∀ᵐ m ∂(volume.restrict (Icc a b)),
      ∀ᵐ t ∂(volume.restrict (Ioc 0 ε)), 1 ≤ f (z, diagonalPairUncenter (m, t)) := by
  exact ae_pairSlices_of_sector_admissible hρ hf
    (sectorDensity_ne_zero_of_pairLowerBound hc hdom) hlower

/-- Restricting the underlying measure also restricts its weighted measure. -/
theorem withDensity_mono_measure {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hμν : μ ≤ ν) (ρ : X → ℝ≥0∞) :
    μ.withDensity ρ ≤ ν.withDensity ρ := by
  apply Measure.le_iff.2
  intro s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl hμν) le_rfl

/-- The compact-open tube and the sector-density bound together yield one
uniform admissibility width for a.e. remaining coordinate and midpoint.
This is the local geometric/admissibility step of (3.3)--(3.6); no form
energy or sector disintegration identity is assumed implicitly. -/
theorem collisionTube_sector_admissible_slices
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {a b β R : ℝ} {W : Set (Tuple 2)} (hW : IsOpen W)
    (hdiag : ∀ m ∈ Icc a b, (![m, m] : Tuple 2) ∈ W) (hR : 0 < R)
    {ρ : Z × Tuple 2 → ℝ≥0∞} {f : Z × Tuple 2 → ℝ} {c : ℝ≥0∞}
    (hρ : Measurable ρ) (hf : Measurable f) (hc : c ≠ 0)
    (hdom : ∀ᵐ p ∂(μ.prod (volume.restrict W)),
      c * ENNReal.ofReal (|p.2 0 - p.2 1| ^ β) ≤ ρ p)
    (hlower : ∀ᵐ p ∂((μ.prod (volume.restrict W)).withDensity ρ), 1 ≤ f p) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      diagonalPairUncenter '' (Icc a b ×ˢ Ioc 0 ε) ⊆ W ∧
      ∀ᵐ z ∂μ, ∀ᵐ m ∂(volume.restrict (Icc a b)),
        ∀ᵐ t ∂(volume.restrict (Ioc 0 ε)), 1 ≤ f (z, diagonalPairUncenter (m, t)) := by
  obtain ⟨ε, hε, hεR, hTube⟩ := collisionTube_exists_uniform_positive_strip isCompact_Icc hW
    (by simpa only [diagonalPairUncenter_zero] using hdiag) hR
  have hsub : diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε) ⊆ W := by
    intro q hq
    apply hTube
    exact ⟨diagonalPairCenter q, hq, diagonalPairUncenter_center q⟩
  have hBase : μ.prod (volume.restrict (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))) ≤
      μ.prod (volume.restrict W) := Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
  have hdomS : ∀ᵐ p ∂(μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))),
      c * ENNReal.ofReal (|p.2 0 - p.2 1| ^ β) ≤ ρ p := ae_mono hBase hdom
  have hlowerS : ∀ᵐ p ∂((μ.prod (volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)))).withDensity ρ), 1 ≤ f p :=
    ae_mono (withDensity_mono_measure hBase ρ) hlower
  exact ⟨ε, hε, hεR, hTube, ae_pairSlices_of_sector_pairLowerBound hρ hf hc hdomS hlowerS⟩

end
end CollisionNoncollision
