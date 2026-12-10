module

public import SineBetaTailTriviality.PositiveCapacitySector
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality
noncomputable section

/-- Product Lebesgue measure in the z, t, and remaining-coordinate chart. -/
def tubeParameterVolume (m : ℕ) : Measure ((ℝ × ℝ) × (Fin m → ℝ)) :=
  ((volume : Measure ℝ).prod volume).prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))

def tubeCoordinateConcat (m : ℕ) (p : (ℝ × ℝ) × (Fin m → ℝ)) : Fin (m + 2) → ℝ :=
  Fin.cases p.1.1 (Fin.cases p.1.2 p.2)

theorem measurable_tubeCoordinateConcat (m : ℕ) : Measurable (tubeCoordinateConcat m) := by
  apply measurable_pi_iff.mpr
  intro k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · exact measurable_fst.fst
  · exact measurable_fst.snd
  · exact (measurable_pi_apply k).comp measurable_snd

theorem measurePreserving_tubeCoordinateConcat (m : ℕ) :
    MeasurePreserving (tubeCoordinateConcat m) (tubeParameterVolume m)
      (Measure.pi (fun _ : Fin (m + 2) => (volume : Measure ℝ))) := by
  refine ⟨measurable_tubeCoordinateConcat m, ?_⟩
  apply (Measure.pi_eq (μ := fun _ : Fin (m + 2) => (volume : Measure ℝ)) ?_).symm
  intro s hs
  rw [Measure.map_apply (measurable_tubeCoordinateConcat m) (MeasurableSet.univ_pi hs)]
  have hPreimage : tubeCoordinateConcat m ⁻¹' (Set.univ.pi s) =
      ((s 0 ×ˢ s 1) ×ˢ Set.univ.pi (fun k : Fin m => s k.succ.succ)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, Fin.forall_fin_succ, tubeCoordinateConcat,
      Fin.cases_zero, Fin.cases_succ]
    rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ by apply Fin.ext; simp]
    exact and_assoc.symm
  rw [hPreimage, tubeParameterVolume, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ by apply Fin.ext; simp]
  simp [mul_assoc]

theorem measurePreserving_collisionTubeTuple (m : ℕ) :
    MeasurePreserving (fun p : (ℝ × ℝ) × (Fin m → ℝ) => collisionTubeTuple m p.1.1 p.1.2 p.2)
      (tubeParameterVolume m) (Measure.pi (fun _ : Fin (m + 2) => (volume : Measure ℝ))) := by
  have hShear := (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).prod
    (MeasurePreserving.id (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))))
  have h := (measurePreserving_tubeCoordinateConcat m).comp hShear
  have heq : tubeCoordinateConcat m ∘ Prod.map (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) id =
      (fun p : (ℝ × ℝ) × (Fin m → ℝ) => collisionTubeTuple m p.1.1 p.1.2 p.2) := by
    funext p k
    rfl
  rw [heq] at h
  exact h

def tubeTupleMap (m : ℕ) (p : (ℝ × ℝ) × (Fin m → ℝ)) : Fin (m + 2) → ℝ :=
  collisionTubeTuple m p.1.1 p.1.2 p.2

theorem collisionTube_map_restrict_le_labelled (W : BoundedRegion) (a b : ℝ) (hab : a < b)
    (hContain : Ioo a b ⊆ W.carrier) (m : ℕ) :
    ((tubeParameterVolume m).restrict (collisionTubeParameters a b m)).map (tubeTupleMap m) ≤
      labelledInteriorVolume W (m + 2) := by
  let C := {x : Fin (m + 2) → ℝ | ∀ i, x i ∈ W.carrier}
  have hC : MeasurableSet C := by
    have hEq : C = ⋂ i : Fin (m + 2), (fun x : Fin (m + 2) → ℝ => x i) ⁻¹' W.carrier := by ext x; simp [C]
    rw [hEq]
    exact MeasurableSet.iInter fun i => W.measurable.preimage (measurable_pi_apply i)
  have hMP : MeasurePreserving (tubeTupleMap m) (tubeParameterVolume m)
      (Measure.pi (fun _ : Fin (m + 2) => (volume : Measure ℝ))) := measurePreserving_collisionTubeTuple m
  have hSub : collisionTubeParameters a b m ⊆ tubeTupleMap m ⁻¹' C := by
    intro p hp i
    exact hContain (collisionTube_inside hab m (tubeTupleMap m p) ⟨p, hp, rfl⟩ i)
  calc
    _ ≤ ((tubeParameterVolume m).restrict (tubeTupleMap m ⁻¹' C)).map (tubeTupleMap m) :=
      Measure.map_mono (Measure.restrict_mono hSub le_rfl) hMP.measurable
    _ = (Measure.pi (fun _ : Fin (m + 2) => (volume : Measure ℝ))).restrict C := by
      rw [← Measure.restrict_map hMP.measurable hC, hMP.map_eq]
    _ = _ := by
      have hCube : C = Set.univ.pi (fun _ : Fin (m + 2) => W.carrier) := by ext x; simp [C]
      rw [hCube, Measure.restrict_pi_pi]
      rfl

theorem collisionTube_lintegral_le_labelled (W : BoundedRegion) (a b : ℝ) (hab : a < b)
    (hContain : Ioo a b ⊆ W.carrier) (m : ℕ)
    (H : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p in collisionTubeParameters a b m, H (tubeTupleMap m p) ∂tubeParameterVolume m) ≤
      ∫⁻ x, H x ∂labelledInteriorVolume W (m + 2) := by
  have h := lintegral_mono' (collisionTube_map_restrict_le_labelled W a b hab hContain m) (le_refl H)
  have hf : Measurable (tubeTupleMap m) := (measurePreserving_collisionTubeTuple m).measurable
  rw [lintegral_map hH hf] at h
  exact h

theorem tubeTupleMap_pair_distance (a b : ℝ) (m : ℕ)
    (p : (ℝ × ℝ) × (Fin m → ℝ)) (hp : p ∈ collisionTubeParameters a b m) :
    |tubeTupleMap m p 0 - tubeTupleMap m p 1| = p.1.2 := by
  have hChart := collisionTube_chart m p.1.1 p.1.2 p.2 hp.1.1 hp.1.2 hp.2
  change |collisionTubeTuple m p.1.1 p.1.2 p.2 0 - collisionTubeTuple m p.1.1 p.1.2 p.2 1| = p.1.2
  rw [hChart.2.1, hChart.2.2,
    show p.1.1 - (p.1.1 + p.1.2) = -p.1.2 by ring, abs_neg, abs_of_nonneg hp.1.2.1]

theorem collisionTube_weighted_lintegral_le (β : ℝ) (W : BoundedRegion) (a b : ℝ) (hab : a < b)
    (hContain : Ioo a b ⊆ W.carrier) (m : ℕ) (ρ : (Fin (m + 2) → ℝ) → ℝ) (hρ : Measurable ρ)
    (c : ℝ) (hc : 0 ≤ c)
    (hLower : ∀ x ∈ collisionTube a b m, c * |x 0 - x 1| ^ β ≤ ρ x)
    (H : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ENNReal.ofReal c *
        (∫⁻ p in collisionTubeParameters a b m, ENNReal.ofReal (p.1.2 ^ β) * H (tubeTupleMap m p)
          ∂tubeParameterVolume m) ≤
      ∫⁻ x, H x ∂(labelledInteriorVolume W (m + 2)).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  calc
    _ = ∫⁻ p in collisionTubeParameters a b m,
        ENNReal.ofReal c * (ENNReal.ofReal (p.1.2 ^ β) * H (tubeTupleMap m p)) ∂tubeParameterVolume m :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ p in collisionTubeParameters a b m,
        ENNReal.ofReal (ρ (tubeTupleMap m p)) * H (tubeTupleMap m p) ∂tubeParameterVolume m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (isCompact_collisionTubeParameters a b m).measurableSet] with p hp
      have hReal : c * (p.1.2 ^ β) ≤ ρ (tubeTupleMap m p) := by
        simpa only [tubeTupleMap_pair_distance a b m p hp] using hLower (tubeTupleMap m p) ⟨p, hp, rfl⟩
      have hENN : ENNReal.ofReal c * ENNReal.ofReal (p.1.2 ^ β) ≤ ENNReal.ofReal (ρ (tubeTupleMap m p)) := by
        rw [← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal hReal
      simpa only [mul_assoc] using mul_le_mul hENN le_rfl bot_le bot_le
    _ ≤ ∫⁻ x, ENNReal.ofReal (ρ x) * H x ∂labelledInteriorVolume W (m + 2) :=
      collisionTube_lintegral_le_labelled W a b hab hContain m _ ((ENNReal.measurable_ofReal.comp hρ).mul hH)
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp hρ) hH).symm

/-- The same chart measure as a product of separately restricted Lebesgue measures. -/
def tubeRestrictedParameterVolume (a b : ℝ) (m : ℕ) : Measure ((ℝ × ℝ) × (Fin m → ℝ)) :=
  let d := collisionTubeScale a b m
  (((volume : Measure ℝ).restrict (Icc (a + d) (a + 2 * d))).prod
    ((volume : Measure ℝ).restrict (Icc 0 d))).prod
      (Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k)))

theorem tubeRestrictedParameterVolume_eq (a b : ℝ) (m : ℕ) :
    tubeRestrictedParameterVolume a b m = (tubeParameterVolume m).restrict (collisionTubeParameters a b m) := by
  let T := {u : Fin m → ℝ | ∀ k, u k ∈ collisionTubeOtherInterval a b m k}
  have hPi : (Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k))) =
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).restrict T := by
    have hT : T = Set.univ.pi (collisionTubeOtherInterval a b m) := by ext u; simp [T]
    rw [hT, Measure.restrict_pi_pi]
  unfold tubeRestrictedParameterVolume
  dsimp only
  rw [hPi, Measure.prod_restrict, Measure.prod_restrict]
  rfl

/-- The unweighted chart integral under separately restricted z, t, and tail
Lebesgue measures is dominated by the full labelled interior integral. -/
theorem collisionTube_product_lintegral_le_labelled (W : BoundedRegion) (a b : ℝ) (hab : a < b)
    (hContain : Ioo a b ⊆ W.carrier) (m : ℕ)
    (H : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p, H (tubeTupleMap m p) ∂tubeRestrictedParameterVolume a b m) ≤
      ∫⁻ x, H x ∂labelledInteriorVolume W (m + 2) := by
  rw [tubeRestrictedParameterVolume_eq]
  exact collisionTube_lintegral_le_labelled W a b hab hContain m H hH

/-- The pair-density lower bound transfers every nonnegative measurable mark,
including marked energy, from the weighted chart to the conditional labelled law. -/
theorem collisionTube_weighted_product_lintegral_le (β : ℝ) (W : BoundedRegion)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) (m : ℕ)
    (ρ : (Fin (m + 2) → ℝ) → ℝ) (hρ : Measurable ρ) (c : ℝ) (hc : 0 ≤ c)
    (hLower : ∀ x ∈ collisionTube a b m, c * |x 0 - x 1| ^ β ≤ ρ x)
    (H : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ENNReal.ofReal c *
        (∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) * H (tubeTupleMap m p)
          ∂tubeRestrictedParameterVolume a b m) ≤
      ∫⁻ x, H x ∂(labelledInteriorVolume W (m + 2)).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  rw [tubeRestrictedParameterVolume_eq]
  exact collisionTube_weighted_lintegral_le β W a b hab hContain m ρ hρ c hc hLower H hH

theorem collisionTube_canonical_weighted_product_lintegral_le (β : ℝ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) (m : ℕ)
    (r : ℕ → SineBetaDLR.Configuration) (ξ : SineBetaDLR.Configuration) (c : ℝ) (hc : 0 ≤ c)
    (hLower : ∀ x ∈ collisionTube a b m, c * |x 0 - x 1| ^ β ≤
      canonicalLabelledSectorDensity β (W.toWindow hW) r (fun _ => m + 2) ξ x)
    (H : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ENNReal.ofReal c *
        (∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) * H (tubeTupleMap m p)
          ∂tubeRestrictedParameterVolume a b m) ≤
      ∫⁻ x, H x ∂(labelledInteriorVolume W (m + 2)).withDensity (fun x => ENNReal.ofReal
        (canonicalLabelledSectorDensity β (W.toWindow hW) r (fun _ => m + 2) ξ x)) :=
  collisionTube_weighted_product_lintegral_le β W a b hab hContain m _
    (measurable_canonicalLabelledSectorDensity β (W.toWindow hW) r measurable_const ξ)
    c hc hLower H hH

/-- Tonelli rearrangement with the collision parameter t innermost, leaving
z and the separated tail coordinates as the slice parameters. -/
theorem tubeRestrictedParameterVolume_lintegral_t_inner (a b : ℝ) (m : ℕ)
    (F : ((ℝ × ℝ) × (Fin m → ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂tubeRestrictedParameterVolume a b m) =
      ∫⁻ z in Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m),
        ∫⁻ u, ∫⁻ t in Icc 0 (collisionTubeScale a b m), F ((z, t), u)
          ∂(volume : Measure ℝ)
          ∂Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k))
          ∂(volume : Measure ℝ) := by
  have hSection (z : ℝ) : Measurable (fun p : ℝ × (Fin m → ℝ) => F ((z, p.1), p.2)) :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  unfold tubeRestrictedParameterVolume
  dsimp only
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro z
  exact lintegral_lintegral_swap (hSection z).aemeasurable

end
end SineBetaTailTriviality
end
