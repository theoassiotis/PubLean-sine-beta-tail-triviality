module

public import SineBetaTailTriviality.CollisionTubeMeasure
public import SineBetaTailTriviality.CollisionChartEnergy

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

/-- The joint conditional law controls arbitrary nonnegative measurable global marks. -/
theorem lintegral_glued_of_interior_joint {P : PointProcess}
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hJoint : exteriorInteriorLaw P (W.toWindow hW) =
      (exteriorMarginal P (W.toWindow hW)) ⊗ₘ K)
    (H : Configuration → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ γ, H γ ∂(P : Measure Configuration)) =
      ∫⁻ ξ, ∫⁻ η, H (ξ.add η) ∂K ξ ∂(P : Measure Configuration).map W.exterior := by
  have hRecon (γ : Configuration) : (W.exterior γ).add (γ.restrict W.carrier W.measurable) = γ := by
    apply Configuration.ext_measure
    change γ.measure.restrict W.carrierᶜ + γ.measure.restrict W.carrier = γ.measure
    rw [add_comm, Measure.restrict_add_restrict_compl W.measurable]
  have hAdd : Measurable (fun p : Configuration × Configuration => H (p.1.add p.2)) :=
    hH.comp Configuration.measurable_add
  have hObservation : Measurable (fun γ : Configuration =>
      (W.exterior γ, γ.restrict W.carrier W.measurable)) :=
    (Configuration.measurable_restrict W.measurable.compl).prodMk
      (Configuration.measurable_restrict W.measurable)
  calc
    _ = ∫⁻ γ, H ((W.exterior γ).add (γ.restrict W.carrier W.measurable)) ∂(P : Measure Configuration) :=
      lintegral_congr (fun γ => congrArg H (hRecon γ).symm)
    _ = ∫⁻ p, H (p.1.add p.2) ∂exteriorInteriorLaw P (W.toWindow hW) := by
      change _ = ∫⁻ p, H (p.1.add p.2) ∂(P : Measure Configuration).map
        (fun γ => (W.exterior γ, γ.restrict W.carrier W.measurable))
      exact (lintegral_map hAdd hObservation).symm
    _ = _ := by rw [hJoint, Measure.lintegral_compProd hAdd]; rfl

/-- A common pointwise pair bound on a measurable exterior set yields global
domination of the weighted collision chart, with every measurable global mark. -/
theorem collisionChart_global_domination_of_sector {P : PointProcess} (β : ℝ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) (m : ℕ)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hJoint : exteriorInteriorLaw P (W.toWindow hW) = (exteriorMarginal P (W.toWindow hW)) ⊗ₘ K)
    (S : Set Configuration) (hS : MeasurableSet S) (c : ℝ) (hc : 0 ≤ c)
    (ρ : Configuration → (Fin (m + 2) → ℝ) → ℝ)
    (hρ : ∀ ξ ∈ S, Measurable (ρ ξ))
    (hLaw : ∀ ξ ∈ S, K ξ = ((labelledInteriorVolume W (m + 2)).withDensity
      (fun x => ENNReal.ofReal (ρ ξ x))).map Configuration.ofTuple)
    (hLower : ∀ ξ ∈ S, ∀ x ∈ collisionTube a b m, c * |x 0 - x 1| ^ β ≤ ρ ξ x)
    (H : Configuration → ℝ≥0∞) (hH : Measurable H) :
    ENNReal.ofReal c *
        (∫⁻ ξ in S, ∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) *
          H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))
            ∂tubeRestrictedParameterVolume a b m ∂(P : Measure Configuration).map W.exterior) ≤
      ∫⁻ γ, H γ ∂(P : Measure Configuration) := by
  have hPoint (ξ : Configuration) (hξ : ξ ∈ S) :
      ENNReal.ofReal c *
          (∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) * H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))
            ∂tubeRestrictedParameterVolume a b m) ≤ ∫⁻ η, H (ξ.add η) ∂K ξ := by
    have hGlue : Measurable (fun η : Configuration => H (ξ.add η)) :=
      hH.comp (Configuration.measurable_add.comp (measurable_const.prodMk measurable_id))
    have hMark : Measurable (fun x : Fin (m + 2) → ℝ => H (ξ.add (Configuration.ofTuple x))) :=
      hGlue.comp (Configuration.measurable_ofTuple _)
    have h := collisionTube_weighted_product_lintegral_le β W a b hab hContain m
      (ρ ξ) (hρ ξ hξ) c hc (hLower ξ hξ) _ hMark
    rw [hLaw ξ hξ, lintegral_map hGlue (Configuration.measurable_ofTuple _)]
    exact h
  calc
    _ = ∫⁻ ξ in S, ENNReal.ofReal c *
        (∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) * H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))
          ∂tubeRestrictedParameterVolume a b m) ∂(P : Measure Configuration).map W.exterior :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ξ in S, ∫⁻ η, H (ξ.add η) ∂K ξ ∂(P : Measure Configuration).map W.exterior := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with ξ hξ
      exact hPoint ξ hξ
    _ ≤ ∫⁻ ξ, ∫⁻ η, H (ξ.add η) ∂K ξ ∂(P : Measure Configuration).map W.exterior :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := (lintegral_glued_of_interior_joint W hW K hJoint H hH).symm

/-- A positive exterior set in one fixed count sector supports the weighted
collision chart, with a uniform lower constant and domination by the Sine-beta law. -/
theorem sineBetaLaw_exists_global_collisionChart_domination (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) (hW : 1 < volume W.carrier) (hCompact : IsCompact W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) :
    ∃ (m : ℕ) (S : Set Configuration) (c : ℝ), MeasurableSet S ∧
      0 < ((sineBetaLaw β hβ : Measure Configuration).map W.exterior) S ∧ 0 < c ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        W.exterior γ ∈ S → γ.count W.carrier = m + 2) ∧
      ∀ H : Configuration → ℝ≥0∞, Measurable H →
        ENNReal.ofReal c *
            (∫⁻ ξ in S, ∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) *
              H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))
                ∂tubeRestrictedParameterVolume a b m
                ∂(sineBetaLaw β hβ : Measure Configuration).map W.exterior) ≤
          ∫⁻ γ, H γ ∂(sineBetaLaw β hβ : Measure Configuration) := by
  obtain ⟨N, hN, m, r, S, c, hr, hc, hS, hLevel, hSPos, hcPos, hSector⟩ :=
    sineBetaLaw_positive_capacity_sector_inputs β hβ W hW hCompact a b hab hContain
  have hJoint := (sineBetaLaw_canonicalDLR β hβ).exteriorInteriorLaw_eq_compProd
    (W.toWindow (zero_lt_one.trans hW)) hr hN hc
  refine ⟨m, S, c, hS, hSPos, hcPos, ?_, ?_⟩
  · filter_upwards [hc] with γ hγ hIn
    exact hγ.symm.trans (hLevel hIn)
  · intro H hH
    exact collisionChart_global_domination_of_sector β W (zero_lt_one.trans hW) a b hab hContain m
      (exteriorGibbsKernel β (W.toWindow (zero_lt_one.trans hW)) r hN) hJoint S hS c hcPos.le
      (fun ξ => canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => m + 2) ξ)
      (fun ξ _ => measurable_canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r measurable_const ξ)
      (fun ξ hξ => (hSector ξ hξ).1) (fun ξ hξ => (hSector ξ hξ).2) H hH

theorem measurable_collisionChart_mark (β : ℝ) (m : ℕ) (ξ : Configuration)
    (H : Configuration → ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) =>
      ENNReal.ofReal (p.1.2 ^ β) * H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))) := by
  have hTube : Measurable (tubeTupleMap m) := (measurePreserving_collisionTubeTuple m).measurable
  have hConfiguration : Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) =>
      ξ.add (Configuration.ofTuple (tubeTupleMap m p))) :=
    Configuration.measurable_add.comp
      (measurable_const.prodMk ((Configuration.measurable_ofTuple _).comp hTube))
  have hPower : Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) => p.1.2 ^ β) := by fun_prop
  exact (ENNReal.measurable_ofReal.comp hPower).mul (hH.comp hConfiguration)

/-- The global domination with t innermost, directly matching the weighted
one-dimensional trace estimate on each exterior/z/tail slice. -/
theorem sineBetaLaw_exists_global_collisionChart_domination_t_inner (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) (hW : 1 < volume W.carrier) (hCompact : IsCompact W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) :
    ∃ (m : ℕ) (S : Set Configuration) (c : ℝ), MeasurableSet S ∧
      0 < ((sineBetaLaw β hβ : Measure Configuration).map W.exterior) S ∧ 0 < c ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        W.exterior γ ∈ S → γ.count W.carrier = m + 2) ∧
      ∀ H : Configuration → ℝ≥0∞, Measurable H →
        ENNReal.ofReal c *
            (∫⁻ ξ in S,
              ∫⁻ z in Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m),
                ∫⁻ u, ∫⁻ t in Icc 0 (collisionTubeScale a b m),
                  ENNReal.ofReal (t ^ β) * H (ξ.add (Configuration.ofTuple (collisionTubeTuple m z t u)))
                  ∂(volume : Measure ℝ)
                  ∂Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k))
                  ∂(volume : Measure ℝ)
                  ∂(sineBetaLaw β hβ : Measure Configuration).map W.exterior) ≤
          ∫⁻ γ, H γ ∂(sineBetaLaw β hβ : Measure Configuration) := by
  obtain ⟨m, S, c, hS, hSPos, hc, hCount, hBound⟩ :=
    sineBetaLaw_exists_global_collisionChart_domination β hβ W hW hCompact a b hab hContain
  refine ⟨m, S, c, hS, hSPos, hc, hCount, ?_⟩
  intro H hH
  have hFubini (ξ : Configuration) := tubeRestrictedParameterVolume_lintegral_t_inner a b m _
    (measurable_collisionChart_mark β m ξ H hH)
  calc
    _ = ENNReal.ofReal c *
        (∫⁻ ξ in S, ∫⁻ p, ENNReal.ofReal (p.1.2 ^ β) *
          H (ξ.add (Configuration.ofTuple (tubeTupleMap m p)))
            ∂tubeRestrictedParameterVolume a b m
            ∂(sineBetaLaw β hβ : Measure Configuration).map W.exterior) := by
      congr 1
      apply lintegral_congr
      intro ξ
      simpa only [tubeTupleMap] using (hFubini ξ).symm
    _ ≤ _ := hBound H hH

def collisionChartSliceBase (a b : ℝ) (m : ℕ) : Measure (ℝ × (Fin m → ℝ)) :=
  ((volume : Measure ℝ).restrict
    (Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m))).prod
      (Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k)))

theorem collisionChartSliceBase_mass_pos {a b : ℝ} (hab : a < b) (m : ℕ) :
    0 < collisionChartSliceBase a b m univ := by
  have hd := collisionTubeScale_pos hab m
  have hZ : 0 < (volume : Measure ℝ) (Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hTail : 0 < (Measure.pi (fun k : Fin m =>
      (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k))) univ := by
    rw [Measure.pi_univ]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    rw [Measure.restrict_apply_univ, collisionTubeOtherInterval, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  unfold collisionChartSliceBase
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  exact ENNReal.mul_pos hZ.ne' hTail.ne'

theorem collisionChartSliceBase_ae_parameters (a b : ℝ) (m : ℕ) :
    ∀ᵐ q ∂collisionChartSliceBase a b m,
      q.1 ∈ Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m) ∧
      ∀ k : Fin m, q.2 k ∈ collisionTubeOtherInterval a b m k := by
  have hTail : ∀ᵐ u ∂Measure.pi (fun k : Fin m =>
      (volume : Measure ℝ).restrict (collisionTubeOtherInterval a b m k)),
      ∀ k, u k ∈ collisionTubeOtherInterval a b m k := by
    apply ae_all_iff.mpr
    intro k
    exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
    (Measure.quasiMeasurePreserving_snd.ae hTail)

/-- Exact chart data for `collisionCapacity_pos_of_weightedChart`, with s=1. -/
theorem sineBetaLaw_exists_weightedCollisionChart (β : ℝ) (hβ : 0 < β) :
    ∃ (m : ℕ) (d c : ℝ) (ν : Measure (Configuration × (ℝ × (Fin m → ℝ)))),
      0 < d ∧ 0 < c ∧ 0 < ν univ ∧
      (∀ᵐ p ∂ν, p.1 ∈ Configuration.Inside (Ioo (-1 : ℝ) 1)ᶜ ∧
        ∀ t ∈ Icc 0 d, ∀ i, collisionTubeTuple m p.2.1 t p.2.2 i ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ H : Configuration → ℝ≥0∞, Measurable H →
        ENNReal.ofReal c * (∫⁻ p, ∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) *
          H (collisionSliceConfiguration p.1 p.2.1 p.2.2 t) ∂(volume : Measure ℝ) ∂ν) ≤
            ∫⁻ γ, H γ ∂(sineBetaLaw β hβ : Measure Configuration) := by
  let W := capacitySectorClosedInterval (-1) 1
  have hW : 1 < volume W.carrier := capacitySectorClosedInterval_volume_gt_one (-1) 1 (by norm_num)
  have hCompact : IsCompact W.carrier := isCompact_Icc
  obtain ⟨m, S, c, hS, hSPos, hc, _, hBound⟩ :=
    sineBetaLaw_exists_global_collisionChart_domination_t_inner β hβ W hW hCompact (-1) 1
      (by norm_num) Ioo_subset_Icc_self
  let π := (sineBetaLaw β hβ : Measure Configuration).map W.exterior
  let d := collisionTubeScale (-1) 1 m
  let ν := (π.restrict S).prod (collisionChartSliceBase (-1) 1 m)
  let : SigmaFinite (collisionChartSliceBase (-1) 1 m) := by
    unfold collisionChartSliceBase
    infer_instance
  have hd : 0 < d := collisionTubeScale_pos (by norm_num : (-1 : ℝ) < 1) m
  have hν : 0 < ν univ := by
    change 0 < ((π.restrict S).prod (collisionChartSliceBase (-1) 1 m)) univ
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos hSPos.ne' (collisionChartSliceBase_mass_pos (by norm_num : (-1 : ℝ) < 1) m).ne'
  have hExterior : ∀ᵐ ξ ∂π, ξ ∈ Configuration.Inside (Ioo (-1 : ℝ) 1)ᶜ := by
    have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
    apply (ae_map_iff hExt.aemeasurable (Configuration.measurableSet_inside measurableSet_Ioo.compl)).mpr
    apply Eventually.of_forall
    intro γ
    change (W.exterior γ).measure ((Ioo (-1 : ℝ) 1)ᶜᶜ) = 0
    rw [compl_compl]
    change (γ.measure.restrict (Icc (-1 : ℝ) 1)ᶜ) (Ioo (-1 : ℝ) 1) = 0
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hInt : Ioo (-1 : ℝ) 1 ∩ (Icc (-1 : ℝ) 1)ᶜ = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hx.2 ⟨hx.1.1.le, hx.1.2.le⟩)
      · intro hx
        cases hx
    rw [hInt, measure_empty]
  refine ⟨m, d, c, ν, hd, hc, hν, ?_, ?_⟩
  · have hξν : ∀ᵐ p ∂ν, p.1 ∈ Configuration.Inside (Ioo (-1 : ℝ) 1)ᶜ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hExterior)
    have hParamsν : ∀ᵐ p ∂ν,
        p.2.1 ∈ Icc (-1 + d) (-1 + 2 * d) ∧
        ∀ k : Fin m, p.2.2 k ∈ collisionTubeOtherInterval (-1) 1 m k :=
      Measure.quasiMeasurePreserving_snd.ae (collisionChartSliceBase_ae_parameters (-1) 1 m)
    filter_upwards [hξν, hParamsν] with p hp hParams
    refine ⟨hp, fun t ht i => ?_⟩
    apply collisionTube_inside (by norm_num : (-1 : ℝ) < 1) m _ _ i
    exact (collisionTube_chart m p.2.1 t p.2.2 hParams.1 ht hParams.2).1
  · intro H hH
    have hMark : Measurable (fun q : (Configuration × (ℝ × (Fin m → ℝ))) × ℝ =>
        ENNReal.ofReal (q.2 ^ β) * H (collisionSliceConfiguration q.1.1 q.1.2.1 q.1.2.2 q.2)) := by
      have hPower : Measurable (fun q : (Configuration × (ℝ × (Fin m → ℝ))) × ℝ => q.2 ^ β) := by fun_prop
      exact (ENNReal.measurable_ofReal.comp hPower).mul (hH.comp (measurable_collisionSliceConfiguration m))
    have hInner : Measurable (fun p : Configuration × (ℝ × (Fin m → ℝ)) =>
        ∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) * H (collisionSliceConfiguration p.1 p.2.1 p.2.2 t)) :=
      hMark.lintegral_prod_right'
    have hFlatten : (∫⁻ p, ∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) *
        H (collisionSliceConfiguration p.1 p.2.1 p.2.2 t) ∂(volume : Measure ℝ) ∂ν) =
        ∫⁻ ξ in S, ∫⁻ z in Icc (-1 + d) (-1 + 2 * d),
          ∫⁻ u, ∫⁻ t in Icc 0 d, ENNReal.ofReal (t ^ β) *
            H (collisionSliceConfiguration ξ z u t) ∂(volume : Measure ℝ)
            ∂Measure.pi (fun k : Fin m => (volume : Measure ℝ).restrict (collisionTubeOtherInterval (-1) 1 m k))
            ∂(volume : Measure ℝ) ∂π := by
      change (∫⁻ p, _ ∂(π.restrict S).prod (collisionChartSliceBase (-1) 1 m)) = _
      rw [lintegral_prod _ hInner.aemeasurable]
      apply lintegral_congr
      intro ξ
      have hSection := Measurable.of_uncurry_left
        (f := fun ξ (q : ℝ × (Fin m → ℝ)) => ∫⁻ t in Icc 0 d,
          ENNReal.ofReal (t ^ β) * H (collisionSliceConfiguration ξ q.1 q.2 t)) hInner (x := ξ)
      exact lintegral_prod _ hSection.aemeasurable
    rw [hFlatten]
    exact hBound H hH

end
end SineBetaTailTriviality
end
