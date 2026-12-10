module

public import CollisionNoncollision.PairSectorChart
public import CollisionNoncollision.SectorGraph

/-! The restriction to the two colliding labels and the remainder in §3.1,
with the lower bound from Assumption 1.3(2). -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (e : X ≃ᵐ Y) {d : X → ℝ≥0∞} (hd : Measurable d) :
    (ν.withDensity d).map e = (ν.map e).withDensity (d ∘ e.symm) := by
  ext A hA
  have hF : Measurable (A.indicator (1 : Y → ℝ≥0∞)) := measurable_const.indicator hA
  have hG : Measurable (fun x : X => A.indicator (1 : Y → ℝ≥0∞) (e x)) := hF.comp e.measurable
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map_equiv _ e,
    lintegral_withDensity_eq_lintegral_mul _ hd hG,
    lintegral_withDensity_eq_lintegral_mul _ (hd.comp e.symm.measurable) hF,
    lintegral_map_equiv _ e]
  simp

theorem map_sectorMeasure_pairRemainderEquiv {μ : Law} {r : ℝ} {k : ℕ}
    {p : Density (k + 2)} (hp : Measurable p) :
    (sectorMeasure μ r p).map (pairRemainderEquiv k) =
      (↑((k + 2).factorial) : ℝ≥0∞)⁻¹ •
        (((exteriorLaw μ r).prod (windowVolume r k)).prod (windowVolume r 2)).withDensity
          (fun x => (p ((pairRemainderEquiv k).symm x) : ℝ≥0∞)) := by
  rw [sectorMeasure, Measure.map_smul _ (pairRemainderEquiv k).measurable.aemeasurable,
    map_withDensity_equiv _ _ hp.coe_nnreal_ennreal,
    map_pairRemainderEquiv_prod]
  rfl

def pairGapWeight (β : ℝ) (q : Tuple 2) : ℝ≥0∞ := ENNReal.ofReal (|q 0 - q 1| ^ β)

theorem measurable_pairGapWeight (β : ℝ) : Measurable (pairGapWeight β) := by
  unfold pairGapWeight
  fun_prop

def pairWeightMeasure (β : ℝ) (S : Set (Tuple 2)) : Measure (Tuple 2) :=
  (volume.restrict S).withDensity (pairGapWeight β)

instance (β : ℝ) (S : Set (Tuple 2)) : SigmaFinite (pairWeightMeasure β S) := by
  unfold pairWeightMeasure pairGapWeight
  infer_instance

theorem pairWeightMeasure_mono (β : ℝ) {S T : Set (Tuple 2)} (h : S ⊆ T) :
    pairWeightMeasure β S ≤ pairWeightMeasure β T :=
  Measure.le_iff.mpr fun A hA => by
    simp only [pairWeightMeasure, withDensity_apply _ hA]
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl (Measure.restrict_mono h le_rfl)) le_rfl

theorem ae_mem_pairWeightMeasure (β : ℝ) {S : Set (Tuple 2)} (hS : MeasurableSet S) :
    ∀ᵐ q ∂(pairWeightMeasure β S), q ∈ S :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hS)

def collisionRemainderMeasure (μ : Law) (r : ℝ) {k : ℕ} (G : Set Configuration)
    (K : Set (Tuple k)) : Measure (Configuration × Tuple k) :=
  ((exteriorLaw μ r).restrict G).prod (volume.restrict K)

theorem collisionRemainderMeasure_univ (μ : Law) (r : ℝ) {k : ℕ}
    (G : Set Configuration) (K : Set (Tuple k)) :
    collisionRemainderMeasure μ r G K univ = exteriorLaw μ r G * volume K := by
  rw [collisionRemainderMeasure, ← univ_prod_univ, Measure.prod_prod]
  simp

theorem collisionRemainderMeasure_ae_mem (μ : Law) (r : ℝ) {k : ℕ} {G : Set Configuration}
    {K : Set (Tuple k)} (hG : MeasurableSet G) (hK : MeasurableSet K) :
    ∀ᵐ p ∂(collisionRemainderMeasure μ r G K), p ∈ G ×ˢ K := by
  unfold collisionRemainderMeasure
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (hG.prod hK)]
  filter_upwards [ae_restrict_mem hG (μ := exteriorLaw μ r)] with η hη
  filter_upwards [ae_restrict_mem hK (μ := volume)] with z hz
  exact ⟨hη, hz⟩

theorem mul_lintegral_le_of_smul_le_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {m : Measure Y} {d : ℝ≥0∞} {e : X ≃ᵐ Y}
    (hle : d • m ≤ ν.map e) (A : X → ℝ≥0∞) :
    d * (∫⁻ y, A (e.symm y) ∂m) ≤ ∫⁻ x, A x ∂ν := by
  have h := lintegral_mono' hle (le_refl (fun y => A (e.symm y)))
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map_equiv _ e] at h
  simpa only [MeasurableEquiv.symm_apply_apply] using h

theorem lintegral_le_inv_mul_of_smul_le_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {m : Measure Y} {d : ℝ≥0∞} {e : X ≃ᵐ Y}
    (hd : d ≠ 0) (hd' : d ≠ ⊤) (hle : d • m ≤ ν.map e) (A : X → ℝ≥0∞) :
    (∫⁻ y, A (e.symm y) ∂m) ≤ d⁻¹ * ∫⁻ x, A x ∂ν := by
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  rw [← mul_assoc, ENNReal.mul_inv_cancel hd hd', one_mul]
  exact mul_lintegral_le_of_smul_le_map hle A

/-- The paper's weighted pair integrals, with the conditional-sector
factorial and the lower density constant kept explicit. -/
theorem weightedPairMeasure_le_sector {μ : Law} {r a b β c : ℝ} {k : ℕ}
    {G : Set Configuration} {K : Set (Tuple k)} {p : Density (k + 2)}
    (hp : Measurable p) (hJ : Ioo a b ⊆ window r) (hK : K ⊆ windowTuples r k)
    (hbound : ∀ᵐ η ∂((exteriorLaw μ r).restrict G),
      ∀ᵐ w ∂((volume : Measure (Tuple 2 × Tuple k)).restrict
        ((Set.pi univ (fun _ : Fin 2 => Ioo a b)) ×ˢ K)),
        c * |w.1 0 - w.1 1| ^ β ≤ (p (η, pairWithRemainder (w.1 0) (w.1 1) w.2) : ℝ)) :
    ((↑((k + 2).factorial) : ℝ≥0∞)⁻¹ * ENNReal.ofReal c) •
      ((collisionRemainderMeasure μ r G K).prod
        (pairWeightMeasure β (Set.pi univ (fun _ : Fin 2 => Ioo a b)))) ≤
      (sectorMeasure μ r p).map (pairRemainderEquiv k) := by
  let J : Set (Tuple 2) := Set.pi univ (fun _ : Fin 2 => Ioo a b)
  let m := collisionRemainderMeasure μ r G K
  let d (x : (Configuration × Tuple k) × Tuple 2) : ℝ≥0∞ :=
    (p ((pairRemainderEquiv k).symm x) : ℝ≥0∞)
  have hd : Measurable d := hp.coe_nnreal_ennreal.comp (pairRemainderEquiv k).symm.measurable
  have hbound' : ∀ᵐ x ∂(m.prod (volume.restrict J)), ENNReal.ofReal c * pairGapWeight β x.2 ≤ d x := by
    have hM : MeasurableSet {x : (Configuration × Tuple k) × Tuple 2 |
        ENNReal.ofReal c * pairGapWeight β x.2 ≤ d x} :=
      measurableSet_le (measurable_const.mul ((measurable_pairGapWeight β).comp measurable_snd)) hd
    rw [Measure.ae_prod_iff_ae_ae hM]
    change ∀ᵐ y ∂(((exteriorLaw μ r).restrict G).prod (volume.restrict K)),
      ∀ᵐ q ∂(volume.restrict J), ENNReal.ofReal c * pairGapWeight β q ≤ d (y, q)
    have hinner : MeasurableSet {y : Configuration × Tuple k |
        ∀ᵐ q ∂(volume.restrict J), ENNReal.ofReal c * pairGapWeight β q ≤ d (y, q)} := by
      rw [show {y : Configuration × Tuple k |
          ∀ᵐ q ∂(volume.restrict J), ENNReal.ofReal c * pairGapWeight β q ≤ d (y, q)} =
          {y | (volume.restrict J) (Prod.mk y ⁻¹'
            {x : (Configuration × Tuple k) × Tuple 2 |
              ENNReal.ofReal c * pairGapWeight β x.2 ≤ d x}ᶜ) = 0} by ext y; exact ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left hM.compl) measurable_const
    rw [Measure.ae_prod_iff_ae_ae hinner]
    filter_upwards [hbound] with η hη
    have hM' : MeasurableSet {x : Tuple 2 × Tuple k |
        c * |x.1 0 - x.1 1| ^ β ≤ (p (η, pairWithRemainder (x.1 0) (x.1 1) x.2) : ℝ)} := by
      have hq (i : Fin 2) : Measurable (fun q : Tuple 2 × Tuple k => q.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      have hw₀ : Measurable (fun t : ℝ => |t| ^ β) := by
        clear * - β
        fun_prop
      have hw : Measurable (fun q : Tuple 2 × Tuple k => c * |q.1 0 - q.1 1| ^ β) :=
        measurable_const.mul (hw₀.comp ((hq 0).sub (hq 1)))
      apply measurableSet_le hw
      have he : Measurable (fun q : Tuple 2 × Tuple k =>
          (pairRemainderEquiv k).symm ((η, q.2), q.1)) :=
        (pairRemainderEquiv k).symm.measurable.comp
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
      simpa only [Function.comp_apply, pairRemainderEquiv_symm_apply] using
        (hp.comp he).coe_nnreal_real
    have hs : (volume : Measure (Tuple 2 × Tuple k)).restrict (J ×ˢ K) =
        (volume.restrict J).prod (volume.restrict K) := (Measure.prod_restrict J K).symm
    rw [hs, Measure.ae_prod_iff_ae_ae hM', Measure.ae_ae_comm hM'] at hη
    filter_upwards [hη] with z hz
    filter_upwards [hz] with q hq
    rw [show d ((η, z), q) = (p (η, pairWithRemainder (q 0) (q 1) z) : ℝ≥0∞) by
      simp [d], pairGapWeight, ← ENNReal.ofReal_mul' (Real.rpow_nonneg (abs_nonneg _) _)]
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hq
  have hbase : m.prod (volume.restrict J) ≤
      ((exteriorLaw μ r).prod (windowVolume r k)).prod (windowVolume r 2) := by
    let (n : ℕ) : SigmaFinite (windowVolume r n) := by
      unfold windowVolume
      infer_instance
    apply Measure.prod_mono
    · exact Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hK le_rfl)
    · have hrect : J ⊆ windowTuples r 2 := fun _ hq i _ => hJ (hq i trivial)
      exact Measure.restrict_mono hrect le_rfl
  rw [map_sectorMeasure_pairRemainderEquiv hp]
  change ((↑((k + 2).factorial) : ℝ≥0∞)⁻¹ * ENNReal.ofReal c) •
      (m.prod (pairWeightMeasure β J)) ≤ _ • _
  rw [← smul_smul]
  have hweighted : ENNReal.ofReal c • (m.prod (pairWeightMeasure β J)) ≤
      (((exteriorLaw μ r).prod (windowVolume r k)).prod (windowVolume r 2)).withDensity d := by
    unfold pairWeightMeasure
    have hw : Measurable (fun x : (Configuration × Tuple k) × Tuple 2 => pairGapWeight β x.2) :=
      (measurable_pairGapWeight β).comp measurable_snd
    rw [prod_withDensity_right (measurable_pairGapWeight β), ← withDensity_smul _ hw]
    refine (withDensity_mono hbound').trans ?_
    exact Measure.le_iff.mpr fun S hS => by
      rw [withDensity_apply _ hS, withDensity_apply _ hS]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl hbase) le_rfl
  intro S
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact hweighted S

end

end CollisionNoncollision

end
