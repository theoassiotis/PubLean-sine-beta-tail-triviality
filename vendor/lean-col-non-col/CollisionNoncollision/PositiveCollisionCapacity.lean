module

public import CollisionNoncollision.CompactCollisionWitness
public import CollisionNoncollision.CollisionTube
public import CollisionNoncollision.PairGraphSlices
public import CollisionNoncollision.PairSmoothExtension

/-! The positive-capacity part of Theorem 1.4, equations (3.3)–(3.7).
The proof uses the graph sequences in the definition of the closed domain. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

noncomputable section

private theorem lintegral_pairGraph_lt_top {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f dx dy : X → ℝ} (hf : Measurable f) (hx : Measurable dx)
    (hMf : MemLp f 2 ν) (hMx : MemLp dx 2 ν) (hMy : MemLp dy 2 ν) :
    (∫⁻ x, pairGraphEnergy (f x) (dx x) (dy x) ∂ν) < ⊤ := by
  rw [lintegral_pairGraphEnergy (dy := dy) hf hx, ← eLpNorm_two_sq hMf.aestronglyMeasurable,
    ← eLpNorm_two_sq hMx.aestronglyMeasurable, ← eLpNorm_two_sq hMy.aestronglyMeasurable]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
    ⟨(ENNReal.pow_ne_top (MemLp.eLpNorm_lt_top hMf).ne).lt_top,
      (ENNReal.pow_ne_top (MemLp.eLpNorm_lt_top hMx).ne).lt_top⟩,
    (ENNReal.pow_ne_top (MemLp.eLpNorm_lt_top hMy).ne).lt_top⟩

private theorem ae_weightedPair_admissible
    {μ : Law} {r β : ℝ} {k : ℕ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {G : Set Configuration} {K : Set (Tuple k)} {J S : Set (Tuple 2)} {d : ℝ≥0∞}
    (hd : d ≠ 0) (hG : MeasurableSet G) (hK : MeasurableSet K) (hS : MeasurableSet S)
    (hSJ : S ⊆ J)
    (hdom : d • ((collisionRemainderMeasure μ r G K).prod (pairWeightMeasure β J)) ≤
      (sectorMeasure μ r (p r (k + 2))).map (pairRemainderEquiv k))
    {O : Set Configuration} (hO : MeasurableSet O)
    (hmap : MapsTo glueCollisionChart ((G ×ˢ K) ×ˢ S) O)
    {f : Configuration → ℝ} (hf : Measurable f)
    (hadm : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ) :
    ∀ᵐ x ∂((collisionRemainderMeasure μ r G K).prod (pairWeightMeasure β S)),
      1 ≤ f (sectorGlue ((pairRemainderEquiv k).symm x)) := by
  let e := pairRemainderEquiv k
  let ν := sectorMeasure μ r (p r (k + 2))
  let m := (collisionRemainderMeasure μ r G K).prod (pairWeightMeasure β S)
  have hm : d • m ≤ ν.map e := by
    refine le_trans ?_ hdom
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.prod_mono le_rfl (pairWeightMeasure_mono β hSJ) A) _
  have hP : MeasurableSet {θ : Configuration | θ ∈ O → 1 ≤ f θ} :=
    hO.imp (measurableSet_le measurable_const hf)
  have h1 : ∀ᵐ x ∂ν, sectorGlue x ∈ O → 1 ≤ f (sectorGlue x) :=
    (ae_map_iff (measurable_sectorGlue (k + 2)).aemeasurable hP).mp
      (ae_mono (map_sectorMeasure_le hreg (k + 2)) ((ae_restrict_iff' hO).mp hadm))
  have h2 : ∀ᵐ x ∂ν.map e, sectorGlue (e.symm x) ∈ O → 1 ≤ f (sectorGlue (e.symm x)) :=
    e.measurableEmbedding.ae_map_iff.mpr (by simpa only [MeasurableEquiv.symm_apply_apply] using h1)
  have h3 : ∀ᵐ x ∂m, sectorGlue (e.symm x) ∈ O → 1 ≤ f (sectorGlue (e.symm x)) :=
    (Measure.ae_ennreal_smul_measure_iff hd).mp (ae_mono hm h2)
  have hmem : ∀ᵐ x ∂m, x ∈ (G ×ˢ K) ×ˢ S := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((hG.prod hK).prod hS)).mpr
    filter_upwards [collisionRemainderMeasure_ae_mem μ r hG hK] with z hz
    filter_upwards [ae_mem_pairWeightMeasure β hS] with q hq
    exact ⟨hz, hq⟩
  filter_upwards [h3, hmem] with x hx hm
  apply hx
  rcases x with ⟨⟨η, z⟩, q⟩
  rw [show e.symm ((η, z), q) = (η, pairWithRemainder (q 0) (q 1) z) from
    pairRemainderEquiv_symm_apply η z q]
  simpa only [glueCollisionChart_apply, sectorGlue] using hmap hm

/-- Every open neighborhood of the compact witness has a uniform lower
bound for the energy plus the squared norm of every admissible graph limit. -/
private theorem collisionWitness_energy_lower
    {μ : Law} {r l u β c a b R : ℝ} {k : ℕ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hR : 0 < R) (hab : a < b)
    (hl : l < a - R) (hu : b + R < u) (hJ : Ioo l u ⊆ window r)
    {G : Set Configuration} {K : Set (Tuple k)} (hG : IsCompact G)
    (hGout : G ⊆ {η | η.measure (window r) = 0}) (hK : IsCompact K) (hKwin : K ⊆ windowTuples r k)
    (hdensity : ∀ᵐ η ∂((exteriorLaw μ r).restrict G),
      ∀ᵐ w ∂((volume : Measure (Tuple 2 × Tuple k)).restrict
        ((Set.pi univ (fun _ : Fin 2 => Ioo l u)) ×ˢ K)),
        c * |w.1 0 - w.1 1| ^ β ≤
          (p r (k + 2) (η, pairWithRemainder (w.1 0) (w.1 1) w.2) : ℝ))
    {O : Set Configuration} (hO : IsOpen O) (hsub : compactCollisionWitness G (Icc a b) K ⊆ O)
    {f : Configuration → ℝ} {E : ℝ≥0∞} (hf : Measurable f) (hE : HasClosedEnergy μ f E)
    (hadm : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ) :
    (2 : ℝ≥0∞)⁻¹ * (((↑((k + 2).factorial) : ℝ≥0∞)⁻¹ * ENNReal.ofReal c) *
      ((exteriorLaw μ r G * volume K) * (ENNReal.ofReal (2 ^ β) *
        (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R))))) ≤
      E + l2DistanceSq μ f 0 := by
  let : T2Space Configuration := SineBetaDLR.Configuration.vague_t2Space
  let J := univ.pi (fun _ : Fin 2 => Ioo l u)
  let m := collisionRemainderMeasure μ r G K
  let ν := sectorMeasure μ r (p r (k + 2))
  let e := pairRemainderEquiv k
  let d := (↑((k + 2).factorial) : ℝ≥0∞)⁻¹ * ENNReal.ofReal c
  have hd : d ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.ofReal_ne_zero_iff.2 hc)
  have hdt : d ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero (k + 2))) ENNReal.ofReal_ne_top
  have hdom : d • (m.prod (pairWeightMeasure β J)) ≤ ν.map e :=
    weightedPairMeasure_le_sector (hreg (k + 2)).1 hJ hKwin hdensity
  have hGm : MeasurableSet G := hG.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨W, hW, hdiag, hmap⟩ := exists_compactCollisionWitness_tube hG isCompact_Icc hK hO hsub
  obtain ⟨ε, hε, hεR, hTube⟩ := collisionTube_exists_uniform_positive_strip isCompact_Icc hW
    (fun t ht => by
      rw [diagonalPairUncenter_zero]
      exact hdiag ⟨t, ht, rfl⟩) hR
  let S := diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε)
  have hS : MeasurableSet S := measurable_diagonalPairCenter (measurableSet_Icc.prod measurableSet_Ioc)
  have hSJ : S ⊆ J := by
    apply Subset.trans ?_ (diagonalPairStrip_subset_square hl hu)
    intro q hq
    exact ⟨hq.1, by linarith [hq.2.1], hq.2.2.trans hεR⟩
  have hmapS : MapsTo glueCollisionChart ((G ×ˢ K) ×ˢ S) O := by
    intro q hq
    apply hmap
    exact ⟨hq.1, hTube ⟨diagonalPairCenter q.2, hq.2, diagonalPairUncenter_center q.2⟩⟩
  have hadmPair := ae_weightedPair_admissible hreg hd hGm hKm hS hSJ hdom hO.measurableSet hmapS hf hadm
  obtain ⟨hMf, _, v, hL, hC, hE⟩ := hE
  obtain ⟨D, hV, hD⟩ := exists_sectorGraph_L2_limit hr hreg (k + 2) v hC hf hL
  let i : Fin (k + 2) := 0
  let j : Fin (k + 2) := 1
  have hij : i ≠ j := by simp [i, j]
  let f₀ (x : Configuration × Tuple (k + 2)) := f (sectorGlue x)
  let V (n : ℕ) (x : Configuration × Tuple (k + 2)) := (v n).val (sectorGlue x)
  let X (n : ℕ) := sectorPartial r (v n).val i
  let Y (n : ℕ) := sectorPartial r (v n).val j
  have mf₀ : Measurable f₀ := hf.comp (measurable_sectorGlue (k + 2))
  have mV (n : ℕ) : Measurable (V n) := (isCore_measurable (v n).property).comp (measurable_sectorGlue _)
  have mX (n : ℕ) : Measurable (X n) := measurable_sectorPartial (v n).property.1 hr i
  have mY (n : ℕ) : Measurable (Y n) := measurable_sectorPartial (v n).property.1 hr j
  let A (x : Configuration × Tuple (k + 2)) := pairGraphEnergy (f₀ x) (D i x) (D j x)
  let B (n : ℕ) (x : Configuration × Tuple (k + 2)) :=
    pairGraphEnergy (V n x - f₀ x) (X n x - D i x) (Y n x - D j x)
  have fL : MemLp f₀ 2 ν := memLp_sectorGlue hreg _ hMf
  have Afin : (∫⁻ x, A x ∂ν) < ⊤ := lintegral_pairGraph_lt_top mf₀ (hD i).1 fL (hD i).2.1 (hD j).2.1
  have Bfin (n : ℕ) : (∫⁻ x, B n x ∂ν) < ⊤ :=
    lintegral_pairGraph_lt_top ((mV n).sub mf₀) ((mX n).sub (hD i).1)
      ((memLp_sectorGlue hreg _ (v n).property.2.1).sub fL)
      ((memLp_sectorPartial hr hreg i (v n).property).sub (hD i).2.1)
      ((memLp_sectorPartial hr hreg j (v n).property).sub (hD j).2.1)
  have Blim : Tendsto (fun n => ∫⁻ x, B n x ∂ν) atTop (𝓝 0) := by
    have hb := (hV.add (hD i).2.2).add (hD j).2.2
    rw [zero_add, zero_add] at hb
    refine hb.congr fun n => ?_
    exact (lintegral_pairGraphEnergy (dy := fun x => Y n x - D j x)
      ((mV n).sub mf₀) ((mX n).sub (hD i).1)).symm
  have hInv := lintegral_le_inv_mul_of_smul_le_map hd hdt hdom
  have hInvtop : d⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hd
  have hMulFin (A : Configuration × Tuple (k + 2) → ℝ≥0∞) (hA : (∫⁻ x, A x ∂ν) < ⊤) :
      (∫⁻ x, A (e.symm x) ∂(m.prod (pairWeightMeasure β J))) < ⊤ :=
    (hInv A).trans_lt (ENNReal.mul_ne_top hInvtop hA.ne).lt_top
  have hBlim : Tendsto (fun n => ∫⁻ x, B n (e.symm x) ∂(m.prod (pairWeightMeasure β J))) atTop (𝓝 0) := by
    have hUpper := ENNReal.Tendsto.const_mul (a := d⁻¹) Blim (Or.inr hInvtop)
    rw [mul_zero] at hUpper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => hInv (B n))
  have hleft : -r < a - R := (hJ ⟨hl, by linarith⟩).1
  have hright : b + R < r := (hJ ⟨by linarith, hu⟩).2
  have hApprox : ∀ᵐ z ∂m, ∀ n : ℕ, ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R),
        g q = V n (e.symm (z, q)) ∧ fderiv ℝ g q (Pi.single 0 1) = X n (e.symm (z, q)) ∧
          fderiv ℝ g q (Pi.single 1 1) = Y n (e.symm (z, q)) := by
    filter_upwards [collisionRemainderMeasure_ae_mem μ r hGm hKm] with z hz
    rcases z with ⟨η, z⟩
    have hη : exterior r η = η := by
      apply SineBetaDLR.Configuration.ext_measure
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hGout hz.1))
    intro n
    obtain ⟨g, hg, heq⟩ := exists_sectorPair_C1_extension_on_strip hr hleft hright
      (v n).property.1 η (hKwin hz.2)
    exact ⟨g, hg, fun q hq => by
      simpa only [V, X, Y, i, j, e, pairRemainderEquiv_symm_apply, sectorRep, sectorGlue, hη] using heq q hq⟩
  have htrace := weightedPairGraph_lintegral_lowerBound hβ0 hβ1 hR hε hεR hl hu
    (mf₀.comp e.symm.measurable) ((hD i).1.comp e.symm.measurable) ((hD j).1.comp e.symm.measurable)
    (fun n => (mV n).comp e.symm.measurable) (fun n => (mX n).comp e.symm.measurable)
    (fun n => (mY n).comp e.symm.measurable) (hMulFin A Afin) (fun n => hMulFin (B n) (Bfin n))
    hBlim hApprox hadmPair
  have henergy := half_pairGraphEnergy_limit_le hr hreg hij hf hMf hL hE
    (hD i).1 (hD i).2.1 (hD j).2.1 (hD i).2.2 (hD j).2.2
  rw [← collisionRemainderMeasure_univ μ r G K]
  exact (mul_le_mul_right (mul_le_mul_right htrace d) _).trans
    ((mul_le_mul_right (mul_lintegral_le_of_smul_le_map hdom A) _).trans henergy)

/-- Positive capacity in Theorem 1.4. Assumption 1.3 is used with its actual
sector densities. The variational lower bound is independent of the open
neighborhood and of the chosen closed-energy witness. -/
theorem collision_capacity_pos_of_assumption13 {μ : Law} (h : Assumption13 μ) :
    0 < capacity μ collision := by
  let : T2Space Configuration := SineBetaDLR.Configuration.vague_t2Space
  obtain ⟨p, hreg, r, l, u, k, G, K, β, c, hr, hlu, hJ, hG, hGout, hGpos, hKwin, hK, -, hKpos,
    hβ0, hβ1, hc, hdensity⟩ := h
  obtain ⟨G₀, hG₀sub, hG₀, hG₀pos⟩ := exists_compact_exterior_positive hG hGpos
  let a := l + (u - l) / 3
  let b := l + 2 * (u - l) / 3
  let R := (u - l) / 6
  have hab : a < b := by dsimp [a, b]; linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hl : l < a - R := by dsimp [a, R]; linarith
  have hu : b + R < u := by dsimp [b, R]; linarith
  let C := (2 : ℝ≥0∞)⁻¹ * (((↑((k + 2).factorial) : ℝ≥0∞)⁻¹ * ENNReal.ofReal c) *
    ((exteriorLaw μ r G₀ * volume K) * (ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)))))
  have hC : 0 < C := by
    apply pos_iff_ne_zero.2
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ENNReal.ofReal_ne_zero_iff.2 hc))
      (mul_ne_zero (mul_ne_zero hG₀pos.ne' hKpos.ne') (weightedDiagonal_lowerConstant_pos hβ1 hR hab).ne'))
  apply hC.trans_le
  unfold capacity
  refine le_iInf fun O => le_iInf fun hO => ?_
  have hsub := (compactCollisionWitness_subset_collision G₀ (Icc a b) K).trans hO.2
  have hdensity₀ := ae_mono (Measure.restrict_mono hG₀sub le_rfl) hdensity
  unfold openCapacity
  refine le_iInf fun f => le_iInf fun hadm => ?_
  rw [formNormSq, closedEnergy, ENNReal.iInf_add]
  refine le_iInf fun E => ?_
  have hMf := E.property.1
  let f' := hMf.aemeasurable.mk f
  have hff' : f =ᵐ[(μ : Measure Configuration)] f' := hMf.aemeasurable.ae_eq_mk
  have hf' : Measurable f' := hMf.aemeasurable.measurable_mk
  have hE' : HasClosedEnergy μ f' E.val := by
    obtain ⟨_, hfin, v, hL, hCauchy, hlim⟩ := E.property
    refine ⟨(memLp_congr_ae hff').mp hMf, hfin, v, hL.congr ?_, hCauchy, hlim⟩
    intro n
    unfold l2DistanceSq
    have he : (fun θ => (v n).val θ - f θ) =ᵐ[(μ : Measure Configuration)]
        fun θ => (v n).val θ - f' θ := hff'.mono fun θ hθ =>
          congrArg (fun t => (v n).val θ - t) hθ
    rw [eLpNorm_congr_ae he]
  have hadm' : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f' θ := by
    filter_upwards [hadm.2, ae_restrict_of_ae (s := O) hff'] with θ hθ heq
    rwa [← heq]
  have hnorm : l2DistanceSq μ f' 0 = l2DistanceSq μ f 0 := by
    unfold l2DistanceSq
    have he : (fun θ => f' θ - (0 : Configuration → ℝ) θ) =ᵐ[(μ : Measure Configuration)]
        fun θ => f θ - (0 : Configuration → ℝ) θ := hff'.mono fun θ hθ =>
          congrArg (fun t => t - (0 : Configuration → ℝ) θ) hθ.symm
    rw [eLpNorm_congr_ae he]
  rw [← hnorm]
  exact collisionWitness_energy_lower hr (hreg r hr) hβ0 hβ1 hc hR hab hl hu hJ hG₀
    (hG₀sub.trans hGout) hK hKwin hdensity₀ hO.1 hsub hf' hE' hadm'

end

end CollisionNoncollision

end
