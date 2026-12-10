module

public import CollisionNoncollision.CanonicalWindowBridge
public import CollisionNoncollision.DLRLabelledWeight
public import CollisionNoncollision.SectorClosability
public import CollisionNoncollision.SineSubcriticalReduction

/-! The canonical Gibbs and rigidity inputs give the actual labelled
open-window densities in Assumption 1.3, with one factorial normalization. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped ENNReal NNReal Topology

noncomputable section

private def canonicalClosedWindow (r : ℝ) (hr : 0 < r) : Window where
  carrier := Icc (-r) r
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc _ _
  volume_pos := by
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_pos.mpr
    linarith

private def dlrTupleWeight (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    (N : Configuration → ℕ) {n : ℕ} (x : Configuration × Tuple n) : ℝ≥0∞ :=
  (exteriorPartition β Λ refs N x.1)⁻¹ * ((volume Λ.carrier)⁻¹ ^ n) *
    exteriorWeight β Λ refs N x.1 (Configuration.ofTuple x.2)

private def dlrTupleDensity (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    (N : Configuration → ℕ) (n : ℕ) : Density n := fun x =>
  if N x.1 = n then (dlrTupleWeight β Λ refs N x).toNNReal else 0

private def dlrTupleFactor (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    (N : Configuration → ℕ) {n : ℕ} (x : Configuration × Tuple n) : ℝ :=
  (exteriorPartition β Λ refs N x.1).toReal⁻¹ * ((volume Λ.carrier).toReal⁻¹ ^ n) *
    Real.exp (-β * (exteriorPotential Λ refs N x.1 (Configuration.ofTuple x.2)).toReal)

private theorem measurable_dlrTupleDensity (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (n : ℕ) :
    Measurable (dlrTupleDensity β Λ refs N n) := by
  have hZ := (measurable_exteriorPartition β Λ refs hN).comp
    (measurable_fst : Measurable (Prod.fst : Configuration × Tuple n → Configuration))
  have hw := (measurable_exteriorWeight β Λ refs hN).comp
    (measurable_fst.prodMk ((Configuration.measurable_ofTuple n).comp measurable_snd))
  apply Measurable.ite (measurableSet_eq_fun (hN.comp measurable_fst) measurable_const) _ measurable_const
  exact ENNReal.measurable_toNNReal.comp (((continuous_inv.measurable.comp hZ).mul measurable_const).mul hw)

private theorem measurable_dlrTupleFactor (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (n : ℕ) :
    Measurable (dlrTupleFactor β Λ refs N (n := n)) := by
  have hZ := (measurable_exteriorPartition β Λ refs hN).comp
    (measurable_fst : Measurable (Prod.fst : Configuration × Tuple n → Configuration))
  have hV := (measurable_exteriorPotential Λ refs hN).comp
    (measurable_fst.prodMk ((Configuration.measurable_ofTuple n).comp measurable_snd))
  exact ((hZ.ennreal_toReal.inv.mul measurable_const).mul
    (Real.measurable_exp.comp (hV.ereal_toReal.const_mul (-β))))

private theorem dlrTupleWeight_ne_top {β : ℝ} {Λ : Window} {refs : ℕ → Configuration}
    {N : Configuration → ℕ} {n : ℕ} {η : Configuration}
    (hZ : 0 < exteriorPartition β Λ refs N η) (x : Tuple n) :
    dlrTupleWeight β Λ refs N (η, x) ≠ ⊤ := by
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ.ne')
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr Λ.volume_pos.ne')))
  unfold exteriorWeight gibbsWeight
  split <;> simp

private theorem dlrTupleDensity_real_eq {β : ℝ} (hβ : 0 < β) (Λ : Window)
    (refs : ℕ → Configuration) (N : Configuration → ℕ) {n : ℕ} {η : Configuration}
    (he : N η = n) {x : Tuple n} (hx : ∀ i, x i ∈ Λ.carrier) :
    (dlrTupleDensity β Λ refs N n (η, x) : ℝ) =
      labelledVandermonde β x * dlrTupleFactor β Λ refs N (η, x) := by
  simp only [dlrTupleDensity, he, ite_true, ENNReal.coe_toNNReal_eq_toReal, dlrTupleWeight,
    dlrTupleFactor, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    exteriorWeight_ofTuple_toReal_eq hβ Λ refs N η x hx]
  ring

private theorem dlrTupleFactor_pos {β : ℝ} (Λ : Window) (refs : ℕ → Configuration)
    (N : Configuration → ℕ) {n : ℕ} {η : Configuration}
    (hZ : 0 < exteriorPartition β Λ refs N η ∧ exteriorPartition β Λ refs N η < ⊤)
    (x : Tuple n) : 0 < dlrTupleFactor β Λ refs N (η, x) := by
  have hPos := ENNReal.toReal_pos hZ.1.ne' hZ.2.ne
  have hVol := ENNReal.toReal_pos Λ.volume_pos.ne' Λ.bounded.measure_lt_top.ne
  exact mul_pos (mul_pos (inv_pos.mpr hPos) (pow_pos (inv_pos.mpr hVol) _)) (Real.exp_pos _)

private theorem continuousOn_dlrTupleFactor (β : ℝ) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (refs : ℕ → Configuration) (N : Configuration → ℕ) {n : ℕ} {η : Configuration}
    (he : N η = n) (href : refs (N η) ∈ Configuration.fibre Λ.carrier (N η))
    (hη : η ∈ exteriorUniformSet Λ refs N) :
    ContinuousOn (fun x => dlrTupleFactor β Λ refs N (η, x))
      (univ.pi (fun _ : Fin n => Λ.carrier)) := by
  subst n
  let S := univ.pi (fun _ : Fin (N η) => Λ.carrier)
  let lift : S → (Fin (N η) → Λ.carrier) := fun x i => ⟨x.val i, x.property i trivial⟩
  have hLift : Continuous lift := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have hPotential := (exteriorPotential_uniform_of_mem Λ hΛ refs N η href hη).2.2
  have hComp := (hPotential.comp (Configuration.continuous_fibreTuple Λ.carrier (N η))).comp hLift
  have hReal : Continuous (fun x : S =>
      (exteriorPotential Λ refs N η (Configuration.ofTuple x.val)).toReal) := by
    simpa only [Function.comp_def, Configuration.fibreTuple, lift] using hComp
  apply continuousOn_iff_continuous_domRestrict.mpr
  let C := (exteriorPartition β Λ refs N η).toReal⁻¹ * ((volume Λ.carrier).toReal⁻¹ ^ (N η))
  change Continuous (fun x : S => C *
    Real.exp (-β * (exteriorPotential Λ refs N η (Configuration.ofTuple x.val)).toReal))
  exact (Real.continuous_exp.comp (hReal.const_mul (-β))).const_mul C

private theorem continuous_labelledVandermonde {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Continuous (labelledVandermonde β (n := n)) := by
  have he : labelledVandermonde β (n := n) = fun x =>
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), |x i - x j| ^ β :=
    funext (labelledVandermonde_eq_prod β)
  rw [he]
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (Real.continuous_rpow_const hβ).comp (((continuous_apply i).sub (continuous_apply j)).abs)

private theorem symmetric_dlrTupleDensity (β : ℝ) (Λ : Window) (refs : ℕ → Configuration)
    (N : Configuration → ℕ) (n : ℕ) (η : Configuration) :
    Symmetric (fun x => dlrTupleDensity β Λ refs N n (η, x)) := by
  intro σ x
  simp only [dlrTupleDensity, dlrTupleWeight, ofTuple_comp_equiv]

private theorem ae_insideSector_of_mapped_density (r : ℝ) (n : ℕ) (w : Tuple n → ℝ≥0∞) :
    ∀ᵐ θ ∂(((windowVolume r n).withDensity w).map Configuration.ofTuple), θ ∈ insideSector r n := by
  have hs : MeasurableSet (windowTuples r n) := MeasurableSet.univ_pi fun _ => measurableSet_window r
  have ha : ∀ᵐ x ∂(windowVolume r n).withDensity w, x ∈ windowTuples r n :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hs)
  exact (ae_map_iff (Configuration.measurable_ofTuple n).aemeasurable
    (Configuration.measurableSet_fibre (measurableSet_window r) n)).mpr
    (ha.mono fun x hx => ofTuple_mem_fibre x (fun i => hx i trivial))

private theorem insideSector_index_eq {r : ℝ} {n m : ℕ} {θ : Configuration}
    (hn : θ ∈ insideSector r n) (hm : θ ∈ insideSector r m) : n = m := by
  exact_mod_cast hn.2.symm.trans hm.2

/-- The labelled probability densities of the actual conditional law,
simultaneously on all windows and sectors. -/
structure CanonicalLabelledDensities (μ : Law) (β : ℝ) where
  density : SectorDensities
  sector : ∀ (r : ℝ), 0 < r → ∀ n : ℕ, Measurable (density r n) ∧
    ∀ᵐ η ∂exteriorLaw μ r,
      Symmetric (fun x => density r n (η, x)) ∧
      ContinuousOn (fun x => density r n (η, x)) (univ.pi (fun _ : Fin n => Icc (-r) r)) ∧
      (insideGivenOutside μ r η).restrict (insideSector r n) =
        (((windowVolume r n).withDensity (fun x => (density r n (η, x) : ℝ≥0∞))).map
          Configuration.ofTuple)
  factor : ∀ (r : ℝ), 0 < r → ∀ n : ℕ, ∃ H : Configuration × Tuple n → ℝ, Measurable H ∧
    ∀ᵐ η ∂exteriorLaw μ r,
      (∀ᵐ ξ ∂(insideGivenOutside μ r η), ξ ∈ insideSector r n) →
      ContinuousOn (fun x => H (η, x)) (univ.pi (fun _ : Fin n => Icc (-r) r)) ∧
      (∀ x ∈ univ.pi (fun _ : Fin n => Icc (-r) r), 0 < H (η, x)) ∧
      ∀ x ∈ univ.pi (fun _ : Fin n => Icc (-r) r),
        (density r n (η, x) : ℝ) = labelledVandermonde β x * H (η, x)

theorem nonempty_canonicalLabelledDensities {μ : Law} {β : ℝ}
    (hDLR : CanonicalDLR β μ) (hI : UnitIntensity μ) (hR : NumberRigid μ) :
    Nonempty (CanonicalLabelledDensities μ β) := by
  classical
  let Λ (r : ℝ) (hr : 0 < r) := canonicalClosedWindow r hr
  have hC (r : ℝ) (hr : 0 < r) := hDLR.exists_exteriorGibbsKernel hR (Λ r hr)
  choose N hN refs href hCount hJoint _ using hC
  let q : SectorDensities := fun r n => if hr : 0 < r then
      dlrTupleDensity β (Λ r hr) (refs r hr) (N r hr) n else 0
  have hq (r : ℝ) (hr : 0 < r) (n : ℕ) : q r n =
      dlrTupleDensity β (Λ r hr) (refs r hr) (N r hr) n := dite_eq_left hr
  have hdata (r : ℝ) (hr : 0 < r) :
      ∀ᵐ η ∂exteriorLaw μ r,
        η ∈ exteriorUniformSet (Λ r hr) (refs r hr) (N r hr) ∧
        0 < exteriorPartition β (Λ r hr) (refs r hr) (N r hr) η ∧
        exteriorPartition β (Λ r hr) (refs r hr) (N r hr) η < ⊤ ∧
        insideGivenOutside μ r η =
          (((windowVolume r (N r hr η)).withDensity
            (fun x => (q r (N r hr η) (η, x) : ℝ≥0∞))).map Configuration.ofTuple) := by
    have hsplit : splitLaw μ r = exteriorInteriorLaw μ (Λ r hr) :=
      splitLaw_eq_closedWindow_of_unitIntensity hI r
    have hext : exteriorLaw μ r = exteriorMarginal μ (Λ r hr) := by
      rw [← fst_splitLaw, hsplit, Measure.fst, exteriorInteriorLaw, exteriorMarginal,
        Measure.map_map measurable_fst ((Configuration.measurable_restrict (Λ r hr).measurable.compl).prodMk
          (Configuration.measurable_restrict (Λ r hr).measurable))]
      rfl
    have hK := ae_eq_insideGivenOutside (exteriorGibbsKernel β (Λ r hr) (refs r hr) (hN r hr))
      (by rw [hsplit, hext]; exact hJoint r hr)
    have hU := hDLR.ae_mem_exteriorUniformSet (Λ r hr) isCompact_Icc
      (fun j => (href r hr j).1) (hN r hr) (hCount r hr)
    rw [← hext] at hU
    filter_upwards [hK, hU] with η hκ hη
    have hZ := exteriorPartition_pos_lt_top_of_mem hDLR.1 (Λ r hr) isCompact_Icc
      (refs r hr) (hN r hr) η (href r hr (N r hr η)).1 hη
    refine ⟨hη, hZ.1, hZ.2, ?_⟩
    rw [← hκ, exteriorGibbsKernel_eq_dlrLabelledWeight _ _ _ _ _ hZ,
      windowVolume_eq_closedWindow, dlrLabelledVolume]
    congr 2
    funext x
    rw [hq r hr, dlrTupleDensity, ite_eq_left rfl,
      ENNReal.coe_toNNReal (dlrTupleWeight_ne_top hZ.1 x)]
    rfl
  refine ⟨⟨q, ?_, ?_⟩⟩
  · intro r hr n
    refine ⟨hq r hr n ▸ measurable_dlrTupleDensity β (Λ r hr) (refs r hr) (hN r hr) n, ?_⟩
    filter_upwards [hdata r hr] with η hη
    obtain ⟨hUniform, hZpos, hZtop, hK⟩ := hη
    have hmem := ae_insideSector_of_mapped_density r (N r hr η)
      (fun x => (q r (N r hr η) (η, x) : ℝ≥0∞))
    rw [← hK] at hmem
    refine ⟨hq r hr n ▸ symmetric_dlrTupleDensity β (Λ r hr) (refs r hr) (N r hr) n η, ?_, ?_⟩
    · rw [hq r hr n]
      by_cases he : N r hr η = n
      · have hc := continuousOn_dlrTupleFactor β (Λ r hr) isCompact_Icc (refs r hr) (N r hr)
          he (href r hr (N r hr η)).1 hUniform
        have hp : ContinuousOn (fun x : Tuple n => labelledVandermonde β x *
            dlrTupleFactor β (Λ r hr) (refs r hr) (N r hr) (η, x))
            (univ.pi (fun _ : Fin n => Icc (-r) r)) :=
          (continuous_labelledVandermonde hDLR.1.le n).continuousOn.mul hc
        apply (continuous_real_toNNReal.comp_continuousOn hp).congr
        intro x hx
        change dlrTupleDensity β (Λ r hr) (refs r hr) (N r hr) n (η, x) =
          (labelledVandermonde β x * dlrTupleFactor β (Λ r hr) (refs r hr) (N r hr) (η, x)).toNNReal
        rw [← dlrTupleDensity_real_eq hDLR.1 (Λ r hr) (refs r hr) (N r hr) he
          (fun i => hx i trivial), Real.toNNReal_coe]
      · simpa only [dlrTupleDensity, he, ite_false] using
          (continuousOn_const (c := (0 : ℝ≥0)) : ContinuousOn _ (univ.pi fun _ : Fin n => Icc (-r) r))
    · by_cases he : N r hr η = n
      · subst n
        rw [Measure.restrict_eq_self_of_ae_mem hmem, hK]
      · have hn : ∀ᵐ ξ ∂insideGivenOutside μ r η, ξ ∉ insideSector r n :=
          hmem.mono fun ξ hx hn => he (insideSector_index_eq hx hn)
        have hnull : (insideGivenOutside μ r η) (insideSector r n) = 0 := by
          simpa using (ae_iff.mp hn)
        rw [Measure.restrict_eq_zero.mpr hnull, hq r hr n]
        simp [dlrTupleDensity, he]
  · intro r hr n
    refine ⟨dlrTupleFactor β (Λ r hr) (refs r hr) (N r hr),
      measurable_dlrTupleFactor β (Λ r hr) (refs r hr) (hN r hr) n, ?_⟩
    filter_upwards [hdata r hr] with η hη hsector
    obtain ⟨hUniform, hZpos, hZtop, hK⟩ := hη
    have hmem := ae_insideSector_of_mapped_density r (N r hr η)
      (fun x => (q r (N r hr η) (η, x) : ℝ≥0∞))
    rw [← hK] at hmem
    let : IsMarkovKernel (insideGivenOutside μ r) := by unfold insideGivenOutside; infer_instance
    obtain ⟨ξ, hξN, hξn⟩ := (hmem.and hsector).exists
    have he := insideSector_index_eq hξN hξn
    refine ⟨continuousOn_dlrTupleFactor β _ isCompact_Icc _ _ he
      (href r hr (N r hr η)).1 hUniform, fun x _ => dlrTupleFactor_pos _ _ _ ⟨hZpos, hZtop⟩ x, ?_⟩
    intro x hx
    rw [hq r hr n]
    exact dlrTupleDensity_real_eq hDLR.1 _ _ _ he (fun i => hx i trivial)

theorem CanonicalLabelledDensities.sectorRegularity {μ : Law} {β : ℝ}
    (D : CanonicalLabelledDensities μ β) :
    SectorRegularity μ (fun r n x => (n.factorial : ℝ≥0) * D.density r n x) := by
  intro r hr n
  exact isSectorDensity_factorial_of_canonical (D.sector r hr n).1 (D.sector r hr n).2

theorem closable_of_canonicalDLR {μ : Law} {β : ℝ} (hDLR : CanonicalDLR β μ)
    (hI : UnitIntensity μ) (hR : NumberRigid μ) : Closable μ := by
  obtain ⟨D⟩ := nonempty_canonicalLabelledDensities hDLR hI hR
  exact closable_of_sectorRegularity D.sectorRegularity

theorem assumption13_of_canonicalDLR {μ : Law} {β : ℝ} (hDLR : CanonicalDLR β μ)
    (hI : UnitIntensity μ) (hR : NumberRigid μ) (hβ : β < 1) : Assumption13 μ := by
  obtain ⟨D⟩ := nonempty_canonicalLabelledDensities hDLR hI hR
  exact assumption13_of_rigid_canonical_factors hI hR hDLR.1.le hβ
    (r := 2) (a := -1) (b := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    D.density D.sector (fun k => D.factor 2 (by norm_num) (k + 2))

end

end CollisionNoncollision

end
