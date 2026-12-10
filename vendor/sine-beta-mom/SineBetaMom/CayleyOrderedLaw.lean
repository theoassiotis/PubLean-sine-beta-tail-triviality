module

public import SineBetaMom.CayleyJacobiLaw
public import SineBetaMom.CayleyPolynomial
public import SineBetaMom.FiniteLabelRestoration
import SineBetaMom.SpectralWeightTilt

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Function

namespace SineBetaMom

/-- The real coordinate model of `OV.Tuple N` in the pinned orbital-beta
compatibility package. That tuple has descending coordinates, with ties
allowed in the underlying space. -/
abbrev CayleyOrderedRow (N : ℕ) := {u : Angles N // Antitone u}

private theorem measurableSet_cayleyOrderedChamber (N : ℕ) :
    MeasurableSet {u : Angles N | Antitone u} :=
  isClosed_antitone.measurableSet

private theorem measurableSet_cayleyStrictChamber (N : ℕ) :
    MeasurableSet {u : Angles N | StrictAnti u} := by
  simp only [StrictAnti, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- Match `hpWeight` in `OV/EnsembleDensities.lean` at real `s = δ`.
The source writes the Vandermonde as one product over index pairs. -/
theorem cayleyHuaPickrellWeight_eq_nativeExpression {N : ℕ} (β δ : ℝ) (u : Angles N) :
    cayleyHuaPickrellWeight β δ u =
      (∏ i, (1 + (u i)^2) ^ (-((δ : ℂ).re + (β * ((N : ℝ) - 1) / 2 + 1))) *
        Real.exp (2 * (δ : ℂ).im * Real.arctan (u i))) *
      (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        |u p.1 - u p.2| ^ β) := by
  unfold cayleyHuaPickrellWeight pairProduct
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product, mul_comm]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

/-- Full one-row mass before normalization on the native descending chamber.
Its base measure is the pullback of product Lebesgue by the coordinate map,
as in `OV.Ensembles.chamberVolume`. -/
noncomputable def cayleyOrderedRawLaw (β δ : ℝ) (N : ℕ) : Measure (CayleyOrderedRow N) :=
  ((volume : Measure (Angles N)).comap ((↑) : CayleyOrderedRow N → Angles N)).withDensity
    (fun u => ENNReal.ofReal (cayleyHuaPickrellWeight β δ u.val))

/-- The source's normalization by the total mass of the restricted density. -/
noncomputable def cayleyOrderedLaw (β δ : ℝ) (N : ℕ) : Measure (CayleyOrderedRow N) :=
  (cayleyOrderedRawLaw β δ N univ)⁻¹ • cayleyOrderedRawLaw β δ N

/-- The ambient form of the source's unnormalized ordered law. -/
private noncomputable def cayleyOrderedRawAmbient (β δ : ℝ) (N : ℕ) : Measure (Angles N) :=
  (volume.restrict {u : Angles N | Antitone u}).withDensity
    (fun u => ENNReal.ofReal (cayleyHuaPickrellWeight β δ u))

private theorem map_cayleyOrderedRawLaw_eq_ambient {β δ : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    (cayleyOrderedRawLaw β δ N).map (Subtype.val : CayleyOrderedRow N → Angles N) =
      cayleyOrderedRawAmbient β δ N := by
  let D : Set (Angles N) := {u : Angles N | Antitone u}
  let V := (volume : Measure (Angles N)).comap (Subtype.val : D → Angles N)
  let w (u : Angles N) := ENNReal.ofReal (cayleyHuaPickrellWeight β δ u)
  have hw : Measurable w := (measurable_cayleyHuaPickrellWeight hβ δ).ennreal_ofReal
  have hV : V.map (Subtype.val : D → Angles N) = volume.restrict D :=
    map_comap_subtype_coe (measurableSet_cayleyOrderedChamber N) _
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ u, f u ∂(V.withDensity (w ∘ Subtype.val)).map Subtype.val) =
    (∫⁻ u, f u ∂(volume.restrict D).withDensity w)
  rw [lintegral_map hf measurable_subtype_coe]
  change (∫⁻ u, (f ∘ Subtype.val) u ∂V.withDensity (w ∘ Subtype.val)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp measurable_subtype_coe)
      (hf.comp measurable_subtype_coe),
    lintegral_withDensity_eq_lintegral_mul _ hw hf, ← hV]
  exact (lintegral_map (hw.mul hf) measurable_subtype_coe).symm

theorem cayleyHuaPickrellLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (N : ℕ) : IsProbabilityMeasure (cayleyHuaPickrellLaw β δ N) := by
  have hM := measurePreserving_principalCayleyAngles hβ hδ N
  exact (Measure.isProbabilityMeasure_map_iff hM.measurable.aemeasurable).1
    (hM.map_eq.symm ▸ jacobiLaw_isProbabilityMeasure hβ hδ N)

private theorem cayleyHuaPickrellZ_pos {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    0 < cayleyHuaPickrellZ β δ N := by
  let : IsProbabilityMeasure (cayleyHuaPickrellLaw β δ N) :=
    cayleyHuaPickrellLaw_isProbabilityMeasure hβ hδ N
  by_contra! h
  have hD : (fun u : Angles N => ENNReal.ofReal
      (cayleyHuaPickrellWeight β δ u / cayleyHuaPickrellZ β δ N)) = 0 := by
    funext u
    exact ENNReal.ofReal_eq_zero.mpr
      (div_nonpos_of_nonneg_of_nonpos (cayleyHuaPickrellWeight_nonneg β δ u) h)
  have hZ : cayleyHuaPickrellLaw β δ N = 0 := by
    unfold cayleyHuaPickrellLaw
    rw [hD]
    simp
  have hMass := measure_univ (μ := cayleyHuaPickrellLaw β δ N)
  simp [hZ] at hMass

private theorem cayleyHuaPickrellWeight_comp_perm {N : ℕ} (β δ : ℝ)
    (σ : Equiv.Perm (Fin N)) (u : Angles N) :
    cayleyHuaPickrellWeight β δ (u ∘ σ) = cayleyHuaPickrellWeight β δ u := by
  unfold cayleyHuaPickrellWeight
  simp only [Function.comp_apply]
  rw [pairProduct_perm σ (fun i j => |u i - u j| ^ β)
    (fun i j => by rw [abs_sub_comm])]
  congr 1
  exact Equiv.prod_comp σ (fun j => (1 + (u j)^2) ^ (-(δ + β * ((N : ℝ) - 1) / 2 + 1)))

theorem measurePreserving_permuteCayleyHuaPickrellLaw {β : ℝ} (hβ : 0 ≤ β)
    (δ : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun u : Angles N => u ∘ σ)
      (cayleyHuaPickrellLaw β δ N) (cayleyHuaPickrellLaw β δ N) := by
  let ρ (u : Angles N) := ENNReal.ofReal (cayleyHuaPickrellWeight β δ u / cayleyHuaPickrellZ β δ N)
  have hρ : Measurable ρ := ((measurable_cayleyHuaPickrellWeight hβ δ).div_const _).ennreal_ofReal
  have h : MeasurePreserving (fun u : Angles N => u ∘ σ) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm using 1
    funext u i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  refine ⟨h.measurable, ?_⟩
  change ((volume.withDensity ρ).map (fun u : Angles N => u ∘ σ)) = volume.withDensity ρ
  ext S hS
  rw [Measure.map_apply h.measurable hS, withDensity_apply _ (h.measurable hS),
    withDensity_apply _ hS]
  have he := h.setLIntegral_comp_preimage hS hρ
  simpa only [Function.comp_apply, ρ, cayleyHuaPickrellWeight_comp_perm] using he

private theorem ae_cayleyHuaPickrellLaw_distinct {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (N : ℕ) :
    ∀ᵐ u ∂cayleyHuaPickrellLaw β δ N, Function.Injective u := by
  have h := (measurePreserving_principalCayleyAngles hβ hδ N).quasiMeasurePreserving.ae
    ((jacobiLaw_ac β δ N).ae_le (ae_anglesVolume_distinct N))
  exact h.mono fun _ hU _ _ he => hU (congrArg (fun x => principalAngle (cayleyAngle x)) he)

/-- Sort a real row in descending order. -/
noncomputable def sortCayleyDescending {N : ℕ} (u : Angles N) : Angles N :=
  fun i => -sortAngles (fun j => -u j) i

theorem antitone_sortCayleyDescending {N : ℕ} (u : Angles N) :
    Antitone (sortCayleyDescending u) := by
  intro i j hij
  exact neg_le_neg (monotone_sortAngles (fun k => -u k) hij)

theorem sortCayleyDescending_eq_of_antitone {N : ℕ} {u : Angles N} (hu : Antitone u) :
    sortCayleyDescending u = u := by
  unfold sortCayleyDescending
  rw [sortAngles_eq_of_monotone (fun _ _ hij => neg_le_neg (hu hij))]
  funext i
  exact neg_neg _

theorem sortCayleyDescending_comp_perm {N : ℕ} (u : Angles N) (σ : Equiv.Perm (Fin N)) :
    sortCayleyDescending (u ∘ σ) = sortCayleyDescending u := by
  change (fun i => -sortAngles ((fun j => -u j) ∘ σ) i) =
    (fun i => -sortAngles (fun j => -u j) i)
  rw [sortAngles_comp_perm]

theorem exists_sortCayleyDescending_comp_perm {N : ℕ} (u : Angles N) :
    ∃ σ : Equiv.Perm (Fin N), sortCayleyDescending u = u ∘ σ := by
  obtain ⟨σ, hσ⟩ := exists_sortAngles_comp_perm (fun j => -u j)
  refine ⟨σ, ?_⟩
  unfold sortCayleyDescending
  rw [hσ]
  funext i
  exact neg_neg _

theorem measurable_sortCayleyDescending (N : ℕ) :
    Measurable (sortCayleyDescending (N := N)) := by
  have h : Measurable (fun (u : Angles N) i => -u i) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).neg
  exact h.comp ((measurable_sortAngles N).comp h)

private theorem cayleyPermutedChambers_disjoint (N : ℕ) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin N) =>
      (fun u : Angles N => u ∘ σ) ⁻¹' {u | StrictAnti u}) := by
  intro σ τ hne
  change Disjoint ((fun u : Angles N => u ∘ σ) ⁻¹' {u | StrictAnti u})
    ((fun u : Angles N => u ∘ τ) ⁻¹' {u | StrictAnti u})
  rw [Set.disjoint_left]
  intro u hσ hτ
  have hσ' : StrictAnti (u ∘ σ) := hσ
  have hτ' : StrictAnti (u ∘ τ) := hτ
  have hSσ := (sortCayleyDescending_eq_of_antitone hσ'.antitone).symm.trans
    (sortCayleyDescending_comp_perm u σ)
  have hSτ := (sortCayleyDescending_eq_of_antitone hτ'.antitone).symm.trans
    (sortCayleyDescending_comp_perm u τ)
  have hinj : Function.Injective u := by
    intro i j hi
    apply σ.symm.injective
    apply hσ'.injective
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  exact hne (Equiv.ext fun i => hinj (congrFun (hSσ.trans hSτ.symm) i))

/-- Factorial mass of a single chamber for invariant functions. The walls
have zero mass under the full labelled law. -/
theorem lintegral_cayleyHuaPickrellLaw_eq_chamber {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {N : ℕ} {f : Angles N → ℝ≥0∞} (hf : Measurable f)
    (hInv : ∀ (σ : Equiv.Perm (Fin N)) u, f (u ∘ σ) = f u) :
    (∫⁻ u, f u ∂cayleyHuaPickrellLaw β δ N) =
      (N.factorial : ℝ≥0∞) *
        ∫⁻ u in {u : Angles N | Antitone u}, f u ∂cayleyHuaPickrellLaw β δ N := by
  let μ := cayleyHuaPickrellLaw β δ N
  let C : Set (Angles N) := {u | StrictAnti u}
  let U (σ : Equiv.Perm (Fin N)) := (fun u : Angles N => u ∘ σ) ⁻¹' C
  have hC := measurableSet_cayleyStrictChamber N
  have hMP (σ : Equiv.Perm (Fin N)) := measurePreserving_permuteCayleyHuaPickrellLaw hβ δ σ
  have hU (σ : Equiv.Perm (Fin N)) : MeasurableSet (U σ) := (hMP σ).measurable hC
  have hAe : (⋃ σ, U σ) =ᵐ[μ] (Set.univ : Set (Angles N)) := by
    filter_upwards [ae_cayleyHuaPickrellLaw_distinct hβ hδ N] with u hu
    obtain ⟨σ, hσ⟩ := exists_sortCayleyDescending_comp_perm u
    have hA : Antitone (u ∘ σ) := hσ ▸ antitone_sortCayleyDescending u
    have hm : u ∈ ⋃ σ, U σ := mem_iUnion.mpr ⟨σ, hA.strictAnti_of_injective (hu.comp σ.injective)⟩
    exact propext (iff_of_true hm (mem_univ u))
  have hEq : C =ᵐ[μ] {u : Angles N | Antitone u} := by
    filter_upwards [ae_cayleyHuaPickrellLaw_distinct hβ hδ N] with u hu
    exact propext ⟨fun h => h.antitone, fun h => h.strictAnti_of_injective hu⟩
  have hTerm (σ : Equiv.Perm (Fin N)) : (∫⁻ u in U σ, f u ∂μ) = ∫⁻ u in C, f u ∂μ := by
    calc
      _ = ∫⁻ u in U σ, f (u ∘ σ) ∂μ := by simp_rw [hInv]
      _ = _ := (hMP σ).setLIntegral_comp_preimage hC hf
  change (∫⁻ u, f u ∂μ) = (N.factorial : ℝ≥0∞) * ∫⁻ u in _, f u ∂μ
  rw [← Measure.restrict_congr_set hEq]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_congr_set hAe]
  rw [lintegral_iUnion hU (cayleyPermutedChambers_disjoint N)]
  simp_rw [hTerm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

theorem map_sortCayleyDescending_eq_factorial_smul_restrict {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (N : ℕ) :
    (cayleyHuaPickrellLaw β δ N).map sortCayleyDescending =
      (N.factorial : ℝ≥0∞) •
        (cayleyHuaPickrellLaw β δ N).restrict {u : Angles N | Antitone u} := by
  let μ := cayleyHuaPickrellLaw β δ N
  let C : Set (Angles N) := {u | Antitone u}
  have hC := measurableSet_cayleyOrderedChamber N
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_sortCayleyDescending N), lintegral_smul_measure,
    lintegral_cayleyHuaPickrellLaw_eq_chamber hβ hδ (f := fun u => f (sortCayleyDescending u))
      (hf.comp (measurable_sortCayleyDescending N)) (fun σ u => by
        simp only [sortCayleyDescending_comp_perm])]
  change (N.factorial : ℝ≥0∞) * (∫⁻ u in C, f (sortCayleyDescending u) ∂μ) =
    (N.factorial : ℝ≥0∞) * (∫⁻ u in C, f u ∂μ)
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) hC] with u hu
  rw [sortCayleyDescending_eq_of_antitone hu]

/-- The normalized native ordered law is exactly the sorting pushforward
of the labelled Cayley law. -/
theorem map_cayleyOrderedLaw_eq_sort {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    (cayleyOrderedLaw β δ N).map (Subtype.val : CayleyOrderedRow N → Angles N) =
      (cayleyHuaPickrellLaw β δ N).map sortCayleyDescending := by
  let D : Set (Angles N) := {u | Antitone u}
  let Z := cayleyHuaPickrellZ β δ N
  let A := cayleyOrderedRawAmbient β δ N
  let μ := cayleyHuaPickrellLaw β δ N
  let c : ℝ≥0∞ := (ENNReal.ofReal Z)⁻¹
  have hZ : 0 < Z := cayleyHuaPickrellZ_pos hβ hδ N
  have hRestr : μ.restrict D = c • A := by
    unfold μ cayleyHuaPickrellLaw A cayleyOrderedRawAmbient
    rw [restrict_withDensity (measurableSet_cayleyOrderedChamber N),
      ← withDensity_smul _ (measurable_cayleyHuaPickrellWeight hβ δ).ennreal_ofReal]
    congr 1
    funext u
    rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]
    rfl
  have hMap := map_sortCayleyDescending_eq_factorial_smul_restrict hβ hδ N
  change μ.map sortCayleyDescending = (N.factorial : ℝ≥0∞) • μ.restrict D at hMap
  rw [hRestr, smul_smul] at hMap
  let : IsProbabilityMeasure μ := cayleyHuaPickrellLaw_isProbabilityMeasure hβ hδ N
  let : IsProbabilityMeasure (μ.map sortCayleyDescending) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortCayleyDescending N).aemeasurable).2
      inferInstance
  have hMass : (N.factorial : ℝ≥0∞) * c * A univ = 1 := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← hMap, measure_univ]
  have hRaw : (cayleyOrderedRawLaw β δ N).map (Subtype.val : CayleyOrderedRow N → Angles N) = A :=
    map_cayleyOrderedRawLaw_eq_ambient hβ N
  have hMassRaw : cayleyOrderedRawLaw β δ N univ = A univ := by
    rw [← hRaw, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  rw [cayleyOrderedLaw, Measure.map_smul _ measurable_subtype_coe.aemeasurable, hRaw, hMassRaw,
    hMap, ENNReal.eq_inv_of_mul_eq_one_left hMass]

theorem cayleyOrderedLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    IsProbabilityMeasure (cayleyOrderedLaw β δ N) := by
  let : IsProbabilityMeasure (cayleyHuaPickrellLaw β δ N) :=
    cayleyHuaPickrellLaw_isProbabilityMeasure hβ hδ N
  apply (Measure.isProbabilityMeasure_map_iff
    (measurable_subtype_coe : Measurable (Subtype.val : CayleyOrderedRow N → Angles N)).aemeasurable).mp
  rw [map_cayleyOrderedLaw_eq_sort hβ hδ N]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_sortCayleyDescending N).aemeasurable).mpr inferInstance

/-- The literal native row density has positive finite mass throughout the
real-tilt range used by the circular Jacobi law. -/
theorem cayleyOrderedRawLaw_mass {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    0 < cayleyOrderedRawLaw β δ N univ ∧ cayleyOrderedRawLaw β δ N univ < ∞ := by
  let : IsProbabilityMeasure (cayleyOrderedLaw β δ N) := cayleyOrderedLaw_isProbabilityMeasure hβ hδ N
  have hMass := measure_univ (μ := cayleyOrderedLaw β δ N)
  rw [cayleyOrderedLaw, Measure.smul_apply, smul_eq_mul] at hMass
  constructor
  · exact pos_iff_ne_zero.mpr fun hz => by simp [hz] at hMass
  · exact lt_top_iff_ne_top.mpr fun ht => by simp [ht] at hMass

/-- Label an ordered row using an independent uniform permutation. -/
noncomputable def restoreCayleyLabels (N : ℕ) (u : CayleyOrderedRow N × AngleLabelChoice N) :
    Angles N :=
  restoreAngleLabels N (sortAngles u.1.val, u.2)

private theorem measurePreserving_sortCayleyOrderedRow {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    MeasurePreserving (sortAngles ∘ (Subtype.val : CayleyOrderedRow N → Angles N))
      (cayleyOrderedLaw β δ N) ((cayleyHuaPickrellLaw β δ N).map sortAngles) := by
  refine ⟨(measurable_sortAngles N).comp measurable_subtype_coe, ?_⟩
  rw [← Measure.map_map (measurable_sortAngles N) measurable_subtype_coe,
    map_cayleyOrderedLaw_eq_sort hβ hδ N,
    Measure.map_map (measurable_sortAngles N) (measurable_sortCayleyDescending N)]
  congr 1
  funext u
  obtain ⟨σ, hσ⟩ := exists_sortCayleyDescending_comp_perm u
  rw [Function.comp_apply, hσ, sortAngles_comp_perm]

theorem measurePreserving_restoreCayleyLabels {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    MeasurePreserving (restoreCayleyLabels N)
      ((cayleyOrderedLaw β δ N).prod (angleLabelLaw N)) (cayleyHuaPickrellLaw β δ N) := by
  let : IsProbabilityMeasure (cayleyOrderedLaw β δ N) :=
    cayleyOrderedLaw_isProbabilityMeasure hβ hδ N
  let : IsProbabilityMeasure (cayleyHuaPickrellLaw β δ N) :=
    cayleyHuaPickrellLaw_isProbabilityMeasure hβ hδ N
  exact measurePreserving_relabel_of_sortedLaw (measurePreserving_sortCayleyOrderedRow hβ hδ N)
    (measurePreserving_permuteCayleyHuaPickrellLaw hβ δ)

/-- The ordered row gives the finite circular Jacobi law after independent
relabeling and the Cayley map into the radian chart. -/
theorem measurePreserving_orderedCayleyToJacobi {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    MeasurePreserving
      (fun p : CayleyOrderedRow N × AngleLabelChoice N => fun j =>
        principalAngle (cayleyAngle (restoreCayleyLabels N p j)))
      ((cayleyOrderedLaw β δ N).prod (angleLabelLaw N)) (jacobiLaw β δ N) :=
  (measurePreserving_principalCayleyAngles hβ hδ N).comp
    (measurePreserving_restoreCayleyLabels hβ hδ N)

/-- One independent sequence of permutation choices restores the Jacobi
marginal at each rank of an arbitrary ordered row array. -/
theorem measurePreserving_orderedCayleyToJacobiAtRank {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {N : ℕ} {row : Ω → CayleyOrderedRow N}
    (hRow : MeasurePreserving row ν (cayleyOrderedLaw β δ N)) :
    MeasurePreserving
      (fun p : Ω × ((n : ℕ) → AngleLabelChoice n) => fun j =>
        principalAngle (cayleyAngle (restoreCayleyLabels N (row p.1, p.2 N) j)))
      (ν.prod angleLabelSequenceLaw) (jacobiLaw β δ N) := by
  let : IsProbabilityMeasure (cayleyHuaPickrellLaw β δ N) :=
    cayleyHuaPickrellLaw_isProbabilityMeasure hβ hδ N
  have hSort := (measurePreserving_sortCayleyOrderedRow hβ hδ N).comp hRow
  exact (measurePreserving_principalCayleyAngles hβ hδ N).comp
    (measurePreserving_relabelAtRank_of_sortedLaw hSort
      (measurePreserving_permuteCayleyHuaPickrellLaw hβ δ))

theorem exists_restoreCayleyLabels_perm {N : ℕ} (p : CayleyOrderedRow N × AngleLabelChoice N) :
    ∃ σ : Equiv.Perm (Fin N), restoreCayleyLabels N p = p.1.val ∘ σ := by
  obtain ⟨τ, hτ⟩ := exists_sortAngles_comp_perm p.1.val
  refine ⟨(angleLabelPermutation N p.2).trans τ, ?_⟩
  unfold restoreCayleyLabels restoreAngleLabels
  change sortAngles p.1.val ∘ angleLabelPermutation N p.2 = _
  rw [hτ]
  rfl

/-- Label restoration preserves the exact characteristic polynomial of the
normalized real row. -/
theorem cayleyScaledCharacteristic_restoreCayleyLabels {N : ℕ}
    (p : CayleyOrderedRow N × AngleLabelChoice N) (z : ℂ) :
    cayleyScaledCharacteristic (restoreCayleyLabels N p) z =
      cayleyScaledCharacteristic p.1.val z := by
  obtain ⟨σ, hσ⟩ := exists_restoreCayleyLabels_perm p
  rw [hσ]
  exact Equiv.prod_comp σ (fun j => 1 - z * ((p.1.val j : ℂ) / (N : ℂ)))

/-- Relabeling preserves the unlabelled point tests, including multiplicities. -/
theorem sum_restoreCayleyLabels {N : ℕ} {M : Type*} [AddCommMonoid M]
    (p : CayleyOrderedRow N × AngleLabelChoice N) (f : ℝ → M) :
    (∑ j, f (restoreCayleyLabels N p j)) = ∑ j, f (p.1.val j) := by
  obtain ⟨σ, hσ⟩ := exists_restoreCayleyLabels_perm p
  rw [hσ]
  exact Equiv.sum_comp σ (fun j => f (p.1.val j))

end SineBetaMom

end
