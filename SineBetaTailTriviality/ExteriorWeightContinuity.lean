module

public import SineBetaTailTriviality.ExteriorDLR
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

local instance regularSectorVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The normalized labelled Lebesgue density of the canonical exterior law.
The power of the window volume converts its binomial reference to Lebesgue labels. -/
def canonicalLabelledSectorDensity (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration) (x : Fin (N ξ) → ℝ) : ℝ :=
  (exteriorPartition β Λ r N ξ).toReal⁻¹ *
    ((volume Λ.carrier).toReal⁻¹ ^ N ξ) *
      ((∏ i : Fin (N ξ), ∏ j : Fin (N ξ), if i < j then |x i - x j| ^ β else 1) *
        Real.exp (-β * (exteriorPotential Λ r N ξ (Configuration.ofTuple x)).toReal))

theorem continuous_canonicalLabelledSectorDensity {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) :
    Continuous (fun x : Fin (N ξ) → Λ.carrier =>
      canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ))) := by
  have hPotential := (exteriorPotential_uniform_of_mem Λ hΛ r N ξ hr hξ).2.2
  have hComposition := hPotential.comp (Configuration.continuous_fibreTuple Λ.carrier (N ξ))
  have hG : Continuous (fun x : Fin (N ξ) → Λ.carrier =>
      (exteriorPotential Λ r N ξ (Configuration.ofTuple (fun i => (x i : ℝ)))).toReal) := by
    simpa only [Function.comp_def, Configuration.fibreTuple] using hComposition
  unfold canonicalLabelledSectorDensity
  apply Continuous.const_mul
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    split_ifs
    · exact (Real.continuous_rpow_const hβ.le).comp
        (((continuous_subtype_val.comp (continuous_apply i)).sub
          (continuous_subtype_val.comp (continuous_apply j))).abs)
    · exact continuous_const
  · exact Real.continuous_exp.comp (hG.const_mul (-β))

theorem canonicalLabelledSectorDensity_pos_of_injective {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N)
    (x : Fin (N ξ) → Λ.carrier) (hx : Function.Injective x) :
    0 < canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ)) := by
  have hZ := exteriorPartition_pos_lt_top_of_mem hβ Λ hΛ r hN ξ hr hξ
  have hZReal : 0 < (exteriorPartition β Λ r N ξ).toReal :=
    ENNReal.toReal_pos hZ.1.ne' hZ.2.ne
  have hVolReal : 0 < (volume Λ.carrier).toReal :=
    ENNReal.toReal_pos Λ.volume_pos.ne' Λ.bounded.measure_lt_top.ne
  have hPair : 0 < ∏ i : Fin (N ξ), ∏ j : Fin (N ξ),
      if i < j then |(x i : ℝ) - (x j : ℝ)| ^ β else 1 := by
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split_ifs with hij
    · apply Real.rpow_pos_of_pos
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      intro heq
      exact hij.ne (hx (Subtype.ext heq))
    · exact zero_lt_one
  unfold canonicalLabelledSectorDensity
  exact mul_pos (mul_pos (inv_pos.mpr hZReal) (pow_pos (inv_pos.mpr hVolReal) _))
    (mul_pos hPair (Real.exp_pos _))

/-- The local lower bound used to pass zero weighted energy to zero ordinary
gradient on compact subsets of a simple ordered chamber. -/
theorem canonicalLabelledSectorDensity_compact_lower_bound {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N)
    (K : Set (Fin (N ξ) → Λ.carrier)) (hK : IsCompact K)
    (hSimple : ∀ x ∈ K, Function.Injective x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ)) := by
  by_cases hEmpty : K = ∅
  · exact ⟨1, zero_lt_one, by simp [hEmpty]⟩
  · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn (nonempty_iff_ne_empty.mpr hEmpty)
      (continuous_canonicalLabelledSectorDensity hβ Λ hΛ r N ξ hr hξ).continuousOn
    exact ⟨_, canonicalLabelledSectorDensity_pos_of_injective hβ Λ hΛ r hN ξ hr hξ x
      (hSimple x hx), hMin⟩

theorem canonicalLabelledSectorDensity_ordered_compact_lower_bound {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N)
    (K : Set (Fin (N ξ) → Λ.carrier)) (hK : IsCompact K)
    (hOrdered : ∀ x ∈ K, StrictMono x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c ≤ canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ)) :=
  canonicalLabelledSectorDensity_compact_lower_bound hβ Λ hΛ r hN ξ hr hξ K hK
    (fun x hx => (hOrdered x hx).injective)

/-- The continuity and lower bounds hold on a full set of reference exteriors,
with the same exterior-measurable count used by the conditional Gibbs kernel. -/
theorem ae_continuous_canonicalLabelledSectorDensity_of_canonicalDLR {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {N : Configuration → ℕ} (hN : Measurable N)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      N (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    ∀ᵐ ξ ∂exteriorMarginal P Λ,
      ξ ∈ exteriorUniformSet Λ r N ∧
      Continuous (fun x : Fin (N ξ) → Λ.carrier =>
        canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ))) ∧
      ∀ K : Set (Fin (N ξ) → Λ.carrier), IsCompact K →
        (∀ x ∈ K, Function.Injective x) →
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
          c ≤ canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ)) := by
  filter_upwards [hP.ae_mem_exteriorUniformSet Λ hΛ hr hN hCount] with ξ hξ
  exact ⟨hξ, continuous_canonicalLabelledSectorDensity hP.1 Λ hΛ r N ξ (hr _) hξ,
    fun K hK hSimple => canonicalLabelledSectorDensity_compact_lower_bound hP.1 Λ hΛ r hN ξ
      (hr _) hξ K hK hSimple⟩

/-- The reference count, canonical conditional law, and regular positive sector
densities are all supplied by the checked Sine-beta results. -/
theorem sineBetaLaw_exists_regular_canonical_sectors (β : ℝ) (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) :
    ∃ (N : Configuration → ℕ) (hN : Measurable N) (r : ℕ → Configuration),
      (∀ j, r j ∈ Configuration.fibre Λ.carrier j) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        N (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) ∧
      exteriorInteriorLaw (sineBetaLaw β hβ) Λ =
        (exteriorMarginal (sineBetaLaw β hβ) Λ) ⊗ₘ exteriorGibbsKernel β Λ r hN ∧
      (∀ᵐ ξ ∂exteriorMarginal (sineBetaLaw β hβ) Λ,
        Continuous (fun x : Fin (N ξ) → Λ.carrier =>
          canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ))) ∧
        ∀ K : Set (Fin (N ξ) → Λ.carrier), IsCompact K →
          (∀ x ∈ K, Function.Injective x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
            c ≤ canonicalLabelledSectorDensity β Λ r N ξ (fun i => (x i : ℝ))) := by
  obtain ⟨N, hN, r, hr, hc, hJoint, _⟩ := sineBetaLaw_exists_canonical_exteriorKernel β hβ Λ
  refine ⟨N, hN, r, (fun j => (hr j).1), hc, hJoint, ?_⟩
  filter_upwards [ae_continuous_canonicalLabelledSectorDensity_of_canonicalDLR
    (sineBetaLaw_canonicalDLR β hβ) Λ hΛ (fun j => (hr j).1) hN hc] with ξ hξ
  exact hξ.2

/-- On a simple tuple the real sector density is exactly the normalized
canonical weight, including the binomial-to-Lebesgue scalar. -/
theorem canonicalLabelledSectorDensity_eq_toReal {β : ℝ}
    (Λ : Window) (r : ℕ → Configuration) (N : Configuration → ℕ) (ξ : Configuration)
    (x : Fin (N ξ) → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x) :
    canonicalLabelledSectorDensity β Λ r N ξ x =
      ((exteriorPartition β Λ r N ξ)⁻¹ * ((volume Λ.carrier)⁻¹ ^ N ξ) *
        exteriorWeight β Λ r N ξ (Configuration.ofTuple x)).toReal := by
  have hSimple := ofTuple_simple_of_injective x hinj
  have hFin : interiorHamiltonian Λ (Configuration.ofTuple x) ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hSimple]
    exact EReal.coe_ne_top _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_inv]
  unfold canonicalLabelledSectorDensity exteriorWeight
  rw [gibbsWeight, ite_eq_right hFin, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hExp : Real.exp (-β * ((interiorHamiltonian Λ (Configuration.ofTuple x)).toReal +
      (exteriorPotential Λ r N ξ (Configuration.ofTuple x)).toReal)) =
      Real.exp (-β * (interiorHamiltonian Λ (Configuration.ofTuple x)).toReal) *
        Real.exp (-β * (exteriorPotential Λ r N ξ (Configuration.ofTuple x)).toReal) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hExp, exp_neg_interiorHamiltonian_eq_vandermonde β Λ x hx hinj]

theorem exteriorGibbsKernel_eq_labelledSectorDensity (β : ℝ) (W : BoundedRegion)
    (hW : 0 < volume W.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hZ : 0 < exteriorPartition β (W.toWindow hW) r N ξ ∧
      exteriorPartition β (W.toWindow hW) r N ξ < ⊤) :
    exteriorGibbsKernel β (W.toWindow hW) r hN ξ =
      ((labelledInteriorVolume W (N ξ)).withDensity (fun x => ENNReal.ofReal
        (canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ x))).map Configuration.ofTuple := by
  let Λ := W.toWindow hW
  let n := N ξ
  let μ := labelledInteriorVolume W n
  let g := exteriorWeight β Λ r N ξ
  let k := (exteriorPartition β Λ r N ξ)⁻¹ * ((volume W.carrier)⁻¹ ^ n)
  have hk : k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ.1.ne')
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hW.ne'))
  have hDensity : (fun x : Fin n → ℝ => ENNReal.ofReal
      (canonicalLabelledSectorDensity β Λ r N ξ x)) =ᵐ[μ] k • (g ∘ Configuration.ofTuple) := by
    filter_upwards [ae_labelledInteriorVolume_mem_injective W hW n] with x hx
    have h := canonicalLabelledSectorDensity_eq_toReal (β := β) Λ r N ξ x hx.1 hx.2
    rw [h]
    apply ENNReal.ofReal_toReal
    apply ENNReal.mul_ne_top hk
    unfold exteriorWeight gibbsWeight
    split <;> simp
  have hg : Measurable g := (measurable_exteriorWeight β Λ r hN).of_uncurry_left
  have hRaw := binomial_withDensity_eq_labelled W hW n g hg
    (g ∘ Configuration.ofTuple) 1 (by simp) (by filter_upwards [] with x; simp)
  simp only [mul_one] at hRaw
  change exteriorGibbsMeasure β Λ r N ξ = _
  unfold exteriorGibbsMeasure
  dsimp only
  rw [ite_eq_left hZ, hRaw, smul_smul, withDensity_congr_ae hDensity,
    withDensity_smul' k _ hk,
    Measure.map_smul _ (Configuration.measurable_ofTuple n).aemeasurable]

/-- Continuity in the ordinary Euclidean coordinate cube, for use with weak derivatives. -/
theorem continuousOn_canonicalLabelledSectorDensity {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) :
    ContinuousOn (canonicalLabelledSectorDensity β Λ r N ξ)
      {x : Fin (N ξ) → ℝ | ∀ i, x i ∈ Λ.carrier} := by
  let S := {x : Fin (N ξ) → ℝ | ∀ i, x i ∈ Λ.carrier}
  let lift : S → (Fin (N ξ) → Λ.carrier) := fun x i => ⟨x.val i, x.property i⟩
  have hLift : Continuous lift := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have h := (continuous_canonicalLabelledSectorDensity hβ Λ hΛ r N ξ hr hξ).comp hLift
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : S => canonicalLabelledSectorDensity β Λ r N ξ x.val)
  exact h.congr (fun x => by rfl)

theorem canonicalLabelledSectorDensity_compact_lower_bound_real {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N)
    (K : Set (Fin (N ξ) → ℝ)) (hK : IsCompact K)
    (hInside : ∀ x ∈ K, ∀ i, x i ∈ Λ.carrier)
    (hSimple : ∀ x ∈ K, Function.Injective x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ canonicalLabelledSectorDensity β Λ r N ξ x := by
  have hCont : ContinuousOn (canonicalLabelledSectorDensity β Λ r N ξ) K :=
    (continuousOn_canonicalLabelledSectorDensity hβ Λ hΛ r N ξ hr hξ).mono hInside
  by_cases hEmpty : K = ∅
  · exact ⟨1, zero_lt_one, by simp [hEmpty]⟩
  · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn (nonempty_iff_ne_empty.mpr hEmpty) hCont
    let x' : Fin (N ξ) → Λ.carrier := fun i => ⟨x i, hInside x hx i⟩
    have hInjective : Function.Injective x' := by
      intro i j hij
      apply hSimple x hx
      exact congrArg Subtype.val hij
    have hPos := canonicalLabelledSectorDensity_pos_of_injective hβ Λ hΛ r hN ξ hr hξ x' hInjective
    exact ⟨_, hPos, hMin⟩

theorem exteriorGibbsKernel_eq_labelledSectorDensity_of_mem {β : ℝ} (hβ : 0 < β)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier)
    (r : ℕ → Configuration) {N : Configuration → ℕ} (hN : Measurable N)
    (ξ : Configuration) (hr : r (N ξ) ∈ Configuration.fibre W.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet (W.toWindow hW) r N) :
    exteriorGibbsKernel β (W.toWindow hW) r hN ξ =
      ((labelledInteriorVolume W (N ξ)).withDensity (fun x => ENNReal.ofReal
        (canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ x))).map Configuration.ofTuple :=
  exteriorGibbsKernel_eq_labelledSectorDensity β W hW r hN ξ
    (exteriorPartition_pos_lt_top_of_mem hβ (W.toWindow hW) hCompact r hN ξ hr hξ)

/-- An exact conditional Lebesgue density with the regularity needed in the
weighted zero-gradient argument. Compact subsets may be taken inside the
ordinary open ordered chamber of the compact window. -/
theorem sineBetaLaw_exists_regular_labelled_disintegration (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∃ (N : Configuration → ℕ) (hN : Measurable N) (r : ℕ → Configuration),
      (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        N (W.exterior γ) = γ.count W.carrier) ∧
      exteriorInteriorLaw (sineBetaLaw β hβ) (W.toWindow hW) =
        (exteriorMarginal (sineBetaLaw β hβ) (W.toWindow hW)) ⊗ₘ
          exteriorGibbsKernel β (W.toWindow hW) r hN ∧
      (∀ᵐ ξ ∂exteriorMarginal (sineBetaLaw β hβ) (W.toWindow hW),
        exteriorGibbsKernel β (W.toWindow hW) r hN ξ =
          ((labelledInteriorVolume W (N ξ)).withDensity (fun x => ENNReal.ofReal
            (canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ x))).map Configuration.ofTuple ∧
        ContinuousOn (canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ)
          {x : Fin (N ξ) → ℝ | ∀ i, x i ∈ W.carrier} ∧
        ∀ K : Set (Fin (N ξ) → ℝ), IsCompact K →
          (∀ x ∈ K, ∀ i, x i ∈ W.carrier) →
          (∀ x ∈ K, Function.Injective x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
            c ≤ canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ x) := by
  obtain ⟨N, hN, r, hr, hc, hJoint, _⟩ :=
    sineBetaLaw_exists_canonical_exteriorKernel β hβ (W.toWindow hW)
  refine ⟨N, hN, r, (fun j => (hr j).1), hc, hJoint, ?_⟩
  filter_upwards [(sineBetaLaw_canonicalDLR β hβ).ae_mem_exteriorUniformSet (W.toWindow hW)
    hCompact (fun j => (hr j).1) hN hc] with ξ hξ
  exact ⟨exteriorGibbsKernel_eq_labelledSectorDensity_of_mem hβ W hW hCompact r hN ξ (hr _).1 hξ,
    continuousOn_canonicalLabelledSectorDensity hβ (W.toWindow hW) hCompact r N ξ (hr _).1 hξ,
    fun K hK hInside hSimple => canonicalLabelledSectorDensity_compact_lower_bound_real hβ
      (W.toWindow hW) hCompact r hN ξ (hr _).1 hξ K hK hInside hSimple⟩

/-- The joint law of the observed exterior and the full configuration. -/
def exteriorFullLaw (P : PointProcess) (W : BoundedRegion) : Measure (Configuration × Configuration) :=
  (P : Measure Configuration).map (fun γ => (W.exterior γ, γ))

instance exteriorFullLaw_probability (P : PointProcess) (W : BoundedRegion) :
    IsProbabilityMeasure (exteriorFullLaw P W) :=
  (Measure.isProbabilityMeasure_map_iff
    ((Configuration.measurable_restrict W.measurable.compl).prodMk measurable_id).aemeasurable).mpr inferInstance

theorem exteriorFullLaw_eq_compProd_of_hasExteriorDLR {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) :
    exteriorFullLaw P W = (exteriorMarginal P (W.toWindow hW)) ⊗ₘ Γ.exteriorKernel W := by
  let : IsMarkovKernel (Γ.exteriorKernel W) := (Γ.isExteriorGibbsKernel W).1
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  have hPair : Measurable (fun γ : Configuration => (W.exterior γ, γ)) := hExt.prodMk measurable_id
  apply Measure.ext_prod
  intro D A hD hA
  rw [exteriorFullLaw, Measure.map_apply hPair (hD.prod hA),
    Measure.compProd_apply_prod hD hA]
  have hB : @MeasurableSet Configuration (exteriorSigma W.carrier) (W.exterior ⁻¹' D) := by
    rw [exteriorSigma_eq_comap_restrict W.measurable]
    exact hD.preimage (comap_measurable W.exterior)
  have hMap : (∫⁻ ξ in D, Γ.exteriorKernel W ξ A ∂exteriorMarginal P (W.toWindow hW)) =
      ∫⁻ γ in W.exterior ⁻¹' D, Γ.window W γ A ∂(P : Measure Configuration) := by
    change (∫⁻ ξ in D, Γ.exteriorKernel W ξ A ∂(P : Measure Configuration).map W.exterior) = _
    rw [← lintegral_indicator hD, ← lintegral_indicator (hD.preimage hExt),
      lintegral_map (((Γ.exteriorKernel W).measurable_coe hA).indicator hD) hExt]
    rfl
  rw [hMap, hDLR W A (W.exterior ⁻¹' D) hA hB]
  congr 1
  ext γ
  simp [and_comm]

theorem exteriorFullLaw_eq_compProd_glue_of_interior_joint {P : PointProcess}
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hJoint : exteriorInteriorLaw P (W.toWindow hW) = (exteriorMarginal P (W.toWindow hW)) ⊗ₘ K) :
    exteriorFullLaw P W = (exteriorMarginal P (W.toWindow hW)) ⊗ₘ glueKernel K := by
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  have hRecon (γ : Configuration) : (W.exterior γ).add (γ.restrict W.carrier W.measurable) = γ := by
    apply Configuration.ext_measure
    change γ.measure.restrict W.carrierᶜ + γ.measure.restrict W.carrier = γ.measure
    rw [add_comm, Measure.restrict_add_restrict_compl W.measurable]
  have hPair : Measurable (fun γ : Configuration => (W.exterior γ, γ)) := hExt.prodMk measurable_id
  apply Measure.ext_prod
  intro D A hD hA
  let T := D ×ˢ A
  have hT : MeasurableSet T := hD.prod hA
  let U : Set (Configuration × Configuration) := {p | (p.1, p.1.add p.2) ∈ T}
  have hU : MeasurableSet U := hT.preimage
    (measurable_fst.prodMk Configuration.measurable_add)
  have hEval : exteriorFullLaw P W T = exteriorInteriorLaw P (W.toWindow hW) U := by
    rw [exteriorFullLaw, Measure.map_apply hPair hT]
    change _ = ((P : Measure Configuration).map
      (fun γ => (W.exterior γ, γ.restrict W.carrier W.measurable))) U
    rw [Measure.map_apply (hExt.prodMk (Configuration.measurable_restrict W.measurable)) hU]
    congr 1
    ext γ
    simp only [mem_preimage, U, mem_ofPred_eq, hRecon]
  calc
    _ = exteriorInteriorLaw P (W.toWindow hW) U := hEval
    _ = ((exteriorMarginal P (W.toWindow hW)) ⊗ₘ K) U := congrArg (fun μ => μ U) hJoint
    _ = _ := by
      rw [Measure.compProd_apply hU, Measure.compProd_apply hT]
      apply lintegral_congr
      intro ξ
      rw [glueKernel_apply, Measure.map_apply
        (show Measurable (fun η : Configuration => ξ.add η) from
          Configuration.measurable_add.comp (measurable_const.prodMk measurable_id))
        (hT.preimage measurable_prodMk_left)]
      rfl

theorem ae_window_eq_glueKernel_of_hasExteriorDLR {β : ℝ} {P : PointProcess}
    {Γ : PaperGibbsSpecification β P} (hDLR : HasExteriorDLR Γ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hJoint : exteriorInteriorLaw P (W.toWindow hW) = (exteriorMarginal P (W.toWindow hW)) ⊗ₘ K) :
    ∀ᵐ γ ∂(P : Measure Configuration), Γ.window W γ = (K (W.exterior γ)).map
      (fun η => (W.exterior γ).add η) := by
  let : IsMarkovKernel (Γ.exteriorKernel W) := (Γ.isExteriorGibbsKernel W).1
  have hEqual : Γ.exteriorKernel W =ᵐ[exteriorMarginal P (W.toWindow hW)] glueKernel K :=
    Kernel.ae_eq_of_compProd_eq
      ((exteriorFullLaw_eq_compProd_of_hasExteriorDLR hDLR W hW).symm.trans
        (exteriorFullLaw_eq_compProd_glue_of_interior_joint W hW K hJoint))
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  change Γ.exteriorKernel W =ᵐ[(P : Measure Configuration).map W.exterior] glueKernel K at hEqual
  filter_upwards [ae_of_ae_map hExt.aemeasurable hEqual] with γ hγ
  change Γ.exteriorKernel W (W.exterior γ) = _
  rw [hγ, glueKernel_apply]

theorem measurable_canonicalLabelledSectorDensity (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration) :
    Measurable (canonicalLabelledSectorDensity β Λ r N ξ) := by
  have hPotential := (Measurable.of_uncurry_left (f := exteriorPotential Λ r N)
    (measurable_exteriorPotential Λ r hN) (x := ξ)).ereal_toReal
  have hG := hPotential.comp (Configuration.measurable_ofTuple (N ξ))
  unfold canonicalLabelledSectorDensity
  apply Measurable.const_mul
  apply Measurable.mul
  · fun_prop
  · exact Real.measurable_exp.comp (hG.const_mul (-β))

theorem canonicalLabelledSectorDensity_nonneg (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration) (x : Fin (N ξ) → ℝ) :
    0 ≤ canonicalLabelledSectorDensity β Λ r N ξ x := by
  unfold canonicalLabelledSectorDensity
  positivity

                                                                               
                                                                           
theorem sineBetaLaw_regular_labelled_disintegration_for_specification (β : ℝ) (hβ : 0 < β)
    (Γ : PaperGibbsSpecification β (sineBetaLaw β hβ)) (hDLR : HasExteriorDLR Γ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∃ (N : Configuration → ℕ) (_hN : Measurable N) (r : ℕ → Configuration),
      (∀ j, r j ∈ Configuration.fibre W.carrier j) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        N (W.exterior γ) = γ.count W.carrier) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
        Γ.window W γ =
          ((labelledInteriorVolume W (N (W.exterior γ))).withDensity (fun x => ENNReal.ofReal
            (canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ) x))).map
              (fun x => (W.exterior γ).add (Configuration.ofTuple x)) ∧
        ((labelledInteriorVolume W (N (W.exterior γ))).withDensity (fun x => ENNReal.ofReal
          (canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ) x))) ≪
            labelledInteriorVolume W (N (W.exterior γ)) ∧
        ContinuousOn (canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ))
          {x : Fin (N (W.exterior γ)) → ℝ | ∀ i, x i ∈ W.carrier} ∧
        ∀ K : Set (Fin (N (W.exterior γ)) → ℝ), IsCompact K →
          (∀ x ∈ K, ∀ i, x i ∈ W.carrier) →
          (∀ x ∈ K, Function.Injective x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
            c ≤ canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ) x) := by
  obtain ⟨N, hN, r, hr, hc, hJoint, hRegular⟩ :=
    sineBetaLaw_exists_regular_labelled_disintegration β hβ W hW hCompact
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  change ∀ᵐ ξ ∂(sineBetaLaw β hβ : Measure Configuration).map W.exterior, _ at hRegular
  have hWindow := ae_window_eq_glueKernel_of_hasExteriorDLR hDLR W hW
    (exteriorGibbsKernel β (W.toWindow hW) r hN) hJoint
  refine ⟨N, hN, r, hr, hc, ?_⟩
  filter_upwards [ae_of_ae_map hExt.aemeasurable hRegular, hWindow] with γ hγ hWindowγ
  refine ⟨?_, withDensity_absolutelyContinuous _ _, hγ.2.1, hγ.2.2⟩
  have hGlue : Measurable (fun η : Configuration => (W.exterior γ).add η) :=
    Configuration.measurable_add.comp (measurable_const.prodMk measurable_id)
  rw [hWindowγ, hγ.1, Measure.map_map hGlue (Configuration.measurable_ofTuple _)]
  rfl

/-- A count-matched formulation of the regular labelled law for a supplied
paper specification, directly usable at almost every sampled configuration. -/
theorem sineBetaLaw_ae_window_has_regular_labelled_density (β : ℝ) (hβ : 0 < β)
    (Γ : PaperGibbsSpecification β (sineBetaLaw β hβ)) (hDLR : HasExteriorDLR Γ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
      ∃ (n : ℕ) (ρ : (Fin n → ℝ) → ℝ), γ.count W.carrier = n ∧
        Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
        Γ.window W γ = ((labelledInteriorVolume W n).withDensity (fun x => ENNReal.ofReal (ρ x))).map
          (fun x => (W.exterior γ).add (Configuration.ofTuple x)) ∧
        ((labelledInteriorVolume W n).withDensity (fun x => ENNReal.ofReal (ρ x))) ≪
          labelledInteriorVolume W n ∧
        ContinuousOn ρ {x : Fin n → ℝ | ∀ i, x i ∈ W.carrier} ∧
        ∀ K : Set (Fin n → ℝ), IsCompact K →
          (∀ x ∈ K, ∀ i, x i ∈ W.carrier) → (∀ x ∈ K, Function.Injective x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ρ x := by
  obtain ⟨N, hN, r, _, hc, hRegular⟩ :=
    sineBetaLaw_regular_labelled_disintegration_for_specification β hβ Γ hDLR W hW hCompact
  filter_upwards [hc, hRegular] with γ hcγ hγ
  exact ⟨N (W.exterior γ), canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ),
    hcγ.symm, measurable_canonicalLabelledSectorDensity β (W.toWindow hW) r hN (W.exterior γ),
    canonicalLabelledSectorDensity_nonneg β (W.toWindow hW) r N (W.exterior γ), hγ⟩

end

end SineBetaTailTriviality

end
