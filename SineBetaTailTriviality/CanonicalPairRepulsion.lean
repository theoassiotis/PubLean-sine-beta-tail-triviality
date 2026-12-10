module

public import SineBetaTailTriviality.ExteriorWeightContinuity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

local instance canonicalPairVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The positive continuous factor in the canonical labelled Lebesgue density.
This definition makes no use of the real part of a non-simple Hamiltonian. -/
def canonicalSectorContinuousFactor (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration) (x : Fin (N ξ) → ℝ) : ℝ :=
  (exteriorPartition β Λ r N ξ).toReal⁻¹ *
    ((volume Λ.carrier).toReal⁻¹ ^ N ξ) *
      Real.exp (-β * (exteriorPotential Λ r N ξ (Configuration.ofTuple x)).toReal)

/-- The factorization holds also on repeated labelled tuples, where the
Vandermonde and the defined real sector density vanish. -/
theorem canonicalLabelledSectorDensity_factorization (β : ℝ) (Λ : Window)
    (r : ℕ → Configuration) (N : Configuration → ℕ) (ξ : Configuration)
    (x : Fin (N ξ) → ℝ) :
    canonicalLabelledSectorDensity β Λ r N ξ x =
      (∏ i : Fin (N ξ), ∏ j : Fin (N ξ), if i < j then |x i - x j| ^ β else 1) *
        canonicalSectorContinuousFactor β Λ r N ξ x := by
  unfold canonicalLabelledSectorDensity canonicalSectorContinuousFactor
  ring

theorem continuous_canonicalSectorContinuousFactor (β : ℝ)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) :
    Continuous (fun x : Fin (N ξ) → Λ.carrier =>
      canonicalSectorContinuousFactor β Λ r N ξ (fun i => (x i : ℝ))) := by
  have hPotential := (exteriorPotential_uniform_of_mem Λ hΛ r N ξ hr hξ).2.2
  have hComposition := hPotential.comp (Configuration.continuous_fibreTuple Λ.carrier (N ξ))
  have hG : Continuous (fun x : Fin (N ξ) → Λ.carrier =>
      (exteriorPotential Λ r N ξ (Configuration.ofTuple (fun i => (x i : ℝ)))).toReal) := by
    simpa only [Function.comp_def, Configuration.fibreTuple] using hComposition
  unfold canonicalSectorContinuousFactor
  exact (Real.continuous_exp.comp (hG.const_mul (-β))).const_mul _

theorem canonicalSectorContinuousFactor_pos {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) (x : Fin (N ξ) → ℝ) :
    0 < canonicalSectorContinuousFactor β Λ r N ξ x := by
  have hZ := exteriorPartition_pos_lt_top_of_mem hβ Λ hΛ r hN ξ hr hξ
  have hZReal : 0 < (exteriorPartition β Λ r N ξ).toReal :=
    ENNReal.toReal_pos hZ.1.ne' hZ.2.ne
  have hVolReal : 0 < (volume Λ.carrier).toReal :=
    ENNReal.toReal_pos Λ.volume_pos.ne' Λ.bounded.measure_lt_top.ne
  unfold canonicalSectorContinuousFactor
  exact mul_pos (mul_pos (inv_pos.mpr hZReal) (pow_pos (inv_pos.mpr hVolReal) _)) (Real.exp_pos _)

def otherPairVandermonde {n : ℕ} (β : ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, ∏ l : Fin n,
    if k < l ∧ (k ≠ i ∨ l ≠ j) then |x k - x l| ^ β else 1

/-- Every other pair is separated, while the selected pair is allowed to collide. -/
def PairSeparatedExcept {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) : Prop :=
  ∀ k l : Fin n, k < l → (k ≠ i ∨ l ≠ j) → x k ≠ x l

theorem vandermonde_extract_pair {n : ℕ} (β : ℝ) (i j : Fin n) (hij : i < j)
    (x : Fin n → ℝ) :
    (∏ k : Fin n, ∏ l : Fin n, if k < l then |x k - x l| ^ β else 1) =
      |x i - x j| ^ β * otherPairVandermonde β i j x := by
  have hSplit (k l : Fin n) : (if k < l then |x k - x l| ^ β else 1) =
      (if k = i ∧ l = j then |x i - x j| ^ β else 1) *
        (if k < l ∧ (k ≠ i ∨ l ≠ j) then |x k - x l| ^ β else 1) := by
    by_cases hk : k = i <;> by_cases hl : l = j
    · subst k; subst l; simp [hij]
    · simp [hk, hl]
    · simp [hk, hl]
    · simp [hk, hl]
  simp_rw [hSplit, Finset.prod_mul_distrib]
  simp [otherPairVandermonde, ite_and]

theorem canonicalLabelledSectorDensity_extract_pair (β : ℝ)
    (Λ : Window) (r : ℕ → Configuration) (N : Configuration → ℕ) (ξ : Configuration)
    (i j : Fin (N ξ)) (hij : i < j) (x : Fin (N ξ) → ℝ) :
    canonicalLabelledSectorDensity β Λ r N ξ x = |x i - x j| ^ β *
      (otherPairVandermonde β i j x * canonicalSectorContinuousFactor β Λ r N ξ x) := by
  rw [canonicalLabelledSectorDensity_factorization, vandermonde_extract_pair β i j hij]
  ring

theorem canonicalLabelledSectorDensity_zero_at_pair_collision {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (r : ℕ → Configuration) (N : Configuration → ℕ) (ξ : Configuration)
    (i j : Fin (N ξ)) (hij : i < j) (x : Fin (N ξ) → ℝ) (hCollision : x i = x j) :
    canonicalLabelledSectorDensity β Λ r N ξ x = 0 := by
  rw [canonicalLabelledSectorDensity_extract_pair β Λ r N ξ i j hij x]
  simp [hCollision, Real.zero_rpow hβ.ne']

theorem continuous_otherPairVandermonde {n : ℕ} {β : ℝ} (hβ : 0 < β) (i j : Fin n) :
    Continuous (otherPairVandermonde β i j) := by
  unfold otherPairVandermonde
  apply continuous_finsetProd
  intro k _
  apply continuous_finsetProd
  intro l _
  split_ifs
  · exact (Real.continuous_rpow_const hβ.le).comp (((continuous_apply k).sub (continuous_apply l)).abs)
  · exact continuous_const

theorem otherPairVandermonde_pos {n : ℕ} (β : ℝ) (i j : Fin n) (x : Fin n → ℝ)
    (hx : PairSeparatedExcept i j x) : 0 < otherPairVandermonde β i j x := by
  unfold otherPairVandermonde
  apply Finset.prod_pos
  intro k _
  apply Finset.prod_pos
  intro l _
  split_ifs with hkl
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx k l hkl.1 hkl.2))) β
  · exact zero_lt_one

theorem continuousOn_canonicalSectorContinuousFactor (β : ℝ)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) :
    ContinuousOn (canonicalSectorContinuousFactor β Λ r N ξ)
      {x : Fin (N ξ) → ℝ | ∀ i, x i ∈ Λ.carrier} := by
  let S := {x : Fin (N ξ) → ℝ | ∀ i, x i ∈ Λ.carrier}
  let lift : S → (Fin (N ξ) → Λ.carrier) := fun x i => ⟨x.val i, x.property i⟩
  have hLift : Continuous lift := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have h := (continuous_canonicalSectorContinuousFactor β Λ hΛ r N ξ hr hξ).comp hLift
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : S => canonicalSectorContinuousFactor β Λ r N ξ x.val)
  exact h.congr (fun x => by rfl)

/-- All pairs except `(i,j)` remain separated on `K`. No separation of the
selected pair is assumed, so this lower bound holds through its collision. -/
theorem canonicalPairRepulsion_compact_lower_bound {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration)
    (hr : r (N ξ) ∈ Configuration.fibre Λ.carrier (N ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r N) (i j : Fin (N ξ)) (hij : i < j)
    (K : Set (Fin (N ξ) → ℝ)) (hK : IsCompact K)
    (hInside : ∀ x ∈ K, ∀ k, x k ∈ Λ.carrier)
    (hSeparated : ∀ x ∈ K, PairSeparatedExcept i j x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
      c * |x i - x j| ^ β ≤ canonicalLabelledSectorDensity β Λ r N ξ x := by
  let F := fun x => otherPairVandermonde β i j x * canonicalSectorContinuousFactor β Λ r N ξ x
  have hCont : ContinuousOn F K :=
    (((continuous_otherPairVandermonde hβ i j).continuousOn).mul
      (continuousOn_canonicalSectorContinuousFactor β Λ hΛ r N ξ hr hξ)).mono hInside
  have hPos (x : Fin (N ξ) → ℝ) (hx : x ∈ K) : 0 < F x :=
    mul_pos (otherPairVandermonde_pos β i j x (hSeparated x hx))
      (canonicalSectorContinuousFactor_pos hβ Λ hΛ r hN ξ hr hξ x)
  by_cases hEmpty : K = ∅
  · exact ⟨1, zero_lt_one, by simp [hEmpty]⟩
  · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn (nonempty_iff_ne_empty.mpr hEmpty) hCont
    refine ⟨F x, hPos x hx, ?_⟩
    intro y hy
    calc
      F x * |y i - y j| ^ β ≤ F y * |y i - y j| ^ β :=
        mul_le_mul_of_nonneg_right (hMin hy) (Real.rpow_nonneg (abs_nonneg _) β)
      _ = canonicalLabelledSectorDensity β Λ r N ξ y := by
        rw [canonicalLabelledSectorDensity_extract_pair β Λ r N ξ i j hij y]
        ring

/-- Repeated labels are non-simple: the canonical Hamiltonian retains its
specified infinite value on the collision diagonal. -/
theorem ofTuple_not_simple_of_pair_collision {n : ℕ} (x : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hCollision : x i = x j) :
    ¬ (Configuration.ofTuple x).Simple := by
  have hTwo : (2 : ℝ≥0∞) ≤ (Configuration.ofTuple x).measure {x i} := by
    change 2 ≤ (∑ k : Fin n, Measure.dirac (x k)) {x i}
    rw [Measure.finsetSum_apply]
    calc
      2 = ∑ k ∈ ({i, j} : Finset (Fin n)), Measure.dirac (x k) {x i} := by
        norm_num [hij, hCollision]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => zero_le)
  intro hSimple
  have h := hTwo.trans (hSimple (x i))
  norm_num at h

theorem interiorHamiltonian_top_of_pair_collision {n : ℕ} (Λ : Window) (x : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hCollision : x i = x j) :
    interiorHamiltonian Λ (Configuration.ofTuple x) = ⊤ := by
  rw [interiorHamiltonian, ite_eq_right (ofTuple_not_simple_of_pair_collision x i j hij hCollision)]

/-- The continuous factor and every selected-pair lower bound hold on a full
set of reference exteriors. Choosing `i < j` gives the sectors of count at least two. -/
theorem sineBetaLaw_exists_ae_canonicalPairRepulsion (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∃ (N : Configuration → ℕ) (hN : Measurable N) (r : ℕ → Configuration),
      (∀ k, r k ∈ Configuration.fibre W.carrier k) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
      exteriorInteriorLaw (sineBetaLaw β hβ) (W.toWindow hW) =
        (exteriorMarginal (sineBetaLaw β hβ) (W.toWindow hW)) ⊗ₘ
          exteriorGibbsKernel β (W.toWindow hW) r hN ∧
      (∀ᵐ ξ ∂exteriorMarginal (sineBetaLaw β hβ) (W.toWindow hW),
        (∀ x, 0 < canonicalSectorContinuousFactor β (W.toWindow hW) r N ξ x) ∧
        ContinuousOn (canonicalSectorContinuousFactor β (W.toWindow hW) r N ξ)
          {x : Fin (N ξ) → ℝ | ∀ k, x k ∈ W.carrier} ∧
        ∀ (i j : Fin (N ξ)), i < j → ∀ K : Set (Fin (N ξ) → ℝ), IsCompact K →
          (∀ x ∈ K, ∀ k, x k ∈ W.carrier) → (∀ x ∈ K, PairSeparatedExcept i j x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K,
            c * |x i - x j| ^ β ≤ canonicalLabelledSectorDensity β (W.toWindow hW) r N ξ x) := by
  obtain ⟨N, hN, r, hr, hc, hJoint, _⟩ :=
    sineBetaLaw_exists_canonical_exteriorKernel β hβ (W.toWindow hW)
  refine ⟨N, hN, r, (fun k => (hr k).1), hc, hJoint, ?_⟩
  filter_upwards [(sineBetaLaw_canonicalDLR β hβ).ae_mem_exteriorUniformSet (W.toWindow hW)
    hCompact (fun k => (hr k).1) hN hc] with ξ hξ
  exact ⟨fun x => canonicalSectorContinuousFactor_pos hβ (W.toWindow hW) hCompact r hN ξ (hr _).1 hξ x,
    continuousOn_canonicalSectorContinuousFactor β (W.toWindow hW) hCompact r N ξ (hr _).1 hξ,
    fun i j hij K hK hInside hSeparated => canonicalPairRepulsion_compact_lower_bound hβ
      (W.toWindow hW) hCompact r hN ξ (hr _).1 hξ i j hij K hK hInside hSeparated⟩

                                                                               
                                                                                           
theorem sineBetaLaw_ae_window_pair_repulsion (β : ℝ) (hβ : 0 < β)
    (Γ : PaperGibbsSpecification β (sineBetaLaw β hβ)) (hDLR : HasExteriorDLR Γ)
    (W : BoundedRegion) (hW : 0 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration),
      ∃ (n : ℕ) (ρ : (Fin n → ℝ) → ℝ), γ.count W.carrier = n ∧
        Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
        Γ.window W γ = ((labelledInteriorVolume W n).withDensity (fun x => ENNReal.ofReal (ρ x))).map
          (fun x => (W.exterior γ).add (Configuration.ofTuple x)) ∧
        ∀ (i j : Fin n), i < j → ∀ K : Set (Fin n → ℝ), IsCompact K →
          (∀ x ∈ K, ∀ k, x k ∈ W.carrier) → (∀ x ∈ K, PairSeparatedExcept i j x) →
          ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c * |x i - x j| ^ β ≤ ρ x := by
  obtain ⟨N, hN, r, hr, hc, hRegular⟩ :=
    sineBetaLaw_regular_labelled_disintegration_for_specification β hβ Γ hDLR W hW hCompact
  have hUniform := (sineBetaLaw_canonicalDLR β hβ).ae_mem_exteriorUniformSet (W.toWindow hW)
    hCompact hr hN hc
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  change ∀ᵐ ξ ∂(sineBetaLaw β hβ : Measure Configuration).map W.exterior,
    ξ ∈ exteriorUniformSet (W.toWindow hW) r N at hUniform
  filter_upwards [hc, hRegular, ae_of_ae_map hExt.aemeasurable hUniform] with γ hcγ hγ hUniformγ
  refine ⟨N (W.exterior γ), canonicalLabelledSectorDensity β (W.toWindow hW) r N (W.exterior γ),
    hcγ.symm, measurable_canonicalLabelledSectorDensity β (W.toWindow hW) r hN (W.exterior γ),
    canonicalLabelledSectorDensity_nonneg β (W.toWindow hW) r N (W.exterior γ), hγ.1, ?_⟩
  intro i j hij K hK hInside hSeparated
  exact canonicalPairRepulsion_compact_lower_bound hβ (W.toWindow hW) hCompact r hN (W.exterior γ)
    (hr _) hUniformγ i j hij K hK hInside hSeparated

end

end SineBetaTailTriviality

end
