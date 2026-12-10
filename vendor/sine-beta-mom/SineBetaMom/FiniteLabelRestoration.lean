module

public import SineBetaMom.FinitePermutation
public import SineBetaMom.SineLocalLimitBridge
public import SineBetaMom.SpatialLimit
public import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Uniform

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The tuple of angles in increasing order, including multiplicity. -/
noncomputable def sortAngles {N : ℕ} (θ : Angles N) : Angles N :=
  θ ∘ Tuple.sort θ

theorem monotone_sortAngles {N : ℕ} (θ : Angles N) : Monotone (sortAngles θ) :=
  Tuple.monotone_sort θ

theorem sortAngles_eq_of_monotone {N : ℕ} {θ : Angles N} (hθ : Monotone θ) :
    sortAngles θ = θ := by
  unfold sortAngles
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hθ]
  rfl

theorem sortAngles_comp_perm {N : ℕ} (θ : Angles N) (σ : Equiv.Perm (Fin N)) :
    sortAngles (θ ∘ σ) = sortAngles θ :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem exists_sortAngles_comp_perm {N : ℕ} (θ : Angles N) :
    ∃ σ : Equiv.Perm (Fin N), sortAngles θ = θ ∘ σ :=
  ⟨Tuple.sort θ, rfl⟩

/-- Reindex the finitely many permutations by a standard discrete sample space. -/
abbrev AngleLabelChoice (N : ℕ) := Fin (Fintype.card (Equiv.Perm (Fin N)))

noncomputable def angleLabelPermutation (N : ℕ) : AngleLabelChoice N ≃ Equiv.Perm (Fin N) :=
  (Fintype.equivFin _).symm

theorem measurable_sortAngles (N : ℕ) : Measurable (sortAngles (N := N)) := by
  apply Measurable.of_eval
  intro i B hB
  let σ := angleLabelPermutation N
  have hM (k : AngleLabelChoice N) : MeasurableSet {θ : Angles N | Monotone (θ ∘ σ k)} := by
    have hEq : {θ : Angles N | Monotone (θ ∘ σ k)} =
        ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≤ j, {θ : Angles N | θ (σ k i) ≤ θ (σ k j)} := by
      ext θ
      simp [Monotone]
    rw [hEq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hEq : (fun θ : Angles N => sortAngles θ i) ⁻¹' B =
      ⋃ k : AngleLabelChoice N,
        {θ : Angles N | Monotone (θ ∘ σ k)} ∩ (fun θ => θ (σ k i)) ⁻¹' B := by
    ext θ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨σ.symm (Tuple.sort θ), ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using Tuple.monotone_sort θ
      · simpa only [Equiv.apply_symm_apply, sortAngles, Function.comp_apply] using h
    · rintro ⟨k, hk, hB'⟩
      have hθ : θ (σ k i) = sortAngles θ i :=
        congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hk) i
      exact hθ ▸ hB'
  rw [hEq]
  exact MeasurableSet.iUnion fun k => (hM k).inter (measurable_pi_apply _ hB)

/-- Uniform label choice on the finite permutation index. -/
noncomputable def angleLabelLaw (N : ℕ) : Measure (AngleLabelChoice N) :=
  Measure.uniformOfFinset Finset.univ

instance angleLabelLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (angleLabelLaw N) := by
  have hCard : Fintype.card (Equiv.Perm (Fin N)) ≠ 0 :=
    Fintype.card_ne_zero
  refine ⟨?_⟩
  rw [angleLabelLaw, Measure.uniformOfFinset_apply]
  simpa only [mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using
    (ENNReal.div_self (by exact_mod_cast hCard) (ENNReal.natCast_ne_top _) :
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) = 1)

private theorem measurePreserving_angleLabelLaw {N : ℕ} (e : Equiv.Perm (AngleLabelChoice N)) :
    MeasurePreserving e (angleLabelLaw N) (angleLabelLaw N) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  have hPre : e ⁻¹' {k} = {e.symm k} := by ext a; simp [Equiv.eq_symm_apply]
  rw [hPre]
  simp [angleLabelLaw]

/-- Apply a permutation drawn from the finite choice space. -/
@[expose] noncomputable def restoreAngleLabels (N : ℕ) (p : Angles N × AngleLabelChoice N) : Angles N :=
  p.1 ∘ angleLabelPermutation N p.2

theorem measurable_restoreAngleLabels (N : ℕ) : Measurable (restoreAngleLabels N) := by
  apply Measurable.of_eval
  intro i B hB
  have hEq : (fun p => restoreAngleLabels N p i) ⁻¹' B =
      ⋃ k : AngleLabelChoice N, ((fun θ : Angles N => θ (angleLabelPermutation N k i)) ⁻¹' B) ×ˢ {k} := by
    ext p
    simp [restoreAngleLabels]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro k
  have hθ : Measurable (fun θ : Angles N => θ (angleLabelPermutation N k i)) :=
    measurable_pi_apply _
  exact (hθ hB).prod (measurableSet_singleton k)

/-- An independent uniform label choice restores any exchangeable measure
from the law of its sorted angles. -/
theorem measurePreserving_restoreAngleLabels {N : ℕ} (μ : Measure (Angles N)) [IsProbabilityMeasure μ]
    (hμ : ∀ σ : Equiv.Perm (Fin N), MeasurePreserving (fun θ : Angles N => θ ∘ σ) μ μ) :
    MeasurePreserving (restoreAngleLabels N)
      ((μ.map (sortAngles (N := N))).prod (angleLabelLaw N)) μ := by
  let U := angleLabelLaw N
  let F := restoreAngleLabels N
  let G (p : Angles N × AngleLabelChoice N) := (sortAngles p.1, p.2)
  have hF : Measurable F := measurable_restoreAngleLabels N
  have hG : Measurable G := ((measurable_sortAngles N).comp measurable_fst).prodMk measurable_snd
  have hGmap : (μ.prod U).map G = (μ.map (sortAngles (N := N))).prod U := by
    rw [show G = Prod.map sortAngles id from rfl,
      ← Measure.map_prod_map μ U (measurable_sortAngles N) measurable_id, Measure.map_id]
  refine ⟨hF, ?_⟩
  change (((μ.map (sortAngles (N := N))).prod U).map F) = μ
  rw [← hGmap, Measure.map_map hF hG]
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (hF.comp hG) hB, Measure.prod_apply (hF.comp hG hB)]
  have hSame (θ : Angles N) :
      U (Prod.mk θ ⁻¹' ((F ∘ G) ⁻¹' B)) = U (Prod.mk θ ⁻¹' (F ⁻¹' B)) := by
    let e := angleLabelPermutation N
    let t := e.trans ((Equiv.mulLeft (Tuple.sort θ)).trans e.symm)
    have hSet : Prod.mk θ ⁻¹' ((F ∘ G) ⁻¹' B) =
        t ⁻¹' (Prod.mk θ ⁻¹' (F ⁻¹' B)) := by
      ext k
      simp [F, G, t, e, restoreAngleLabels, sortAngles, Function.comp_assoc, Equiv.Perm.mul_def]
    rw [hSet]
    exact (measurePreserving_angleLabelLaw t).measure_preimage
      (((hF hB).preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)
  simp_rw [hSame]
  rw [← Measure.prod_apply (hF hB), Measure.prod_apply_symm (hF hB)]
  have hFixed (k : AngleLabelChoice N) : μ ((fun θ => (θ, k)) ⁻¹' (F ⁻¹' B)) = μ B :=
    (hμ (angleLabelPermutation N k)).measure_preimage hB.nullMeasurableSet
  simp_rw [hFixed]
  simp [U]

/-- Apply label restoration to any reference tuple with the prescribed
sorted law, on a product extension of its sample space. -/
theorem measurePreserving_relabel_of_sortedLaw {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {μ : Measure (Angles N)} [IsProbabilityMeasure μ]
    {sorted : Ω → Angles N}
    (hSorted : MeasurePreserving sorted ν (μ.map (sortAngles (N := N))))
    (hμ : ∀ σ : Equiv.Perm (Fin N), MeasurePreserving (fun θ : Angles N => θ ∘ σ) μ μ) :
    MeasurePreserving (fun p : Ω × AngleLabelChoice N => restoreAngleLabels N (sorted p.1, p.2))
      (ν.prod (angleLabelLaw N)) μ := by
  apply (measurePreserving_restoreAngleLabels μ hμ).comp
  refine ⟨(hSorted.measurable.comp measurable_fst).prodMk measurable_snd, ?_⟩
  rw [show (fun p : Ω × AngleLabelChoice N => (sorted p.1, p.2)) = Prod.map sorted id from rfl,
    ← Measure.map_prod_map ν (angleLabelLaw N) hSorted.measurable measurable_id,
    hSorted.map_eq, Measure.map_id]

/-- Independent uniform label choices at every finite rank. -/
noncomputable def angleLabelSequenceLaw : Measure ((N : ℕ) → AngleLabelChoice N) :=
  Measure.infinitePi angleLabelLaw

instance angleLabelSequenceLaw_isProbabilityMeasure : IsProbabilityMeasure angleLabelSequenceLaw := by
  unfold angleLabelSequenceLaw
  infer_instance

/-- One product extension restores the labelled marginals simultaneously at
all ranks. The test observations may be dependent across ranks. -/
theorem measurePreserving_relabelAtRank_of_sortedLaw {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {μ : Measure (Angles N)} [IsProbabilityMeasure μ]
    {sorted : Ω → Angles N}
    (hSorted : MeasurePreserving sorted ν (μ.map (sortAngles (N := N))))
    (hμ : ∀ σ : Equiv.Perm (Fin N), MeasurePreserving (fun θ : Angles N => θ ∘ σ) μ μ) :
    MeasurePreserving
      (fun p : Ω × ((N : ℕ) → AngleLabelChoice N) => restoreAngleLabels N (sorted p.1, p.2 N))
      (ν.prod angleLabelSequenceLaw) μ := by
  have hEval := measurePreserving_eval_infinitePi angleLabelLaw N
  have hProd : MeasurePreserving (Prod.map (id : Ω → Ω) (Function.eval N))
      (ν.prod angleLabelSequenceLaw) (ν.prod (angleLabelLaw N)) := by
    refine ⟨measurable_id.prodMap hEval.measurable, ?_⟩
    rw [← Measure.map_prod_map ν angleLabelSequenceLaw measurable_id hEval.measurable,
      Measure.map_id, show angleLabelSequenceLaw.map (Function.eval N) = angleLabelLaw N from hEval.map_eq]
  exact (measurePreserving_relabel_of_sortedLaw hSorted hμ).comp hProd

theorem characteristic_comp_perm {N : ℕ} (θ : Angles N) (σ : Equiv.Perm (Fin N)) (z : ℂ) :
    characteristic (θ ∘ σ) z = characteristic θ z := by
  simp only [characteristic, Function.comp_apply]
  exact Equiv.prod_comp σ (fun j => 1 - z * unitPoint (-θ j))

theorem centredQ_comp_perm {N : ℕ} (θ : Angles N) (σ : Equiv.Perm (Fin N)) :
    centredQ (θ ∘ σ) = centredQ θ := by
  funext z
  simp only [centredQ, scaledQ, q, Function.comp_apply]
  congr 1
  exact Equiv.prod_comp σ (fun j =>
    (Complex.exp (Complex.I * z / (N : ℂ)) - unitPoint (θ j)) / (1 - unitPoint (θ j)))

theorem centredQ_restoreAngleLabels {N : ℕ} (θ : Angles N) (i : AngleLabelChoice N) :
    centredQ (restoreAngleLabels N (θ,i)) = centredQ θ :=
  centredQ_comp_perm θ (angleLabelPermutation N i)

/-- The finite circular Jacobi law is exchangeable in its labels. -/
theorem measurePreserving_permuteJacobiLaw {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun θ : Angles N => θ ∘ σ) (jacobiLaw β δ N) (jacobiLaw β δ N) := by
  let ρ (θ : Angles N) := ENNReal.ofReal (jacobiWeight β δ θ / jacobiZ β δ N)
  have hρ : Measurable ρ := ((continuous_jacobiWeight hβ hδ N).measurable.div_const _).ennreal_ofReal
  have h := measurePreserving_permuteAngles σ
  have hp : ρ ∘ (fun θ : Angles N => θ ∘ σ) = ρ := by
    funext θ
    change ENNReal.ofReal (jacobiWeight β δ (θ ∘ σ) / jacobiZ β δ N) =
      ENNReal.ofReal (jacobiWeight β δ θ / jacobiZ β δ N)
    simp only [jacobiWeight, circularWeight_perm, characteristic_comp_perm]
  exact ⟨h.measurable, by
    change ((anglesVolume N).withDensity ρ).map (fun θ => θ ∘ σ) = (anglesVolume N).withDensity ρ
    ext A hA
    rw [Measure.map_apply h.measurable hA, withDensity_apply _ (h.measurable hA),
      withDensity_apply _ hA]
    have hh := h.setLIntegral_comp_preimage hA hρ
    change (∫⁻ θ in (fun θ : Angles N => θ ∘ σ) ⁻¹' A,
      (ρ ∘ fun θ : Angles N => θ ∘ σ) θ ∂anglesVolume N) = _ at hh
    rwa [hp] at hh⟩

/-- The local reference coupling with its finite angles in sorted order. The
local matching refers to the sorted labels before introducing random labels. -/
structure SineSortedSpectralCoupling (β : ℝ) (S : PhaseModel) where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  phaseSample : Sample → S.Sample
  phaseLaw : @MeasurePreserving Sample S.Sample space S.space phaseSample law S.law
  sortedAngles : (N : ℕ) → Sample → Angles N
  sortedLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (sortedAngles N) law ((circularLaw β N).map sortAngles)
  localMatch : ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂law,
    (-R) ∉ phasePoints S (phaseSample ω) → R ∉ phasePoints S (phaseSample ω) →
      ∃ (q L : ℕ) (points : Fin q ↪ ℝ) (labels : (n : ℕ) → Fin q ↪ Fin (n + L)),
        Set.range points = phasePoints S (phaseSample ω) ∩ Ioo (-R) R ∧
        (∀ n, Set.range (labels n) =
          {i | ((n + L : ℕ) : ℝ) * sortedAngles (n + L) ω i ∈ Ioo (-R) R}) ∧
        (∀ i : Fin q, Tendsto
          (fun n : ℕ => ((n + L : ℕ) : ℝ) * sortedAngles (n + L) ω (labels n i))
          atTop (𝓝 (points i)))

attribute [instance] SineSortedSpectralCoupling.space

/-- Add independent uniform permutations to the sorted spectral coupling.
The exact window match is transported through the inverse permutations. -/
theorem sineSpectralCoupling_of_sorted {β : ℝ} {S : PhaseModel} [IsProbabilityMeasure S.law]
    (hβ : 0 ≤ β) (C : SineSortedSpectralCoupling β S) : Nonempty (SineSpectralCoupling β S) := by
  let _ : IsProbabilityMeasure C.law := ⟨by
    simpa only [C.phaseLaw.map_eq, measure_univ, preimage_univ] using
      (Measure.map_apply (μ := C.law) C.phaseLaw.measurable
        (MeasurableSet.univ (α := S.Sample))).symm⟩
  let U := (N : ℕ) → AngleLabelChoice N
  let ν := C.law.prod angleLabelSequenceLaw
  have hRef : MeasurePreserving Prod.fst ν C.law := measurePreserving_fst
  let angles (N : ℕ) (p : C.Sample × U) := restoreAngleLabels N (C.sortedAngles N p.1, p.2 N)
  refine ⟨{
    Sample := C.Sample × U
    space := inferInstance
    law := ν
    phaseSample := C.phaseSample ∘ Prod.fst
    phaseLaw := C.phaseLaw.comp hRef
    angles := angles
    finiteLaw := ?_
    localMatch := ?_ }⟩
  · intro N hN
    have := circularLaw_isProbabilityMeasure hβ N
    exact measurePreserving_relabelAtRank_of_sortedLaw
      (C.sortedLaw N hN) (measurePreserving_permuteCircularLaw hβ)
  · intro R hR
    filter_upwards [hRef.quasiMeasurePreserving.ae (C.localMatch R hR)] with p hC h₁ h₂
    obtain ⟨q, L, points, labels, hPoints, hLabels, hLim⟩ := hC h₁ h₂
    let σ (n : ℕ) := angleLabelPermutation (n + L) (p.2 (n + L))
    let labels' (n : ℕ) := (labels n).trans (σ n).symm.toEmbedding
    refine ⟨q, L, points, labels', hPoints, ?_, ?_⟩
    · intro n
      ext i
      have h : i ∈ Set.range (labels' n) ↔ σ n i ∈ Set.range (labels n) := by
        simp [labels', Equiv.symm_apply_eq]
      rw [h, hLabels n]
      rfl
    · intro i
      simpa only [angles, restoreAngleLabels, Function.comp_apply, labels',
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, σ, Equiv.apply_symm_apply]
        using hLim i

/-- Independent labels preserve compact-uniform convergence of the finite
Jacobi products, which are pointwise invariant under every permutation. -/
theorem jacobiZetaCoupling_of_sorted {β δ : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {phaseSample : Ω → P.Sample}
    (hPhase : MeasurePreserving phaseSample ν P.law) {sorted : (N : ℕ) → Ω → Angles N}
    (hSorted : ∀ N, 0 < N → MeasurePreserving (sorted N) ν ((jacobiLaw β δ N).map sortAngles))
    (hUniform : ∀ᵐ ω ∂ν, TendstoLocallyUniformly
      (fun N : ℕ => centredQ (sorted N ω)) (ζ (phaseSample ω)) atTop) :
    Nonempty (JacobiZetaCoupling β δ P ζ) := by
  let U := (N : ℕ) → AngleLabelChoice N
  let law := ν.prod angleLabelSequenceLaw
  have hRef : MeasurePreserving Prod.fst law ν := measurePreserving_fst
  let angles (N : ℕ) (p : Ω × U) := restoreAngleLabels N (sorted N p.1, p.2 N)
  refine ⟨{
    Sample := Ω × U
    space := inferInstance
    law := law
    phaseSample := phaseSample ∘ Prod.fst
    phaseLaw := hPhase.comp hRef
    angles := angles
    finiteLaw := ?_
    locallyUniform := ?_ }⟩
  · intro N hN
    have := jacobiLaw_isProbabilityMeasure hβ hδ N
    exact measurePreserving_relabelAtRank_of_sortedLaw
      (hSorted N hN) (measurePreserving_permuteJacobiLaw hβ hδ)
  · filter_upwards [hRef.quasiMeasurePreserving.ae hUniform] with p hp
    change TendstoLocallyUniformly (fun N : ℕ => centredQ (sorted N p.1))
      (ζ (phaseSample p.1)) atTop at hp
    simpa only [angles, restoreAngleLabels, centredQ_comp_perm, Function.comp_apply] using hp

end SineBetaMom

end
