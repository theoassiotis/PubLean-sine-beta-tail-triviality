module

public import SineBetaTailTriviality.Gibbs
public import SineBetaDLR.SortedConfiguration
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The strictly increasing chamber of label space. Window support is imposed by the measure. -/
def orderedTupleSet (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

theorem measurableSet_orderedTupleSet (n : ℕ) : MeasurableSet (orderedTupleSet n) := by
  simp only [orderedTupleSet, StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : i < j => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- Product Lebesgue measure on the increasing chamber within the given window. -/
noncomputable def orderedInteriorVolume (W : BoundedRegion) (n : ℕ) : Measure (Fin n → ℝ) :=
  (labelledInteriorVolume W n).restrict (orderedTupleSet n)

instance labelledInteriorVolume_isFiniteMeasure (W : BoundedRegion) (n : ℕ) :
    IsFiniteMeasure (labelledInteriorVolume W n) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict W.carrier) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using W.bounded.measure_lt_top (μ := volume)⟩
  unfold labelledInteriorVolume
  infer_instance

instance orderedInteriorVolume_isFiniteMeasure (W : BoundedRegion) (n : ℕ) :
    IsFiniteMeasure (orderedInteriorVolume W n) := by
  unfold orderedInteriorVolume
  infer_instance

/-- The finite density in v1 equation (9), with the same partition as the labelled Gibbs law. -/
noncomputable def orderedGibbsDensity (β : ℝ) (W : BoundedRegion) (n : ℕ) (ω : ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ((n.factorial : ℝ≥0∞) * (gibbsPartition β W n ω)⁻¹) * labelledGibbsWeight β ω x

theorem ae_labelledInteriorVolume_coord (W : BoundedRegion) (n : ℕ) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier, p x) :
    ∀ᵐ x ∂labelledInteriorVolume W n, ∀ i, p (x i) := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually hp

theorem ae_orderedInteriorVolume_coord (W : BoundedRegion) (n : ℕ) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier, p x) :
    ∀ᵐ x ∂orderedInteriorVolume W n, ∀ i, p (x i) :=
  ae_restrict_of_ae (ae_labelledInteriorVolume_coord W n hp)

theorem ae_orderedInteriorVolume_mem (W : BoundedRegion) (n : ℕ) :
    ∀ᵐ x ∂orderedInteriorVolume W n, x ∈ orderedTupleSet n ∧ ∀ i, x i ∈ W.carrier :=
  (ae_restrict_mem (measurableSet_orderedTupleSet n)).and
    (ae_orderedInteriorVolume_coord W n (ae_restrict_mem W.measurable))

theorem ae_labelledInteriorVolume_injective (W : BoundedRegion) (n : ℕ) :
    ∀ᵐ x ∂labelledInteriorVolume W n, Function.Injective x := by
  cases n with
  | zero => exact ae_of_all _ (fun _ i => Fin.elim0 i)
  | succ n =>
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases hij : j = i
      · exact ae_of_all _ (fun _ _ => hij.symm)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      let μ := (volume : Measure ℝ).restrict W.carrier
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
      have hmp : MeasurePreserving e (labelledInteriorVolume W (n + 1))
          (μ.prod (labelledInteriorVolume W n)) :=
        measurePreserving_piFinSuccAbove (fun _ => μ) i
      have hdist : ∀ᵐ z : ℝ × (Fin n → ℝ) ∂μ.prod (labelledInteriorVolume W n),
          z.1 ≠ z.2 k := by
        apply (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)).compl).mpr
        exact ae_of_all _ fun r =>
          (Measure.ae_eval_ne (fun _ : Fin n => μ) k r).mono (fun _ h => Ne.symm h)
      have h := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hdist)
      exact h.mono (fun _ hneq heq => (hneq heq).elim)

theorem measurable_labelledGibbsWeight_fixedExterior {n : ℕ} (β : ℝ) {ω : ℝ → ℝ} (hω : Measurable ω) :
    Measurable (labelledGibbsWeight (n := n) β ω) := by
  unfold labelledGibbsWeight
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · apply Finset.measurable_fun_prod _
    intro i _
    apply Finset.measurable_fun_prod _
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      have hi : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
      have hj : Measurable (fun x : Fin n → ℝ => x j) := measurable_pi_apply j
      have hAbs : Measurable (fun x : Fin n → ℝ => |x i - x j|) :=
        continuous_abs.measurable.comp (hi.sub hj)
      simp_rw [Real.rpow_def_of_nonneg (abs_nonneg _)]
      exact Measurable.ite (measurableSet_eq_fun hAbs measurable_const) measurable_const
        ((hAbs.log.mul_const β).exp)
    · simp only [ite_eq_right hij]
      exact measurable_const
  · exact Finset.measurable_fun_prod _ fun i _ => hω.comp (measurable_pi_apply i)

theorem measurable_orderedGibbsDensity (β : ℝ) (W : BoundedRegion) (n : ℕ)
    {ω : ℝ → ℝ} (hω : Measurable ω) : Measurable (orderedGibbsDensity β W n ω) :=
  measurable_const.mul (measurable_labelledGibbsWeight_fixedExterior β hω)

theorem ae_orderedGibbsDensity_pos_lt_top (β : ℝ) (W : BoundedRegion) (n : ℕ)
    {ω : ℝ → ℝ} (hω : ∀ᵐ x ∂(volume : Measure ℝ).restrict W.carrier, 0 < ω x)
    (hPartitionPos : 0 < gibbsPartition β W n ω) (hPartitionFinite : gibbsPartition β W n ω < ⊤) :
    ∀ᵐ x ∂orderedInteriorVolume W n,
      0 < orderedGibbsDensity β W n ω x ∧ orderedGibbsDensity β W n ω x < ⊤ := by
  have hFactorial : 0 < (n.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos n
  filter_upwards [ae_orderedInteriorVolume_mem W n, ae_orderedInteriorVolume_coord W n hω]
    with x hx hω'
  have hstrict : StrictMono x := hx.1
  have hWeight : 0 < labelledGibbsWeight β ω x := by
    unfold labelledGibbsWeight
    rw [ENNReal.ofReal_pos]
    apply mul_pos
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      split_ifs with hij
      · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hstrict hij).ne)) _
      · exact zero_lt_one
    · exact Finset.prod_pos fun i _ => hω' i
  unfold orderedGibbsDensity
  refine ⟨ENNReal.mul_pos (ENNReal.mul_pos hFactorial.ne' ?_).ne' hWeight.ne', ?_⟩
  · exact ENNReal.inv_ne_zero.mpr hPartitionFinite.ne
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
      (ENNReal.inv_lt_top.mpr hPartitionPos)) ENNReal.ofReal_lt_top

private def tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ := x ∘ σ

private theorem measurable_tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (tuplePerm σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

private theorem measurePreserving_tuplePerm {n : ℕ} (W : BoundedRegion)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (tuplePerm σ) (labelledInteriorVolume W n) (labelledInteriorVolume W n) := by
  have h : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm :
      (Fin n → ℝ) → (Fin n → ℝ)) = tuplePerm σ := by
    funext x i
    simpa only [Equiv.symm_apply_apply, tuplePerm, Function.comp_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm x (σ i)
  rw [← h]
  exact measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ).restrict W.carrier) σ.symm

private theorem ofTuple_tuplePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    Configuration.ofTuple (tuplePerm σ x) = Configuration.ofTuple x := by
  apply Configuration.ext_measure
  exact Equiv.sum_comp σ (fun i => Measure.dirac (x i))

private theorem prod_ordered_pairs_sq {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∏ i : Fin n, ∏ j : Fin n, if i < j then f i j else 1) ^ 2 =
      ∏ i : Fin n, ∏ j : Fin n, if i ≠ j then f i j else 1 := by
  have hsplit (i j : Fin n) : (if i ≠ j then f i j else 1) =
      (if i < j then f i j else 1) * (if j < i then f j i else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne', not_lt_of_ge h.le, hf i j]
  simp_rw [hsplit, Finset.prod_mul_distrib, pow_two]
  congr 1
  exact Finset.prod_comm

private theorem prod_ordered_pairs_perm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) (hf₀ : ∀ i j, 0 ≤ f i j)
    (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j : Fin n, if i < j then f (σ i) (σ j) else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then f i j else 1 := by
  have h (g : Fin n → Fin n → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
      0 ≤ ∏ i : Fin n, ∏ j : Fin n, if i < j then g i j else 1 := by
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs <;> [exact hg i j; exact zero_le_one]
  apply (mul_self_inj (h _ (fun i j => hf₀ (σ i) (σ j))) (h f hf₀)).mp
  rw [← pow_two, ← pow_two, prod_ordered_pairs_sq _ (fun i j => hf (σ i) (σ j)),
    prod_ordered_pairs_sq f hf]
  calc
    _ = ∏ i : Fin n, ∏ j : Fin n, if σ i ≠ σ j then f (σ i) (σ j) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      by_cases hEq : i = j
      · simp [hEq]
      · simp [hEq]
    _ = ∏ i : Fin n, ∏ j : Fin n, if σ i ≠ j then f (σ i) j else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      exact Equiv.prod_comp σ (fun j => if σ i ≠ j then f (σ i) j else 1)
    _ = _ := Equiv.prod_comp σ (fun i => ∏ j : Fin n, if i ≠ j then f i j else 1)

theorem labelledGibbsWeight_comp_perm {n : ℕ} (β : ℝ) (ω : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    labelledGibbsWeight β ω (x ∘ σ) = labelledGibbsWeight β ω x := by
  simp only [labelledGibbsWeight, Function.comp_apply]
  rw [prod_ordered_pairs_perm (fun i j => |x i - x j| ^ β)
      (fun i j => by rw [abs_sub_comm]) (fun i j => Real.rpow_nonneg (abs_nonneg _) _) σ,
    Equiv.prod_comp σ (fun i => ω (x i))]

private theorem map_tuplePerm_withDensity {n : ℕ} (β : ℝ) (W : BoundedRegion) {ω : ℝ → ℝ}
    (hω : Measurable ω) (σ : Equiv.Perm (Fin n)) :
    ((labelledInteriorVolume W n).withDensity (labelledGibbsWeight β ω)).map (tuplePerm σ) =
      (labelledInteriorVolume W n).withDensity (labelledGibbsWeight β ω) := by
  let hσ := measurePreserving_tuplePerm W σ
  ext s hs
  rw [Measure.map_apply hσ.measurable hs,
    withDensity_apply _ (hσ.measurable hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in (tuplePerm σ) ⁻¹' s,
        (labelledGibbsWeight β ω ∘ tuplePerm σ) x ∂labelledInteriorVolume W n := by
      exact lintegral_congr (fun x => (labelledGibbsWeight_comp_perm β ω σ x).symm)
    _ = _ := hσ.setLIntegral_comp_preimage hs (measurable_labelledGibbsWeight_fixedExterior β hω)

/-- Gluing a labelled interior tuple to its exterior is measurable. -/
theorem measurable_glueTuple (η : Configuration) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)) :=
  Configuration.measurable_add.comp (measurable_const.prodMk (Configuration.measurable_ofTuple n))

/-- A statement about the glued configuration that holds on almost every ordered
tuple holds on almost every labelled tuple. -/
theorem ae_glueTuple_of_ae_orderedInteriorVolume {n : ℕ} (W : BoundedRegion)
    (η : Configuration) {p : Configuration → Prop}
    (h : ∀ᵐ x ∂orderedInteriorVolume W n, p (η.add (Configuration.ofTuple x))) :
    ∀ᵐ x ∂labelledInteriorVolume W n, p (η.add (Configuration.ofTuple x)) := by
  classical
  have h' : ∀ᵐ x ∂labelledInteriorVolume W n, x ∈ orderedTupleSet n →
      p (η.add (Configuration.ofTuple x)) :=
    (ae_restrict_iff' (measurableSet_orderedTupleSet n)).1 h
  have hPerm : ∀ᵐ x ∂labelledInteriorVolume W n, ∀ σ : Equiv.Perm (Fin n),
      tuplePerm σ x ∈ orderedTupleSet n → p (η.add (Configuration.ofTuple x)) := by
    apply ae_all_iff.mpr
    intro σ
    have hσ := (measurePreserving_tuplePerm W σ).quasiMeasurePreserving.tendsto_ae.eventually h'
    filter_upwards [hσ] with x hx hOrder
    simpa only [ofTuple_tuplePerm] using hx hOrder
  filter_upwards [ae_labelledInteriorVolume_injective W n, hPerm] with x hx hxPerm
  exact hxPerm (Tuple.sort x) ((Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp (Tuple.sort x).injective))

/-- Passing to the ordered chamber introduces exactly the factor `n!` in v1 equation (9). -/
theorem goodExteriorLaw_eq_map_ordered (β : ℝ) (W : BoundedRegion) (η : Configuration)
    (n : ℕ) {ω : ℝ → ℝ} (hω : Measurable ω) :
    goodExteriorLaw β W η n ω =
      ((((n.factorial : ℝ≥0∞) * (gibbsPartition β W n ω)⁻¹) •
        (orderedInteriorVolume W n).withDensity (labelledGibbsWeight β ω))).map
          (fun x => η.add (Configuration.ofTuple x)) := by
  classical
  let μ := (labelledInteriorVolume W n).withDensity (labelledGibbsWeight β ω)
  let R := orderedTupleSet n
  let Rσ := fun σ : Equiv.Perm (Fin n) => (tuplePerm σ) ⁻¹' R
  let glue := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  have hGlue : Measurable glue := measurable_glueTuple η n
  have hR := measurableSet_orderedTupleSet n
  have hRσ (σ : Equiv.Perm (Fin n)) : MeasurableSet (Rσ σ) := measurable_tuplePerm σ hR
  have hDisjoint : Pairwise (fun σ τ => Disjoint (Rσ σ) (Rσ τ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro x hσ hτ
    have hu : StrictMono (x ∘ σ) := hσ
    have hv : StrictMono (x ∘ τ) := hτ
    have he := Tuple.unique_monotone hu.monotone hv.monotone
    have hinj : Function.Injective x := fun i j h => by
      apply σ.symm.injective
      apply hu.injective
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
    apply hστ
    exact Equiv.ext fun i => hinj (congrFun he i)
  have hCover : ∀ᵐ x ∂μ, x ∈ ⋃ σ : Equiv.Perm (Fin n), Rσ σ := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_labelledInteriorVolume_injective W n)] with x hx
    exact mem_iUnion.mpr ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
      (hx.comp (Tuple.sort x).injective)⟩
  have hPartition : μ = ∑ σ : Equiv.Perm (Fin n), μ.restrict (Rσ σ) := by
    calc
      μ = μ.restrict (⋃ σ : Equiv.Perm (Fin n), Rσ σ) :=
        (Measure.restrict_eq_self_of_ae_mem hCover).symm
      _ = _ := by rw [Measure.restrict_iUnion hDisjoint hRσ, Measure.sum_fintype]
  have hBranch (σ : Equiv.Perm (Fin n)) : (μ.restrict (Rσ σ)).map glue = (μ.restrict R).map glue := by
    have hComp : glue ∘ tuplePerm σ = glue := by
      funext x
      exact congrArg (fun z => η.add z) (ofTuple_tuplePerm σ x)
    calc
      _ = (μ.restrict (Rσ σ)).map (glue ∘ tuplePerm σ) := by rw [hComp]
      _ = ((μ.restrict (Rσ σ)).map (tuplePerm σ)).map glue :=
        (Measure.map_map hGlue (measurable_tuplePerm σ)).symm
      _ = ((μ.map (tuplePerm σ)).restrict R).map glue := by
        rw [Measure.restrict_map (measurable_tuplePerm σ) hR]
      _ = _ := by rw [show μ.map (tuplePerm σ) = μ from map_tuplePerm_withDensity β W hω σ]
  have hMap : μ.map glue = (n.factorial : ℝ≥0∞) • (μ.restrict R).map glue := by
    conv_lhs => rw [hPartition]
    rw [Measure.map_finset_sum hGlue.aemeasurable]
    simp_rw [hBranch, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  have hRest : μ.restrict R = (orderedInteriorVolume W n).withDensity (labelledGibbsWeight β ω) :=
    restrict_withDensity hR _
  change (((gibbsPartition β W n ω)⁻¹ • μ).map glue) = _
  rw [Measure.map_smul _ hGlue.aemeasurable, hMap, hRest,
    Measure.map_smul _ hGlue.aemeasurable, smul_smul, mul_comm]

/-- The ordered reference measure and density give the same disintegrated configuration law. -/
theorem goodExteriorLaw_eq_map_orderedDensity (β : ℝ) (W : BoundedRegion) (η : Configuration)
    (n : ℕ) {ω : ℝ → ℝ} (hω : Measurable ω) :
    goodExteriorLaw β W η n ω =
      ((orderedInteriorVolume W n).withDensity (orderedGibbsDensity β W n ω)).map
        (fun x => η.add (Configuration.ofTuple x)) := by
  rw [goodExteriorLaw_eq_map_ordered β W η n hω]
  congr 1
  exact (withDensity_smul _ (measurable_labelledGibbsWeight_fixedExterior β hω)).symm

private theorem ofTuple_inside {n : ℕ} (W : BoundedRegion) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ W.carrier) : Configuration.ofTuple x ∈ Configuration.Inside W.carrier := by
  change (∑ i, Measure.dirac (x i)) W.carrierᶜ = 0
  simp [Measure.finsetSum_apply, hx]

theorem restrict_glueTuple {n : ℕ} (W : BoundedRegion) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ W.carrier) :
    (η.add (Configuration.ofTuple x)).restrict W.carrier W.measurable = Configuration.ofTuple x := by
  apply Configuration.ext_measure
  change (η.measure + (Configuration.ofTuple x).measure).restrict W.carrier = _
  have hη0 : η.measure W.carrier = 0 := by simpa [Configuration.Inside] using hη
  rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hη0, zero_add,
    Measure.restrict_eq_self_of_ae_mem (ofTuple_inside W x hx)]

theorem exterior_glueTuple {n : ℕ} (W : BoundedRegion) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ W.carrier) :
    W.exterior (η.add (Configuration.ofTuple x)) = η := by
  apply Configuration.ext_measure
  change (η.measure + (Configuration.ofTuple x).measure).restrict W.carrierᶜ = _
  have hηae : ∀ᵐ x ∂η.measure, x ∈ W.carrierᶜ := by
    change η.measure (W.carrierᶜ)ᶜ = 0
    exact hη
  rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr (ofTuple_inside W x hx), add_zero,
    Measure.restrict_eq_self_of_ae_mem hηae]

/-- The Borel sorted coordinates invert gluing on the occupied increasing chamber. -/
theorem sortedCoordinates_restrict_glueTuple {n : ℕ} (W : BoundedRegion) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) (x : Fin n → ℝ)
    (hx : x ∈ orderedTupleSet n) (hW : ∀ i, x i ∈ W.carrier) :
    sortedCoordinates n ((η.add (Configuration.ofTuple x)).restrict W.carrier W.measurable) = x := by
  rw [restrict_glueTuple W η hη x hW, sortedCoordinates_ofTuple x hx]

end SineBetaTailTriviality

end
