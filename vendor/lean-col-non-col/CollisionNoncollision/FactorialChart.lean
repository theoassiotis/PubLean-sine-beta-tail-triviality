module

public import CollisionNoncollision.Configuration
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.Kernel.Basic

/-! Ordered factorial measures in finite labelled charts, as used in (1.5),
(1.6), (2.4), and (2.11). Particle indices distinguish repetitions. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

local notation "ofTuple" => SineBetaDLR.Configuration.ofTuple

theorem count_ofTuple_singleton {n : ℕ} (y : Tuple n) (x : ℝ) :
    (ofTuple y).count {x} = Nat.card {i : Fin n // y i = x} := by
  classical
  have h := (ofTuple y).measure_eq_count (measurableSet_singleton x) (Bornology.isBounded_singleton)
  have he : (ofTuple y).measure {x} = (Nat.card {i : Fin n // y i = x} : ℝ≥0∞) := by
    change (∑ i, Measure.dirac (y i)) {x} = _
    rw [Measure.finsetSum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y i = x <;> simp [Measure.dirac_apply', hi]
  exact_mod_cast h.symm.trans he

private def particleSigmaEquiv (θ : Configuration) :
    Particle θ ≃ Σ x : ℝ, Fin (θ.count {x}) where
  toFun i := ⟨i.val.1, ⟨i.val.2, i.property⟩⟩
  invFun x := ⟨(x.1, x.2.val), x.2.isLt⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

/-- Match each canonical particle label of a finite configuration with one tuple
index by matching the finite fibres at each position. -/
private def particleTupleEquiv {n : ℕ} (y : Tuple n) : Particle (ofTuple y) ≃ Fin n :=
  (particleSigmaEquiv (ofTuple y)).trans
    ((Equiv.sigmaCongrRight (fun x =>
      (finCongr (count_ofTuple_singleton y x)).trans
        (Finite.equivFin {i : Fin n // y i = x}).symm)).trans (Equiv.sigmaFiberEquiv y))

private theorem position_particleTupleEquiv {n : ℕ} (y : Tuple n) (i : Particle (ofTuple y)) :
    y (particleTupleEquiv y i) = position i := by
  exact (((Equiv.sigmaCongrRight (fun x =>
      (finCongr (count_ofTuple_singleton y x)).trans
        (Finite.equivFin {i : Fin n // y i = x}).symm))
    (particleSigmaEquiv (ofTuple y) i)).2).property

private theorem position_cast_particle {θ η : Configuration} (h : θ = η) (i : Particle θ) :
    position (Equiv.cast (congrArg Particle h) i) = position i := by
  cases h
  rfl

/-- Two finite enumerations of the same counting measure differ by a bijection
of labels, even when several labels have the same position. -/
theorem exists_equiv_of_ofTuple_eq {n m : ℕ} (u : Tuple n) (v : Tuple m)
    (h : ofTuple u = ofTuple v) : ∃ e : Fin m ≃ Fin n, v = u ∘ e := by
  let e₀ := Equiv.cast (congrArg Particle h.symm)
  let e := (particleTupleEquiv v).symm.trans (e₀.trans (particleTupleEquiv u))
  refine ⟨e, ?_⟩
  funext i
  change v i = u (particleTupleEquiv u (e₀ ((particleTupleEquiv v).symm i)))
  let j := (particleTupleEquiv v).symm i
  calc
    v i = v (particleTupleEquiv v j) := by simp [j]
    _ = position j := position_particleTupleEquiv v j
    _ = position (e₀ j) := (position_cast_particle h.symm j).symm
    _ = u (particleTupleEquiv u (e₀ j)) := (position_particleTupleEquiv u (e₀ j)).symm

/-- The factorial measure of a labelled tuple sums one Dirac mass for each ordered
injection into its index set. Equal tuple coordinates may give identical Dirac masses. -/
theorem factorialMeasure_ofTuple {n : ℕ} (y : Tuple n) (k : ℕ) :
    factorialMeasure (ofTuple y) k =
      Measure.sum (fun i : Fin k ↪ Fin n => Measure.dirac (y ∘ i)) := by
  unfold factorialMeasure
  let e := (Equiv.refl (Fin k)).embeddingCongr (particleTupleEquiv y)
  rw [← Measure.sum_comp_equiv e]
  congr 1
  funext i
  congr 1
  funext j
  exact (position_particleTupleEquiv y (i j)).symm

private theorem count_restrict_singleton (θ : Configuration) {U : Set ℝ}
    (hU : MeasurableSet U) (x : ℝ) :
    (θ.restrict U hU).count {x} = if x ∈ U then θ.count {x} else 0 := by
  classical
  unfold SineBetaDLR.Configuration.count
  have hr : (θ.restrict U hU).measure {x} = θ.measure ({x} ∩ U) :=
    Measure.restrict_apply (measurableSet_singleton x)
  rw [hr]
  by_cases hx : x ∈ U
  · simp [hx, singleton_inter_of_mem hx]
  · simp [hx, singleton_inter_eq_empty.mpr hx]

private def particleRestrictEquiv (θ : Configuration) (U : Set ℝ) (hU : MeasurableSet U) :
    Particle (θ.restrict U hU) ≃ {i : Particle θ // position i ∈ U} where
  toFun i :=
    have hi : i.val.1 ∈ U := by
      by_contra hn
      have h := i.property
      rw [count_restrict_singleton θ hU, ite_eq_right hn] at h
      exact Nat.not_lt_zero _ h
    ⟨⟨i.val, by
      have h := i.property
      rw [count_restrict_singleton θ hU, ite_eq_left hi] at h
      exact h⟩, hi⟩
  invFun i := ⟨i.val.val, by
    have hi : i.val.val.1 ∈ U := i.property
    rw [count_restrict_singleton θ hU, ite_eq_left hi]
    exact i.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def restrictEmbeddingEquiv (θ : Configuration) (U : Set ℝ) (hU : MeasurableSet U)
    (k : ℕ) :
    (Fin k ↪ Particle (θ.restrict U hU)) ≃
      {i : Fin k ↪ Particle θ // position ∘ i ∈ Set.pi univ (fun _ => U)} :=
  ((Equiv.refl _).embeddingCongr (particleRestrictEquiv θ U hU)).trans {
    toFun i := ⟨i.trans (Function.Embedding.subtype _), fun j _ => (i j).property⟩
    invFun i := ⟨fun j => ⟨i.val j, i.property j (mem_univ j)⟩,
      fun _ _ h => i.val.injective (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/-- Restricting the factorial measure to (U^k) keeps exactly the tuples whose
particle indices lie in the restricted configuration. -/
theorem factorialMeasure_restrict (θ : Configuration) {U : Set ℝ} (hU : MeasurableSet U)
    (k : ℕ) :
    (factorialMeasure θ k).restrict (Set.pi univ (fun _ => U)) =
      factorialMeasure (θ.restrict U hU) k := by
  classical
  let A : Set (Tuple k) := Set.pi univ (fun _ => U)
  let P : (Fin k ↪ Particle θ) → Prop := fun i => position ∘ i ∈ A
  let m : {i // P i} → Measure (Tuple k) := fun i => Measure.dirac (position ∘ i.val)
  let e := restrictEmbeddingEquiv θ U hU k
  have he : m ∘ e = fun i : Fin k ↪ Particle (θ.restrict U hU) =>
      Measure.dirac (position ∘ i) := by
    rfl
  change (factorialMeasure θ k).restrict A = _
  rw [factorialMeasure, factorialMeasure, ← he, Measure.sum_comp_equiv,
    Measure.restrict_sum _ (MeasurableSet.univ_pi fun _ => hU),
    ← Measure.sum_extend_zero (Subtype.val_injective (p := P)) m]
  congr 1
  funext i
  by_cases hi : P i
  · have hix : position ∘ i ∈ A := hi
    rw [restrict_dirac, ite_eq_left hix]
    exact ((Subtype.val_injective (p := P)).extend_apply m 0 ⟨i, hi⟩).symm
  · have hix : position ∘ i ∉ A := hi
    rw [restrict_dirac, ite_eq_right hix]
    exact (Function.extend_apply' m (fun _ : Fin k ↪ Particle θ => (0 : Measure (Tuple k))) i (fun ⟨j, hj⟩ => hi (hj ▸ j.property))).symm

theorem ofTuple_comp_equiv {n m : ℕ} (y : Tuple n) (e : Fin m ≃ Fin n) :
    ofTuple (y ∘ e) = ofTuple y :=
  SineBetaDLR.Configuration.ext_measure (Equiv.sum_comp e (fun i => Measure.dirac (y i)))

private theorem list_count_ofTuple {n : ℕ} (u : Tuple n) (x : ℝ) :
    (List.ofFn u).count x = (ofTuple u).count {x} := by
  classical
  rw [count_ofTuple_singleton, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  change (Finset.univ.filter (fun i => x = u i)).card = _
  simp only [eq_comm]

private abbrev NondecreasingTuple (n : ℕ) := {u : Tuple n // Monotone u}

private instance (n : ℕ) : StandardBorelSpace (NondecreasingTuple n) := by
  have h : MeasurableSet {u : Tuple n | Monotone u} := by
    simp only [Monotone, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact h.standardBorel

private theorem orderedTupleEmbedding (n : ℕ) :
    MeasurableEmbedding (fun u : NondecreasingTuple n => ofTuple u.val) := by
  have hm : Measurable (fun u : NondecreasingTuple n => ofTuple u.val) :=
    (SineBetaDLR.Configuration.measurable_ofTuple n).comp measurable_subtype_coe
  refine hm.measurableEmbedding ?_
  intro u v huv
  change ofTuple u.val = ofTuple v.val at huv
  apply Subtype.ext
  apply List.ofFn_injective
  have hp : (List.ofFn u.val).Perm (List.ofFn v.val) := List.perm_iff_count.mpr fun x => by
    rw [list_count_ofTuple, list_count_ofTuple, huv]
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ ?_ hp
  · exact List.pairwise_ofFn.mpr (fun _ _ hij => u.property hij.le)
  · exact List.pairwise_ofFn.mpr (fun _ _ hij => v.property hij.le)

private instance (n : ℕ) : Nonempty (NondecreasingTuple n) :=
  ⟨⟨fun _ => 0, monotone_const⟩⟩

/-- Measurable extraction of sorted finite coordinates, allowing repeated entries. -/
@[no_expose] def orderedCoordinates (n : ℕ) (θ : Configuration) : Tuple n :=
  ((orderedTupleEmbedding n).invFun θ).val

theorem measurable_orderedCoordinates (n : ℕ) : Measurable (orderedCoordinates n) :=
  measurable_subtype_coe.comp (orderedTupleEmbedding n).measurable_invFun

theorem ofTuple_orderedCoordinates {U : Set ℝ} (hU : MeasurableSet U)
    {θ : Configuration} {n : ℕ} (hθ : θ ∈ SineBetaDLR.Configuration.fibre U n) :
    ofTuple (orderedCoordinates n θ) = θ := by
  obtain ⟨x, hx⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre hU hθ
  let y : Tuple n := fun i => (x i : ℝ)
  let u : NondecreasingTuple n := ⟨y ∘ _root_.Tuple.sort y, _root_.Tuple.monotone_sort y⟩
  have hu : ofTuple u.val = θ := (ofTuple_comp_equiv y (_root_.Tuple.sort y)).trans hx
  rw [← hu]
  change ofTuple (((orderedTupleEmbedding n).invFun (ofTuple u.val)).val) = _
  rw [(orderedTupleEmbedding n).leftInverse_invFun u]

/-- Formula (1.5) or (1.6) restricted to a finite window, prior to expectation. -/
theorem lintegral_factorialMeasure_window (θ : Configuration) (r : ℝ) (k : ℕ)
    (f : Tuple k → ℝ≥0∞) :
    (∫⁻ x in windowTuples r k, f x ∂(factorialMeasure θ k)) =
      ∑' i : Fin k ↪ Fin (θ.count (window r)),
        f (orderedCoordinates (θ.count (window r)) (interior r θ) ∘ i) := by
  have hθ := θ.restrict_fibre (measurableSet_window r) (Metric.isBounded_Ioo (-r) r)
  have ho : ofTuple (orderedCoordinates (θ.count (window r)) (interior r θ)) = interior r θ :=
    ofTuple_orderedCoordinates (measurableSet_window r) hθ
  change (∫⁻ x, f x ∂((factorialMeasure θ k).restrict (windowTuples r k))) = _
  rw [windowTuples, factorialMeasure_restrict θ (measurableSet_window r)]
  change (∫⁻ x, f x ∂(factorialMeasure (interior r θ) k)) = _
  have he := (congrArg (fun ξ => factorialMeasure ξ k) ho.symm).trans
    (factorialMeasure_ofTuple _ _)
  rw [he, lintegral_sum_measure]
  simp only [lintegral_dirac]

private theorem measurable_lintegral_factorialMeasure_window (r : ℝ) (k : ℕ)
    {f : Tuple k → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun θ : Configuration => ∫⁻ x in windowTuples r k, f x ∂(factorialMeasure θ k)) := by
  let g (n : ℕ) (θ : Configuration) :=
    ∑' i : Fin k ↪ Fin n, f (orderedCoordinates n (interior r θ) ∘ i)
  have hg (n : ℕ) : Measurable (g n) := by
    have hcoord : Measurable (fun θ => orderedCoordinates n (interior r θ)) :=
      (measurable_orderedCoordinates n).comp
        (SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r))
    unfold g
    simp only [tsum_fintype]
    exact Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply (i j)).comp hcoord))
  simp_rw [lintegral_factorialMeasure_window]
  change Measurable (fun θ => g (θ.count (window r)) θ)
  intro A hA
  have he : (fun θ => g (θ.count (window r)) θ) ⁻¹' A =
      ⋃ n : ℕ, ((fun θ : Configuration => θ.count (window r)) ⁻¹' {n}) ∩ (g n ⁻¹' A) := by
    ext θ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    ((SineBetaDLR.Configuration.measurable_count (measurableSet_window r))
      (measurableSet_singleton n)).inter (hg n hA)

/-- The expectation in the factorial correlation identities is a measurable
integral, by finite enumeration on increasing windows. -/
theorem measurable_lintegral_factorialMeasure (k : ℕ) {f : Tuple k → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun θ : Configuration => ∫⁻ x, f x ∂(factorialMeasure θ k)) := by
  let V (n : ℕ) := windowTuples ((n : ℝ) + 1) k
  have hv : Monotone V := by
    intro m n hmn x hx i hi
    have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hxi := hx i hi
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hunion : (⋃ n, V n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, |x i|)
    refine mem_iUnion.mpr ⟨n, fun i _ => ?_⟩
    have hi : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    change -(↑n + 1 : ℝ) < x i ∧ x i < (↑n + 1 : ℝ)
    exact abs_lt.mp (by linarith)
  have he (θ : Configuration) : (∫⁻ x, f x ∂(factorialMeasure θ k)) =
      ⨆ n, ∫⁻ x in V n, f x ∂(factorialMeasure θ k) := by
    rw [← setLIntegral_iUnion_of_directed f hv.directed_le, hunion, Measure.restrict_univ]
  simp_rw [he]
  exact Measurable.iSup fun n => measurable_lintegral_factorialMeasure_window ((n : ℝ) + 1) k hf

/-- The ordered factorial measures of (1.5) and (1.6) form a measurable kernel. -/
@[no_expose] def factorialKernel (k : ℕ) : ProbabilityTheory.Kernel Configuration (Tuple k) where
  toFun θ := factorialMeasure θ k
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [← lintegral_indicator_one hA]
    exact measurable_lintegral_factorialMeasure k (measurable_const.indicator hA)

end

end CollisionNoncollision

end
