module

public import SineBetaDLR.ExteriorGibbs
public import SineBetaDLR.ConfigurationVague

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaDLR

noncomputable section

def insertionInteraction (Λ : Window) (s : Set ℝ) (X ζ : Configuration) : ℝ :=
  ∫ x, ∫ y, logKernel (x-y) ∂(ζ.measure.restrict s) ∂(X.measure.restrict Λ.carrier)

/-- The difference between two insertions against a common remainder.
The first insertion is the destination and the second is the reference. -/
def insertionTailCutoff (Λ : Window) (p : ℕ) (X Y ζ : Configuration) : ℝ :=
  insertionInteraction Λ (cutoff p) X ζ - insertionInteraction Λ (cutoff p) Y ζ

theorem measurable_insertionTailCutoff (Λ : Window) (p : ℕ) :
    Measurable (fun a : Configuration × Configuration × Configuration =>
      insertionTailCutoff Λ p a.1 a.2.1 a.2.2) := by
  have hm := measurable_restricted_logInteraction Λ.carrier (cutoff p) Λ.measurable
    measurableSet_Icc Λ.bounded (Metric.isBounded_Icc _ _)
  exact (hm.comp (measurable_fst.prodMk measurable_snd.snd)).sub
    (hm.comp (measurable_snd.fst.prodMk measurable_snd.snd))

/-- The cutoff-limit cost has a jointly Borel version, finite on the
matched fibres where uniform move convergence is known. -/
def insertionTail (Λ : Window) (X Y ζ : Configuration) : EReal :=
  limsup (fun p : ℕ => (insertionTailCutoff Λ p X Y ζ : EReal)) atTop

theorem measurable_insertionTail (Λ : Window) :
    Measurable (fun a : Configuration × Configuration × Configuration =>
      insertionTail Λ a.1 a.2.1 a.2.2) :=
  Measurable.limsup fun p =>
    continuous_coe_real_ereal.measurable.comp (measurable_insertionTailCutoff Λ p)

/-- The bounded interior contribution from the common remainder. -/
def insertionInteriorDifference (Λ : Window) (X Y ζ : Configuration) : ℝ :=
  insertionInteraction Λ Λ.carrier X ζ - insertionInteraction Λ Λ.carrier Y ζ

/-- A finite-cutoff decomposition into the move difference and the bounded
interaction with the common interior remainder. -/
theorem insertionTailCutoff_eq_truncatedMove_sub (Λ : Window) (p : ℕ)
    {γ X Y ζ : Configuration} (hΛ : Λ.carrier ⊆ cutoff p)
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl) :
    insertionTailCutoff Λ p X Y ζ =
      truncatedMove Λ p (X.add (ζ.restrict Λ.carrier Λ.measurable)) γ -
      truncatedMove Λ p (Y.add (ζ.restrict Λ.carrier Λ.measurable)) γ +
      insertionInteriorDifference Λ X Y ζ := by
  let s := cutoff p \ Λ.carrier
  have hs : MeasurableSet s := measurableSet_Icc.diff Λ.measurable
  have hb : Bornology.IsBounded s := (Metric.isBounded_Icc _ _).subset sdiff_subset
  have hs' : s ⊆ Λ.carrierᶜ := fun _ hx => hx.2
  have hE := congrArg Configuration.measure hExt
  change ζ.measure.restrict Λ.carrierᶜ = γ.measure.restrict Λ.carrierᶜ at hE
  have hOut : ζ.measure.restrict s = γ.measure.restrict s := by
    rw [← Measure.restrict_restrict_of_subset hs', hE, Measure.restrict_restrict_of_subset hs']
  have hP : Λ.carrier ∪ s = cutoff p := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hΛ hx
      · exact hx.1
    · intro hx
      by_cases h : x ∈ Λ.carrier
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
  have hSplit : ζ.measure.restrict (cutoff p) =
      ζ.measure.restrict Λ.carrier + γ.measure.restrict s := by
    rw [← hP, Measure.restrict_union disjoint_sdiff_right hs, hOut]
  have hInter (A : Configuration) : insertionInteraction Λ (cutoff p) A ζ =
      insertionInteraction Λ Λ.carrier A ζ + insertionInteraction Λ s A γ := by
    unfold insertionInteraction
    rw [hSplit]
    simp_rw [integral_add_measure
      (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _)
      (γ.integrable_restrict_bounded hs hb _)]
    exact integral_add
      (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
      (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
  have hMove (A : Configuration) :
      truncatedMove Λ p (A.add (ζ.restrict Λ.carrier Λ.measurable)) γ =
        insertionInteraction Λ s A γ + insertionInteraction Λ s ζ γ -
          insertionInteraction Λ s γ γ := by
    unfold truncatedMove insertionInteraction
    change (∫ x, ∫ y, logKernel (x - y) ∂(γ.measure.restrict s)
      ∂((A.measure + ζ.measure.restrict Λ.carrier).restrict Λ.carrier)) -
      (∫ x, ∫ y, logKernel (x - y) ∂(γ.measure.restrict s) ∂(γ.measure.restrict Λ.carrier)) = _
    rw [Measure.restrict_add, Measure.restrict_restrict_of_subset (Subset.refl _),
      integral_add_measure
        (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
        (ζ.integrable_restrict_bounded Λ.measurable Λ.bounded _)]
  unfold insertionTailCutoff insertionInteriorDifference
  rw [hInter X, hInter Y, hMove X, hMove Y]
  ring

/-- Definition 2.2 alone gives cutoff convergence for the insertion difference
on every matched-count pair over a common remainder. -/
theorem IsMoveLimit.tendsto_insertionTailCutoff {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {X Y ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : X.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hY : Y.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    Tendsto (fun p => insertionTailCutoff Λ p X Y ζ) atTop
      (𝓝 (M (X.add (ζ.restrict Λ.carrier Λ.measurable)) -
        M (Y.add (ζ.restrict Λ.carrier Λ.measurable)) +
        insertionInteriorDifference Λ X Y ζ)) := by
  have hLimit (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
      Tendsto (fun p => truncatedMove Λ p A γ) atTop (𝓝 (M A)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hM ε hε] with p hp
    simpa only [Real.dist_eq] using hp.2.2 A hA
  refine (((hLimit _ hX).sub (hLimit _ hY)).add_const _).congr' ?_
  filter_upwards [hM 1 zero_lt_one] with p hp
  exact (insertionTailCutoff_eq_truncatedMove_sub Λ p hp.2.1 hExt).symm

theorem IsMoveLimit.insertionTail_eq {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {X Y ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : X.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hY : Y.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    insertionTail Λ X Y ζ =
      ((M (X.add (ζ.restrict Λ.carrier Λ.measurable)) -
        M (Y.add (ζ.restrict Λ.carrier Λ.measurable)) +
        insertionInteriorDifference Λ X Y ζ : ℝ) : EReal) :=
  (continuous_coe_real_ereal.continuousAt.tendsto.comp
    (hM.tendsto_insertionTailCutoff hExt hX hY)).limsup_eq

/-- The real limiting insertion differences add under successive matched
moves, with the same remainder and exterior throughout. -/
theorem IsMoveLimit.insertionTail_cocycle {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {X Y Z ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : X.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hY : Y.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hZ : Z.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    (insertionTail Λ X Y ζ).toReal + (insertionTail Λ Y Z ζ).toReal =
      (insertionTail Λ X Z ζ).toReal := by
  rw [hM.insertionTail_eq hExt hX hY, hM.insertionTail_eq hExt hY hZ,
    hM.insertionTail_eq hExt hX hZ]
  simp only [EReal.toReal_coe, insertionInteriorDifference]
  ring


private theorem insertionInteraction_add_left (Λ : Window) (s : Set ℝ)
    (A B C : Configuration) :
    insertionInteraction Λ s (A.add B) C =
      insertionInteraction Λ s A C + insertionInteraction Λ s B C := by
  unfold insertionInteraction
  change (∫ x, ∫ y, logKernel (x-y) ∂(C.measure.restrict s)
    ∂((A.measure + B.measure).restrict Λ.carrier)) = _
  rw [Measure.restrict_add, integral_add_measure
    (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
    (B.integrable_restrict_bounded Λ.measurable Λ.bounded _)]

private theorem insertionInteraction_add_right (Λ : Window) {s : Set ℝ}
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) (A B C : Configuration) :
    insertionInteraction Λ s A (B.add C) =
      insertionInteraction Λ s A B + insertionInteraction Λ s A C := by
  unfold insertionInteraction
  change (∫ x, ∫ y, logKernel (x-y) ∂((B.measure + C.measure).restrict s)
    ∂(A.measure.restrict Λ.carrier)) = _
  rw [Measure.restrict_add]
  simp_rw [integral_add_measure (B.integrable_restrict_bounded hs hb _)
    (C.integrable_restrict_bounded hs hb _)]
  exact integral_add
    (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
    (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)

private theorem insertionInteraction_swap (Λ : Window) (A B : Configuration) :
    insertionInteraction Λ Λ.carrier A B = insertionInteraction Λ Λ.carrier B A := by
  obtain ⟨a, ha⟩ := Configuration.exists_tuple_of_mem_fibre Λ.measurable
    (A.restrict_fibre Λ.measurable Λ.bounded)
  obtain ⟨b, hb⟩ := Configuration.exists_tuple_of_mem_fibre Λ.measurable
    (B.restrict_fibre Λ.measurable Λ.bounded)
  unfold insertionInteraction
  change (∫ x, ∫ y, logKernel (x - y) ∂(B.restrict Λ.carrier Λ.measurable).measure
    ∂(A.restrict Λ.carrier Λ.measurable).measure) =
    ∫ x, ∫ y, logKernel (x-y) ∂(A.restrict Λ.carrier Λ.measurable).measure
      ∂(B.restrict Λ.carrier Λ.measurable).measure
  rw [← ha, ← hb]
  simp_rw [Configuration.integral_ofTuple]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [logKernel, abs_sub_comm]

/-- The two ordered cross terms of the Hamiltonian give one interaction with
the common interior remainder. Simplicity is required only for the actual
configurations in the Hamiltonian. -/
theorem interiorHamiltonian_add_toReal_eq (Λ : Window) {A B : Configuration}
    (hA : A.Simple) (hB : B.Simple) (hAB : (A.add B).Simple) :
    (interiorHamiltonian Λ (A.add B)).toReal =
      (interiorHamiltonian Λ A).toReal + (interiorHamiltonian Λ B).toReal +
        insertionInteraction Λ Λ.carrier A B := by
  simp only [interiorHamiltonian, ite_eq_left hA, ite_eq_left hB, ite_eq_left hAB, EReal.toReal_coe]
  change (1 / 2 : ℝ) * insertionInteraction Λ Λ.carrier (A.add B) (A.add B) =
    (1 / 2 : ℝ) * insertionInteraction Λ Λ.carrier A A +
    (1 / 2 : ℝ) * insertionInteraction Λ Λ.carrier B B + insertionInteraction Λ Λ.carrier A B
  rw [insertionInteraction_add_left, insertionInteraction_add_right Λ Λ.measurable Λ.bounded,
    insertionInteraction_add_right Λ Λ.measurable Λ.bounded, insertionInteraction_swap Λ B A]
  ring

/-- The reference insertion of n coincident points at zero in DHLM (3.2).
An insertion cost uses the self Hamiltonian of the destination only. -/
def insertionOrigin (n : ℕ) : Configuration :=
  Configuration.ofTuple (fun _ : Fin n => (0 : ℝ))

theorem insertionOrigin_mem_fibre (Λ : Window) (hZero : 0 ∈ Λ.carrier) (n : ℕ) :
    insertionOrigin n ∈ Configuration.fibre Λ.carrier n :=
  ofTuple_mem_fibre _ (fun _ => hZero)

def anchoredInsertionCost (Λ : Window) (n : ℕ) (X ζ : Configuration) : ℝ :=
  (interiorHamiltonian Λ X).toReal + (insertionTail Λ X (insertionOrigin n) ζ).toReal

theorem measurable_anchoredInsertionCost (Λ : Window) (n : ℕ) :
    Measurable (fun a : Configuration × Configuration => anchoredInsertionCost Λ n a.1 a.2) := by
  have hMap : Measurable (fun a : Configuration × Configuration => (a.1, insertionOrigin n, a.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hH : Measurable (fun a : Configuration × Configuration =>
      (interiorHamiltonian Λ a.1).toReal) :=
    (measurable_interiorHamiltonian Λ).ereal_toReal.comp measurable_fst
  have hT : Measurable (fun a : Configuration × Configuration =>
      (insertionTail Λ a.1 (insertionOrigin n) a.2).toReal) :=
    ((measurable_insertionTail Λ).comp hMap).ereal_toReal
  exact hH.add hT

/-- In the DHLM Campbell calculation, subtracting the anchored insertion
cost removes all dependence on the marked insertion from H plus M. The
common remainder and exterior are kept fixed. -/
theorem IsMoveLimit.anchoredInsertion_weight_independent
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {n : ℕ} {X Y ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : X.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hY : Y.add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hO : (insertionOrigin n).add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hSX : X.Simple) (hSY : Y.Simple)
    (hSζ : (ζ.restrict Λ.carrier Λ.measurable).Simple)
    (hSXR : (X.add (ζ.restrict Λ.carrier Λ.measurable)).Simple)
    (hSYR : (Y.add (ζ.restrict Λ.carrier Λ.measurable)).Simple) :
    (interiorHamiltonian Λ (X.add (ζ.restrict Λ.carrier Λ.measurable))).toReal +
        M (X.add (ζ.restrict Λ.carrier Λ.measurable)) - anchoredInsertionCost Λ n X ζ =
      (interiorHamiltonian Λ (Y.add (ζ.restrict Λ.carrier Λ.measurable))).toReal +
        M (Y.add (ζ.restrict Λ.carrier Λ.measurable)) - anchoredInsertionCost Λ n Y ζ := by
  unfold anchoredInsertionCost
  rw [interiorHamiltonian_add_toReal_eq Λ hSX hSζ hSXR,
    interiorHamiltonian_add_toReal_eq Λ hSY hSζ hSYR,
    hM.insertionTail_eq hExt hX hO, hM.insertionTail_eq hExt hY hO]
  simp only [EReal.toReal_coe, insertionInteriorDifference]
  have hRest (A : Configuration) :
      insertionInteraction Λ Λ.carrier A (ζ.restrict Λ.carrier Λ.measurable) =
        insertionInteraction Λ Λ.carrier A ζ := by
    unfold insertionInteraction
    change (∫ x, ∫ y, logKernel (x-y) ∂((ζ.measure.restrict Λ.carrier).restrict Λ.carrier)
      ∂(A.measure.restrict Λ.carrier)) = _
    rw [Measure.restrict_restrict_of_subset (Subset.refl _)]
  rw [hRest X, hRest Y]
  ring


/-- The origin-anchored cutoff is the single integral of the sum of
log-kernel differences in DHLM (3.2). -/
theorem insertionTailCutoff_origin_eq_integral (Λ : Window) (p : ℕ)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hZero : 0 ∈ Λ.carrier)
    (ζ : Configuration) :
    insertionTailCutoff Λ p (Configuration.ofTuple x) (insertionOrigin n) ζ =
      ∫ y in cutoff p, ∑ i, (logKernel (x i - y) - logKernel y) ∂ζ.measure := by
  have hA := Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre x hx).1
  have hO := Measure.restrict_eq_self_of_ae_mem (insertionOrigin_mem_fibre Λ hZero n).1
  unfold insertionTailCutoff insertionInteraction
  rw [hA, hO, insertionOrigin]
  simp_rw [Configuration.integral_ofTuple, zero_sub, show ∀ y : ℝ, logKernel (-y) = logKernel y from
    fun y => by simp [logKernel, abs_neg]]
  rw [← Finset.sum_sub_distrib]
  have hI (f : ℝ → ℝ) : Integrable f (ζ.measure.restrict (cutoff p)) :=
    ζ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) f
  have hI' (i : Fin n) : Integrable (fun y => logKernel (x i - y) - logKernel y)
      (ζ.measure.restrict (cutoff p)) := hI _
  rw [integral_finsetSum _ (fun i _ => hI' i)]
  exact Finset.sum_congr rfl fun i _ => (integral_sub (hI _) (hI _)).symm

/-- Finiteness of the actual symmetric-cutoff tail from DHLM (3.2)
on the prescribed fibre. Integer cutoffs of radius k are cofinal among
the paper's integer cutoffs of full length p. -/
theorem IsMoveLimit.tendsto_anchoredInsertion_integral
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hZero : 0 ∈ Λ.carrier)
    {ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : (Configuration.ofTuple x).add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier))
    (hO : (insertionOrigin n).add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    Tendsto (fun k : ℕ => ∫ y in Icc (-(k : ℝ)) k,
      ∑ i, (logKernel (x i - y) - logKernel y) ∂ζ.measure) atTop
      (𝓝 (insertionTail Λ (Configuration.ofTuple x) (insertionOrigin n) ζ).toReal) := by
  have hScale : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have hLimit := (hM.tendsto_insertionTailCutoff hExt hX hO).comp hScale
  rw [hM.insertionTail_eq hExt hX hO, EReal.toReal_coe]
  refine hLimit.congr fun k => ?_
  rw [Function.comp_apply, insertionTailCutoff_origin_eq_integral Λ _ x hx hZero]
  have hCut : cutoff (2*k) = Icc (-(k : ℝ)) k := by
    simp only [cutoff, Nat.cast_mul, Nat.cast_ofNat]
    congr 1 <;> ring
  rw [hCut]


/-- Inserting the same number of points at zero preserves membership in
the full interior fibre, even when the anchor is not simple. -/
theorem insertionOrigin_add_mem_fibre_of_tuple (Λ : Window) {n k : ℕ}
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hZero : 0 ∈ Λ.carrier)
    (R : Configuration) (hX : (Configuration.ofTuple x).add R ∈ Configuration.fibre Λ.carrier k) :
    (insertionOrigin n).add R ∈ Configuration.fibre Λ.carrier k := by
  have hA := ofTuple_mem_fibre x hx
  have hO := insertionOrigin_mem_fibre Λ hZero n
  have hInside : (insertionOrigin n).measure Λ.carrierᶜ =
      (Configuration.ofTuple x).measure Λ.carrierᶜ := hO.1.trans hA.1.symm
  have hCount : (insertionOrigin n).measure Λ.carrier =
      (Configuration.ofTuple x).measure Λ.carrier := hO.2.trans hA.2.symm
  change ((insertionOrigin n).measure + R.measure) Λ.carrierᶜ = 0 ∧
    ((insertionOrigin n).measure + R.measure) Λ.carrier = (k : ℝ≥0∞)
  simp only [Measure.add_apply, hInside, hCount]
  exact hX

/-- The origin convention in DHLM (3.2) is automatically a legal move
once the original insertion is on the common remainder's matched fibre. -/
theorem IsMoveLimit.tendsto_anchoredInsertion_integral_of_tuple
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Λ.carrier) (hZero : 0 ∈ Λ.carrier)
    {ζ : Configuration}
    (hExt : ζ.restrict Λ.carrierᶜ Λ.measurable.compl =
      γ.restrict Λ.carrierᶜ Λ.measurable.compl)
    (hX : (Configuration.ofTuple x).add (ζ.restrict Λ.carrier Λ.measurable) ∈
      Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    Tendsto (fun k : ℕ => ∫ y in Icc (-(k : ℝ)) k,
      ∑ i, (logKernel (x i - y) - logKernel y) ∂ζ.measure) atTop
      (𝓝 (insertionTail Λ (Configuration.ofTuple x) (insertionOrigin n) ζ).toReal) :=
  hM.tendsto_anchoredInsertion_integral x hx hZero hExt hX
    (insertionOrigin_add_mem_fibre_of_tuple Λ x hx hZero _ hX)

end
end SineBetaDLR
end
