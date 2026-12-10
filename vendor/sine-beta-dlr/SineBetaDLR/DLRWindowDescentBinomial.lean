module

public import SineBetaDLR.RigidityBinomialMark
public import SineBetaDLR.ConfigurationLaws

/-! # The fixed-count binomial split on a nested Borel window -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The middle reference allows a Lebesgue-null middle region without
inventing a positive-volume window or excluding the empty sector. -/
def windowDescentMiddleReference (U S : Window) (k : ℕ) : Measure Configuration :=
  (independentCoordinates k ((uniformOn U.carrier).restrict S.carrierᶜ)).map Configuration.ofTuple

instance windowDescentMiddleReference_finite (U S : Window) (k : ℕ) :
    IsFiniteMeasure (windowDescentMiddleReference U S k) := by
  unfold windowDescentMiddleReference independentCoordinates
  infer_instance

theorem ae_windowDescentMiddleReference_fibre (U S : Window) (k : ℕ) :
    ∀ᵐ B ∂windowDescentMiddleReference U S k,
      B ∈ Configuration.fibre (U.carrier \ S.carrier) k := by
  let μ := (uniformOn U.carrier).restrict S.carrierᶜ
  have hμ : ∀ᵐ x ∂μ, x ∈ U.carrier \ S.carrier :=
    (ae_restrict_of_ae (ae_uniformOn_mem U)).and (ae_restrict_mem S.measurable.compl)
  have hTuple : ∀ᵐ x ∂independentCoordinates k μ, ∀ i, x i ∈ U.carrier \ S.carrier :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually hμ)
  unfold windowDescentMiddleReference
  rw [ae_map_iff (p := fun B => B ∈ Configuration.fibre (U.carrier \ S.carrier) k)
    (Configuration.measurable_ofTuple k).aemeasurable
    (Configuration.measurableSet_fibre (U.measurable.diff S.measurable) k)]
  exact hTuple.mono (fun x hx => ofTuple_mem_fibre x hx)

theorem ae_windowDescentMiddleReference_simple (U S : Window) (k : ℕ) :
    ∀ᵐ B ∂windowDescentMiddleReference U S k, B.Simple := by
  have hLeb : independentCoordinates k ((uniformOn U.carrier).restrict S.carrierᶜ) ≪
      independentCoordinates k (uniformOn U.carrier) := by
    unfold independentCoordinates
    rw [← Measure.restrict_pi_pi]
    exact Measure.absolutelyContinuous_restrict
  unfold windowDescentMiddleReference
  change ∀ᵐ B ∂(independentCoordinates k ((uniformOn U.carrier).restrict S.carrierᶜ)).map
    Configuration.ofTuple, B.Simple
  rw [ae_map_iff (Configuration.measurable_ofTuple k).aemeasurable Configuration.measurableSet_simple]
  exact hLeb.ae_le ((ae_independentCoordinates_injective k (uniformOn U.carrier)).mono
    (fun x hx => ofTuple_simple_of_injective x hx))

/-- Scaled reference of the subwindow as a restriction of the enclosing
uniform measure. -/
def windowDescentReferenceMass (U S : Window) : ℝ≥0∞ :=
  (volume U.carrier)⁻¹ * volume S.carrier

private theorem uniformOn_restrict_subwindow {U S : Window} (hSU : S.carrier ⊆ U.carrier) :
    (uniformOn U.carrier).restrict S.carrier =
      windowDescentReferenceMass U S • uniformOn S.carrier := by
  unfold uniformOn windowDescentReferenceMass
  rw [Measure.restrict_smul, Measure.restrict_restrict S.measurable,
    inter_eq_left.mpr hSU, smul_smul, mul_assoc,
    ENNReal.mul_inv_cancel S.volume_pos.ne' S.bounded.measure_lt_top.ne, mul_one]

private theorem independentCoordinates_const_smul (j : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    independentCoordinates j (c • μ) = c ^ j • independentCoordinates j μ := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩
  unfold independentCoordinates
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem binomial_restrict_subwindow {U S : Window} (hSU : S.carrier ⊆ U.carrier) (j : ℕ) :
    (independentCoordinates j ((uniformOn U.carrier).restrict S.carrier)).map
        Configuration.ofTuple = windowDescentReferenceMass U S ^ j • binomial S j := by
  have hc : windowDescentReferenceMass U S ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr U.volume_pos.ne') S.bounded.measure_lt_top.ne
  rw [uniformOn_restrict_subwindow hSU, independentCoordinates_const_smul _ _ hc,
    Measure.map_smul _ (Configuration.measurable_ofTuple j).aemeasurable, binomial]

/-- Number of labels assigned to the inner window. -/
def windowDescentInnerCount {n : ℕ} (a : Finset (Fin n)) : ℕ :=
  Fintype.card {i : Fin n // i ∈ a}

/-- Number of labels assigned to the middle region. -/
def windowDescentMiddleCount {n : ℕ} (a : Finset (Fin n)) : ℕ :=
  Fintype.card {i : Fin n // i ∉ a}

private def windowDescentLabelEquiv {n : ℕ} (a : Finset (Fin n)) :
    Fin (windowDescentInnerCount a) ⊕ Fin (windowDescentMiddleCount a) ≃ Fin n :=
  (Equiv.sumCongr (Fintype.equivFin {i : Fin n // i ∈ a}).symm
    (Fintype.equivFin {i : Fin n // i ∉ a}).symm).trans (Equiv.sumCompl (fun i => i ∈ a))

theorem windowDescent_count_labels {n : ℕ} (a : Finset (Fin n)) :
    windowDescentInnerCount a + windowDescentMiddleCount a = n := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (windowDescentLabelEquiv a)

private theorem windowDescentLabelEquiv_inl {n : ℕ} (a : Finset (Fin n))
    (i : Fin (windowDescentInnerCount a)) : windowDescentLabelEquiv a (.inl i) ∈ a :=
  ((Fintype.equivFin {i : Fin n // i ∈ a}).symm i).2

private theorem windowDescentLabelEquiv_inr {n : ℕ} (a : Finset (Fin n))
    (i : Fin (windowDescentMiddleCount a)) : windowDescentLabelEquiv a (.inr i) ∉ a :=
  ((Fintype.equivFin {i : Fin n // i ∉ a}).symm i).2

private def windowDescentLabelSet {n : ℕ} (S : Window) (a : Finset (Fin n)) (i : Fin n) : Set ℝ :=
  if i ∈ a then S.carrier else S.carrierᶜ

private def windowDescentLabelBox {n : ℕ} (S : Window) (a : Finset (Fin n)) : Set (Fin n → ℝ) :=
  univ.pi (windowDescentLabelSet S a)

private theorem measurableSet_windowDescentLabelBox {n : ℕ} (S : Window) (a : Finset (Fin n)) :
    MeasurableSet (windowDescentLabelBox S a) := by
  apply MeasurableSet.univ_pi
  intro i
  by_cases h : i ∈ a
  · simpa only [windowDescentLabelSet, ite_eq_left h] using S.measurable
  · simpa only [windowDescentLabelSet, ite_eq_right h] using S.measurable.compl

private theorem pairwiseDisjoint_windowDescentLabelBox (S : Window) (n : ℕ) :
    Pairwise (fun a b : Finset (Fin n) =>
      Disjoint (windowDescentLabelBox S a) (windowDescentLabelBox S b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  apply hab
  ext i
  have ha := mem_univ_pi.mp hxa i
  have hb := mem_univ_pi.mp hxb i
  by_cases hai : i ∈ a <;> by_cases hbi : i ∈ b <;>
    simp only [windowDescentLabelSet, hai, hbi, mem_compl_iff, ite_true, ite_false] at ha hb ⊢
  · exact (hb ha).elim
  · exact (ha hb).elim

private theorem iUnion_windowDescentLabelBox (S : Window) (n : ℕ) :
    (⋃ a : Finset (Fin n), windowDescentLabelBox S a) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  refine ⟨Finset.univ.filter (fun i => x i ∈ S.carrier), mem_univ_pi.mpr ?_⟩
  intro i
  by_cases hi : x i ∈ S.carrier <;> simp [windowDescentLabelSet, hi]

private def windowDescentConfigurationSplit {n : ℕ} (a : Finset (Fin n))
    (x : Fin n → ℝ) : Configuration × Configuration :=
  let e := windowDescentLabelEquiv a
  (Configuration.ofTuple (fun i => x (e (.inl i))),
    Configuration.ofTuple (fun i => x (e (.inr i))))

private theorem measurable_windowDescentConfigurationSplit {n : ℕ} (a : Finset (Fin n)) :
    Measurable (windowDescentConfigurationSplit a) :=
  ((Configuration.measurable_ofTuple _).comp
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply (windowDescentLabelEquiv a (.inl i))))).prodMk
  ((Configuration.measurable_ofTuple _).comp
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply (windowDescentLabelEquiv a (.inr i)))))

private theorem add_windowDescentConfigurationSplit {n : ℕ} (a : Finset (Fin n))
    (x : Fin n → ℝ) : (windowDescentConfigurationSplit a x).1.add
      (windowDescentConfigurationSplit a x).2 = Configuration.ofTuple x := by
  let e := windowDescentLabelEquiv a
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (x (e (.inl i)))) + (∑ j, Measure.dirac (x (e (.inr j)))) =
    ∑ k, Measure.dirac (x k)
  rw [← Fintype.sum_sum_type (fun i => Measure.dirac (x (e i)))]
  exact Equiv.sum_comp e (fun k => Measure.dirac (x k))

private theorem map_windowDescentLabelBox {n : ℕ} {U S : Window} (hSU : S.carrier ⊆ U.carrier)
    (a : Finset (Fin n)) :
    ((independentCoordinates n (uniformOn U.carrier)).restrict (windowDescentLabelBox S a)).map
      (windowDescentConfigurationSplit a) =
    windowDescentReferenceMass U S ^ windowDescentInnerCount a •
      (binomial S (windowDescentInnerCount a)).prod
        (windowDescentMiddleReference U S (windowDescentMiddleCount a)) := by
  let j := windowDescentInnerCount a
  let k := windowDescentMiddleCount a
  let μ := fun i : Fin n => (uniformOn U.carrier).restrict (windowDescentLabelSet S a i)
  let e := windowDescentLabelEquiv a
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin j ⊕ Fin k => ℝ) e.symm
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)
  let conf : ((Fin j → ℝ) × (Fin k → ℝ)) → Configuration × Configuration :=
    Prod.map Configuration.ofTuple Configuration.ofTuple
  have hConf : Measurable conf :=
    (Configuration.measurable_ofTuple j).prodMap (Configuration.measurable_ofTuple k)
  have hReindex : MeasurePreserving reindex (Measure.pi μ) (Measure.pi (fun i => μ (e i))) := by
    simpa only [Equiv.apply_symm_apply] using
      (measurePreserving_piCongrLeft (fun i => μ (e i)) e.symm)
  have hSplit : MeasurePreserving split (Measure.pi (fun i => μ (e i)))
      ((Measure.pi (fun i => μ (e (.inl i)))).prod (Measure.pi (fun i => μ (e (.inr i))))) :=
    measurePreserving_sumPiEquivProdPi (fun i => μ (e i))
  have hEq : windowDescentConfigurationSplit a = conf ∘ (split ∘ reindex) := by
    funext x
    have hx (i : Fin j ⊕ Fin k) : reindex x i = x (e i) := by
      simpa only [reindex, Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin j ⊕ Fin k => ℝ) e.symm x (e i))
    change (Configuration.ofTuple (fun i => x (e (.inl i))),
       Configuration.ofTuple (fun i => x (e (.inr i)))) =
      (Configuration.ofTuple (fun i => reindex x (.inl i)),
       Configuration.ofTuple (fun i => reindex x (.inr i)))
    simp only [hx]
    rfl
  have hIn : (fun i : Fin j => μ (e (.inl i))) =
      fun _ => (uniformOn U.carrier).restrict S.carrier := by
    funext i
    simp [μ, e, windowDescentLabelSet, windowDescentLabelEquiv_inl]
  have hOut : (fun i : Fin k => μ (e (.inr i))) =
      fun _ => (uniformOn U.carrier).restrict S.carrierᶜ := by
    funext i
    simp [μ, e, windowDescentLabelSet, windowDescentLabelEquiv_inr]
  change ((Measure.pi (fun _ : Fin n => uniformOn U.carrier)).restrict
    (univ.pi (windowDescentLabelSet S a))).map (windowDescentConfigurationSplit a) = _
  rw [Measure.restrict_pi_pi, hEq, ← Measure.map_map hConf (hSplit.comp hReindex).measurable,
    (hSplit.comp hReindex).map_eq, hIn, hOut]
  change ((independentCoordinates j ((uniformOn U.carrier).restrict S.carrier)).prod
    (independentCoordinates k ((uniformOn U.carrier).restrict S.carrierᶜ))).map
      (Prod.map Configuration.ofTuple Configuration.ofTuple) = _
  let _ : IsFiniteMeasure (independentCoordinates k ((uniformOn U.carrier).restrict S.carrierᶜ)) := by
    unfold independentCoordinates
    infer_instance
  rw [← Measure.map_prod_map _ _ (Configuration.measurable_ofTuple j) (Configuration.measurable_ofTuple k),
    binomial_restrict_subwindow hSU]
  change ((windowDescentReferenceMass U S ^ j) • binomial S j).prod
    (windowDescentMiddleReference U S k) = _
  rw [Measure.prod_smul_left]

/-- The labelled partition gives a sum over exact inner/middle count sectors.
Using the raw middle reference covers null shells and empty sectors uniformly. -/
theorem binomial_windowDescent_split {U S : Window} (hSU : S.carrier ⊆ U.carrier) (n : ℕ) :
    binomial U n = ∑ a : Finset (Fin n),
      windowDescentReferenceMass U S ^ windowDescentInnerCount a •
        ((binomial S (windowDescentInnerCount a)).prod
          (windowDescentMiddleReference U S (windowDescentMiddleCount a))).map
            (fun p : Configuration × Configuration => p.1.add p.2) := by
  let μ := independentCoordinates n (uniformOn U.carrier)
  have hμ : μ = ∑ a : Finset (Fin n), μ.restrict (windowDescentLabelBox S a) := by
    calc
      μ = μ.restrict (⋃ a : Finset (Fin n), windowDescentLabelBox S a) := by
        rw [iUnion_windowDescentLabelBox, Measure.restrict_univ]
      _ = _ := by
        rw [Measure.restrict_iUnion (pairwiseDisjoint_windowDescentLabelBox S n)
          (measurableSet_windowDescentLabelBox S), Measure.sum_fintype]
  change μ.map Configuration.ofTuple = _
  conv_lhs => rw [hμ]
  rw [Measure.map_finset_sum (Configuration.measurable_ofTuple n).aemeasurable]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [← show (fun p : Configuration × Configuration => p.1.add p.2) ∘
    windowDescentConfigurationSplit a = Configuration.ofTuple from
      funext (add_windowDescentConfigurationSplit a)]
  rw [← Measure.map_map Configuration.measurable_add (measurable_windowDescentConfigurationSplit a),
    map_windowDescentLabelBox hSU, Measure.map_smul _ Configuration.measurable_add.aemeasurable]

end
end SineBetaDLR
end
