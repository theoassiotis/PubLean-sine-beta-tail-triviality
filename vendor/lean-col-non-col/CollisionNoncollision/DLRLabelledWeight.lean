module

public import CollisionNoncollision.SubcriticalDensityBounds
public import SineBetaDLR.ExteriorNormalization

                                                                   
                                                                        
                                                                      
                                                                       
                                                                         

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- Ordinary labelled Lebesgue measure on a finite DLR window. -/
def dlrLabelledVolume (Λ : Window) (n : ℕ) : Measure (Tuple n) :=
  (volume : Measure (Tuple n)).restrict (univ.pi fun _ : Fin n => Λ.carrier)

theorem independentCoordinates_uniformOn_eq_dlrLabelledVolume (Λ : Window) (n : ℕ) :
    independentCoordinates n (SineBetaDLR.uniformOn Λ.carrier) =
      ((volume Λ.carrier)⁻¹ ^ n) • dlrLabelledVolume Λ n := by
  let : IsProbabilityMeasure (SineBetaDLR.uniformOn Λ.carrier) := uniformOn_probability Λ
  rw [dlrLabelledVolume]
  change Measure.pi (fun _ : Fin n => SineBetaDLR.uniformOn Λ.carrier) =
    ((volume Λ.carrier)⁻¹ ^ n) •
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi fun _ => Λ.carrier)
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [SineBetaDLR.uniformOn, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  simp

private theorem map_withDensity_comp_of_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {f : X → Y}
    (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ f)).map f = (ν.map f).withDensity g := by
  have hmap : MeasurePreserving f ν (ν.map f) := ⟨hf, rfl⟩
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA]
  exact hmap.setLIntegral_comp_preimage hA hg

/-- The ordinary labelled weight of the exterior Gibbs kernel, before
the paper's inverse-factorial normalization is introduced. -/
theorem exteriorGibbsKernel_eq_dlrLabelledWeight (β : ℝ) (Λ : Window)
    (refs : ℕ → Configuration) {N : Configuration → ℕ} (hN : Measurable N) (η : Configuration)
    (hZ : 0 < exteriorPartition β Λ refs N η ∧ exteriorPartition β Λ refs N η < ⊤) :
    exteriorGibbsKernel β Λ refs hN η =
      ((dlrLabelledVolume Λ (N η)).withDensity (fun x =>
        (exteriorPartition β Λ refs N η)⁻¹ * ((volume Λ.carrier)⁻¹ ^ (N η)) *
          exteriorWeight β Λ refs N η (Configuration.ofTuple x))).map Configuration.ofTuple := by
  let g := exteriorWeight β Λ refs N η
  let f := @Configuration.ofTuple (N η)
  let ν := dlrLabelledVolume Λ (N η)
  let c := (exteriorPartition β Λ refs N η)⁻¹ * ((volume Λ.carrier)⁻¹ ^ (N η))
  have hf := Configuration.measurable_ofTuple (N η)
  have hg : Measurable g := (measurable_exteriorWeight β Λ refs hN).of_uncurry_left
  have hBin : binomial Λ (N η) = ((volume Λ.carrier)⁻¹ ^ (N η)) • ν.map f := by
    rw [binomial, independentCoordinates_uniformOn_eq_dlrLabelledVolume,
      Measure.map_smul _ hf.aemeasurable]
  change exteriorGibbsMeasure β Λ refs N η = (ν.withDensity (c • (g ∘ f))).map f
  rw [exteriorGibbsMeasure, ite_eq_left hZ, hBin, withDensity_smul_measure, smul_smul,
    withDensity_smul _ (hg.comp hf), Measure.map_smul _ hf.aemeasurable,
    map_withDensity_comp_of_measurable hf hg]

private theorem ofTuple_not_simple_of_coincident_labels {n : ℕ} {x : Tuple n}
    {i j : Fin n} (hij : i ≠ j) (hxy : x i = x j) : ¬ (Configuration.ofTuple x).Simple := by
  intro hsimple
  have h := hsimple (x i)
  have hmass : (2 : ℝ≥0∞) ≤ (Configuration.ofTuple x).measure {x i} := by
    change 2 ≤ (∑ l : Fin n, Measure.dirac (x l)) {x i}
    rw [Measure.finsetSum_apply]
    calc
      _ = ∑ l ∈ ({i, j} : Finset (Fin n)), (Measure.dirac (x l)) {x i} := by
        rw [Finset.sum_pair hij, ← hxy]
        simp
        norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (hmass.trans h)

private theorem labelledVandermonde_eq_zero_of_coincident_labels {β : ℝ} (hβ : 0 < β)
    {n : ℕ} {x : Tuple n} {i j : Fin n} (hij : i < j) (hxy : x i = x j) :
    labelledVandermonde β x = 0 := by
  rw [labelledVandermonde_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
  rw [hxy, sub_self, abs_zero, Real.zero_rpow hβ.ne']

/-- The factor one half turns the ordered simple interior interaction
into one logarithmic term per unordered pair. -/
theorem dlr_interiorHamiltonian_ofTuple_toReal {n : ℕ} (Λ : Window)
    (x : Tuple n) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x) :
    (interiorHamiltonian Λ (Configuration.ofTuple x)).toReal =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then logKernel (x i - x j) else 0 := by
  rw [interiorHamiltonian, ite_eq_left (ofTuple_simple_of_injective x hinj), EReal.toReal_coe,
    Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre x hx).1]
  simp_rw [Configuration.integral_ofTuple]
  have hPair (i j : Fin n) : logKernel (x i - x j) =
      (if i < j then logKernel (x i - x j) else 0) +
      (if j < i then logKernel (x j - x i) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [logKernel]
    · simp [h, not_lt.mpr h.le, logKernel, abs_sub_comm]
  have hreindex : (∑ i : Fin n, ∑ j : Fin n, logKernel (x i - x j)) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then logKernel (x i - x j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then logKernel (x j - x i) else 0) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then logKernel (x i - x j) else 0) +
            (if j < i then logKernel (x j - x i) else 0)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hPair i j
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  rw [hreindex]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then logKernel (x j - x i) else 0)]
  ring

private theorem exp_neg_dlr_interiorHamiltonian_eq_vandermonde (β : ℝ) {n : ℕ}
    (Λ : Window) (x : Tuple n) (hx : ∀ i, x i ∈ Λ.carrier) (hinj : Function.Injective x) :
    Real.exp (-β * (interiorHamiltonian Λ (Configuration.ofTuple x)).toReal) =
      labelledVandermonde β x := by
  rw [dlr_interiorHamiltonian_ofTuple_toReal Λ x hx hinj, Finset.mul_sum, Real.exp_sum,
    labelledVandermonde_eq_prod]
  simp_rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij.ne)))]
    simp [logKernel]
    ring
  · simp [hij]

/-- The canonical weight factors on the whole labelled cube. On repeated
tuples both the Gibbs weight and the Vandermonde vanish for positive β. -/
theorem exteriorWeight_ofTuple_toReal_eq {β : ℝ} (hβ : 0 < β) (Λ : Window)
    (refs : ℕ → Configuration) (N : Configuration → ℕ) (η : Configuration)
    {n : ℕ} (x : Tuple n) (hx : ∀ i, x i ∈ Λ.carrier) :
    (exteriorWeight β Λ refs N η (Configuration.ofTuple x)).toReal =
      labelledVandermonde β x *
        Real.exp (-β * (exteriorPotential Λ refs N η (Configuration.ofTuple x)).toReal) := by
  by_cases hinj : Function.Injective x
  · have hfin : interiorHamiltonian Λ (Configuration.ofTuple x) ≠ ⊤ := by
      rw [interiorHamiltonian, ite_eq_left (ofTuple_simple_of_injective x hinj)]
      exact EReal.coe_ne_top _
    rw [exteriorWeight, gibbsWeight, ite_eq_right hfin,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_add, Real.exp_add,
      exp_neg_dlr_interiorHamiltonian_eq_vandermonde β Λ x hx hinj]
  · obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hinj
    have hTop : interiorHamiltonian Λ (Configuration.ofTuple x) = ⊤ := by
      rw [interiorHamiltonian, ite_eq_right (ofTuple_not_simple_of_coincident_labels hij heq)]
    have hV : labelledVandermonde β x = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact labelledVandermonde_eq_zero_of_coincident_labels hβ h heq
      · exact labelledVandermonde_eq_zero_of_coincident_labels hβ h heq.symm
    simp [exteriorWeight, gibbsWeight, hTop, hV]

end

end CollisionNoncollision

end
