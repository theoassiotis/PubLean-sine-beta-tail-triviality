module

public import SineBetaDLR.RootedCyclicGapLaw
public import SineBetaDLR.CircularPalm
public import SineBetaDLR.CircularGibbs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- Two injective enumerations of the same finite configuration differ by a permutation. -/
theorem exists_equiv_of_ofTuple_eq {n : ℕ} (u v : Fin n → ℝ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (he : Configuration.ofTuple u = Configuration.ofTuple v) :
    ∃ e : Fin n ≃ Fin n, ∀ i, u (e i) = v i := by
  have hr := range_eq_of_ofTuple_eq u v he
  let er : range v ≃ range u :=
    ⟨fun x => ⟨x.val, hr.symm ▸ x.property⟩,
      fun x => ⟨x.val, hr ▸ x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let eu := Equiv.ofInjective u hu
  let ev := Equiv.ofInjective v hv
  refine ⟨ev.trans (er.trans eu.symm), fun i => ?_⟩
  exact congrArg Subtype.val (eu.apply_symm_apply (er (ev i)))

/-- Periodising a tuple is insensitive to its enumeration. -/
theorem periodicOfTuple_equiv {n : ℕ} (p : ℝ) (hp : 0 < p)
    (u : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    periodicOfTuple p hp (fun i => u (e i)) = periodicOfTuple p hp u := by
  apply Configuration.ext_measure
  exact e.sum_comp (fun i => (latticeConfiguration p hp (u i)).measure)

/-- The sorted-tuple construction gives exactly the counted labelled roots. -/
theorem periodicGapRoot_kernel_ofTuple {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (hu : Function.Injective u) (hbox : ∀ i, u i ∈ Ioo (0 : ℝ) n) :
    (rootedCyclicGapKernel n (Configuration.ofTuple u)).map (periodicGapRoot n) =
      (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac
        (Configuration.reducedRoot
          (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u,
            u i)) := by
  have hf := ofTuple_mem_fibre u hbox
  have hs := ofTuple_simple_of_injective u hu
  have hsector : Configuration.ofTuple u ∈ simplePeriodSector n := ⟨hf.1, hf.2, hs⟩
  let v := sortedCoordinates n (Configuration.ofTuple u)
  have hv : Function.Injective v := (strictMono_sortedCoordinates n _).injective
  have hrepr : Configuration.ofTuple v = Configuration.ofTuple u :=
    ofTuple_sortedCoordinates _ measurableSet_Ioo hf.1 hf.2 hs
  obtain ⟨e, he⟩ := exists_equiv_of_ofTuple_eq u v hu hv hrepr.symm
  have hperiod : periodicOfTuple (n : ℝ)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) v =
      periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u := by
    conv_lhs => arg 3; ext i; rw [← he i]
    exact periodicOfTuple_equiv _ _ u e
  rw [rootedCyclicGapKernel_eq_sum,
    Measure.map_smul _ (measurable_periodicGapRoot n).aemeasurable,
    Measure.map_finset_sum (measurable_periodicGapRoot n).aemeasurable]
  simp only [Measure.map_dirac' (measurable_periodicGapRoot n),
    periodicGapRoot_rootedCyclicGaps _ hsector]
  change (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac
    (Configuration.reducedRoot (periodicOfTuple _ _ v, v i)) = _
  rw [hperiod]
  simp_rw [← he]
  congr 1
  exact e.sum_comp (fun i => Measure.dirac
    (Configuration.reducedRoot (periodicOfTuple (n : ℝ)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u, u i)))

private theorem measurable_periodicTupleRoot (n : ℕ) [NeZero n] (i : Fin n) :
    Measurable (fun u : Fin n → ℝ => Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u, u i)) :=
  Configuration.measurable_reducedRoot.comp
    ((measurable_periodicOfTuple n _ _).prodMk (measurable_pi_apply i))

/-- Uniform gap rooting and direct counted tuple rooting give the same law. -/
theorem periodicGapRoot_law_of_tupleLaw (n : ℕ) [NeZero n]
    (μ : Measure (Fin n → ℝ))
    (hμ : ∀ᵐ u ∂μ, Function.Injective u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) n) :
    (rootedCyclicGapLaw n (μ.map Configuration.ofTuple)).map (periodicGapRoot n) =
      (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, μ.map (fun u => Configuration.reducedRoot
        (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u,
          u i)) := by
  ext A hA
  rw [Measure.map_apply (measurable_periodicGapRoot n) hA, rootedCyclicGapLaw,
    Measure.bind_apply ((measurable_periodicGapRoot n) hA) (Kernel.aemeasurable _),
    lintegral_map' ((Kernel.measurable_coe _ ((measurable_periodicGapRoot n) hA)).aemeasurable)
      (Configuration.measurable_ofTuple n).aemeasurable]
  calc
    _ = ∫⁻ u, ((n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac
        (Configuration.reducedRoot (periodicOfTuple (n : ℝ)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u, u i))) A ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ] with u hu
      rw [← Measure.map_apply (measurable_periodicGapRoot n) hA,
        periodicGapRoot_kernel_ofTuple u hu.1 hu.2]
    _ = _ := by
      simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
      rw [lintegral_const_mul]
      congr 1
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Measure.map_apply (measurable_periodicTupleRoot n i) hA]
        simp only [Measure.dirac_apply' _ hA]
        change (∫⁻ u, ((fun u => Configuration.reducedRoot
          (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) u,
            u i)) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) u ∂μ) = _
        simp [lintegral_indicator_const ((measurable_periodicTupleRoot n i) hA)]
      · intro i _
        exact (Measure.measurable_coe hA).comp
          (Measure.measurable_dirac.comp (measurable_periodicTupleRoot n i))
      · exact Finset.measurable_fun_sum _ fun i _ =>
          (Measure.measurable_coe hA).comp
            (Measure.measurable_dirac.comp (measurable_periodicTupleRoot n i))

/-- The coordinate Gibbs law avoids collisions and both endpoints of the period. -/
theorem ae_periodicCoordinateGibbs_injective_Ioo (β : ℝ) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ u ∂periodicCoordinateGibbs β n,
      Function.Injective u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) n := by
  let Λ := uncenteredCircularWindow n hn
  apply (periodicCoordinateGibbs_absolutelyContinuous β n).ae_le
  have hzero : ∀ᵐ u ∂independentCoordinates n (uniformOn Λ.carrier), ∀ i, u i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => uniformOn Λ.carrier)
      (i := i)).eventually (show ∀ᵐ x ∂uniformOn Λ.carrier, x ≠ (0 : ℝ) by
      simp [ae_iff])
  filter_upwards [ae_independentCoordinates_injective n (uniformOn Λ.carrier),
    ae_independentCoordinates_mem Λ n, hzero] with u hu hmem hz
  exact ⟨hu, fun i => ⟨lt_of_le_of_ne (hmem i).1 (hz i).symm, (hmem i).2⟩⟩

private theorem circularPalmLocation_quotient (n : ℕ) (hn : 0 < n)
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin n) :
    circularPalmLocation n hn (circularQuotientTuple n θ) i =
      (n : ℝ) / (2 * Real.pi) * θ i := by
  have heq : rescaleCircularAngle n hn (circularQuotientTuple n θ i) =
      (((n : ℝ) / (2 * Real.pi) * θ i : ℝ) : AddCircle (n : ℝ)) := by
    change AddCircle.equivAddCircle _ _ _ _ (θ i : CircularAngle) = _
    rw [AddCircle.equivAddCircle_apply_mk]
    congr 1
    ring
  change centeredCircleRepresentative (n : ℝ) (Nat.cast_pos.mpr hn)
    (rescaleCircularAngle n hn (circularQuotientTuple n θ i)) = _
  rw [heq]
  exact centeredCircleRepresentative_coe _ _ (circular_scaled_tuple_mem_cell θ hθ i)

/-- Unfolding the cut changes the absolute position but leaves reduced periodic roots fixed. -/
theorem periodicTupleRoot_unfold_eq_circularPalmRoot (n : ℕ) [NeZero n]
    (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (i : Fin n) :
    Configuration.reducedRoot
      (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
        (unfoldCircularTuple n θ), unfoldCircularTuple n θ i) =
      circularPalmRoot n (Nat.pos_of_ne_zero (NeZero.ne n)) i (circularQuotientTuple n θ) := by
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [circularPalmRoot, periodicCircularLift_quotient n hn θ hθ,
    circularPalmLocation_quotient n hn θ hθ i]
  have h := Configuration.reducedRoot_translate_of_atom
    (periodicOfTuple (n : ℝ) (Nat.cast_pos.mpr hn)
      (fun j => (n : ℝ) / (2 * Real.pi) * θ j)) (-(n : ℝ) / 2)
        (periodicOfTuple_root_atom (fun j => (n : ℝ) / (2 * Real.pi) * θ j) i)
  rw [periodicOfTuple_translate] at h
  have htuple : unfoldCircularTuple n θ =
      (fun j => (n : ℝ) / (2 * Real.pi) * θ j - (-(n : ℝ) / 2)) := by
    funext j
    dsimp [unfoldCircularTuple, unfoldCircularAngle]
    ring
  rw [htuple]
  exact h

/-- The reference gap law `μ_n` in (65), with the paper's open-simplex convention. -/
def circularCyclicGapLaw (β : ℝ) (n : ℕ) [NeZero n] : Measure (Fin n → ℝ) :=
  rootedCyclicGapLaw n (periodicGibbsConfigurationLaw β n)

theorem circularCyclicGapLaw_probability {β : ℝ} (hβ : 0 < β)
    (n : ℕ) [NeZero n] : IsProbabilityMeasure (circularCyclicGapLaw β n) := by
  let := periodicGibbsConfigurationLaw_probability hβ n
  exact rootedCyclicGapLaw_isProbability n _

/-- Equation (82): reconstructing the uniformly rooted circular gaps gives the
actual reduced Palm law of the stationary periodic circular process. -/
theorem periodicGapRoot_circularCyclicGapLaw_eq_reducedPalm {β : ℝ} (hβ : 0 < β)
    (n : ℕ) [NeZero n] :
    (circularCyclicGapLaw β n).map (periodicGapRoot n) =
      reducedPalmMeasure
        (periodicCircularProcess β hβ n (Nat.pos_of_ne_zero (NeZero.ne n))) := by
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [circularCyclicGapLaw, periodicGibbsConfigurationLaw,
    periodicGapRoot_law_of_tupleLaw n _ (ae_periodicCoordinateGibbs_injective_Ioo β n hn),
    periodicCircular_reducedPalm_eq_counted hβ n hn, circularCountedPalmLaw]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [periodicCoordinateGibbs_eq_circular_map β n hn,
    Measure.map_map (measurable_periodicTupleRoot n i) (measurable_unfoldCircularTuple n),
    circularAngleLaw,
    Measure.map_map (measurable_circularPalmRoot n hn i) (measurable_circularQuotientTuple n)]
  apply Measure.map_congr
  filter_upwards [ae_labelledCircularLaw_mem β n] with θ hθ
  exact periodicTupleRoot_unfold_eq_circularPalmRoot n θ hθ i

end
end SineBetaDLR
end
