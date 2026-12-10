module

public import SineBetaMom.DiracResolventConvergence
public import SineBetaMom.L2IntegralKernelCompact
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Frobenius

namespace SineBetaMom

/-- Real time and the two discrete coordinates of the unweighted L² space. -/
noncomputable def diracHilbertVolume : Measure (ℝ × Fin 2) :=
  diracTimeVolume.prod Measure.count

instance : IsFiniteMeasure diracHilbertVolume := by
  unfold diracHilbertVolume
  infer_instance

noncomputable abbrev DiracHilbertSpace := Lp ℝ 2 diracHilbertVolume

/-- A matrix kernel expressed as a scalar kernel on time and coordinate. -/
def diracFlattenKernel (K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : (ℝ × Fin 2) × (ℝ × Fin 2)) : ℝ :=
  K (p.1.1,p.2.1) p.1.2 p.2.2

private theorem measurable_eval_countable {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Y] {u : X → I} {g : I → X → Y}
    (hu : Measurable u) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => g (u x) x) := by
  intro B hB
  have hEq : (fun x => g (u x) x) ⁻¹' B =
      ⋃ i, (u ⁻¹' {i}) ∩ (g i ⁻¹' B) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨u x, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hu (measurableSet_singleton i)).inter (hg i hB)

theorem measurable_diracFlattenKernel {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : Measurable K) : Measurable (diracFlattenKernel K) := by
  let u (p : (ℝ × Fin 2) × (ℝ × Fin 2)) := (p.1.2,p.2.2)
  have hu : Measurable u := measurable_fst.snd.prodMk measurable_snd.snd
  let v (p : (ℝ × Fin 2) × (ℝ × Fin 2)) := (p.1.1,p.2.1)
  have hv : Measurable v := measurable_fst.fst.prodMk measurable_snd.fst
  exact measurable_eval_countable (u := u) (g := fun i p => K (v p) i.1 i.2) hu
    (fun i => (hK.comp hv).eval_matrix)

theorem lintegral_diracHilbertVolume {f : ℝ × Fin 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂diracHilbertVolume) = ∫⁻ t, ∑ j : Fin 2, f (t,j) ∂diracTimeVolume := by
  rw [diracHilbertVolume, lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro t
  rw [lintegral_count, tsum_fintype]

theorem lintegral_diracFlattenKernel_sq_eq
    {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K) :
    (∫⁻ p, ENNReal.ofReal ((diracFlattenKernel K p)^2) ∂diracHilbertVolume.prod diracHilbertVolume) =
      ∫⁻ p, ENNReal.ofReal (‖K p‖^2) ∂diracTimeVolume.prod diracTimeVolume := by
  let f (p : (ℝ × Fin 2) × (ℝ × Fin 2)) := ENNReal.ofReal ((diracFlattenKernel K p)^2)
  have hf : Measurable f := ((measurable_diracFlattenKernel hK).pow_const (2 : ℕ)).ennreal_ofReal
  change (∫⁻ p, f p ∂_) = _
  rw [lintegral_prod _ hf.aemeasurable, lintegral_diracHilbertVolume hf.lintegral_prod_right']
  have hM : Measurable (fun p => ENNReal.ofReal (‖K p‖^2)) := by
    simp_rw [diracMatrix_frobenius_norm_sq]
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)
  rw [lintegral_prod _ hM.aemeasurable]
  apply lintegral_congr
  intro s
  have hInt (i : Fin 2) : (∫⁻ y, f ((s,i),y) ∂diracHilbertVolume) =
      ∫⁻ t, ∑ j : Fin 2, ENNReal.ofReal ((K (s,t) i j)^2) ∂diracTimeVolume :=
    lintegral_diracHilbertVolume (hf.comp measurable_prodMk_left)
  have hF (i : Fin 2) : Measurable (fun t : ℝ => ∑ j : Fin 2,
      ENNReal.ofReal ((K (s,t) i j)^2)) :=
    Finset.measurable_sum _ fun j _ =>
      ((((hK.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left).pow_const
        (2 : ℕ)).ennreal_ofReal)
  simp_rw [hInt]
  rw [← lintegral_finsetSum _ (fun i _ => hF i)]
  apply lintegral_congr
  intro t
  rw [diracMatrix_frobenius_norm_sq]
  calc
    _ = ∑ i : Fin 2, ENNReal.ofReal (∑ j : Fin 2, (K (s,t) i j)^2) :=
      Finset.sum_congr rfl fun i _ =>
        (ENNReal.ofReal_sum_of_nonneg (f := fun j : Fin 2 => (K (s,t) i j)^2)
          (fun _ _ => sq_nonneg _)).symm
    _ = _ := (ENNReal.ofReal_sum_of_nonneg
      (f := fun i : Fin 2 => ∑ j : Fin 2, (K (s,t) i j)^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

theorem integral_diracFlattenKernel_sq_eq
    {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K) :
    (∫ p, (diracFlattenKernel K p)^2 ∂diracHilbertVolume.prod diracHilbertVolume) =
      ∫ p, ‖K p‖^2 ∂diracTimeVolume.prod diracTimeVolume := by
  have hM : Measurable (fun p => ‖K p‖^2) := by
    simp_rw [diracMatrix_frobenius_norm_sq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((measurable_diracFlattenKernel hK).pow_const (2 : ℕ)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hM.aestronglyMeasurable,
    lintegral_diracFlattenKernel_sq_eq hK]

theorem memLp_diracFlattenKernel {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K)
    (hI : Integrable (fun p => ‖K p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    MemLp (diracFlattenKernel K) 2 (diracHilbertVolume.prod diracHilbertVolume) := by
  have hM : AEStronglyMeasurable (diracFlattenKernel K)
      (diracHilbertVolume.prod diracHilbertVolume) := (measurable_diracFlattenKernel hK).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hM).mpr
  refine ⟨(hM.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_diracFlattenKernel_sq_eq hK]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp hI.2

noncomputable def diracKernelAsL2 (K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hK : Measurable K)
    (hI : Integrable (fun p => ‖K p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume) :=
  (memLp_diracFlattenKernel hK hI).toLp (diracFlattenKernel K)

theorem diracKernelAsL2_ae_eq {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K)
    (hI : Integrable (fun p => ‖K p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    diracKernelAsL2 K hK hI =ᵐ[diracHilbertVolume.prod diracHilbertVolume] diracFlattenKernel K :=
  (memLp_diracFlattenKernel hK hI).coeFn_toLp

theorem norm_diracKernelAsL2_sq {K : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K)
    (hI : Integrable (fun p => ‖K p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    ‖diracKernelAsL2 K hK hI‖^2 = ∫ p, ‖K p‖^2 ∂diracTimeVolume.prod diracTimeVolume := by
  rw [realL2_norm_sq, ← integral_diracFlattenKernel_sq_eq hK]
  exact integral_congr_ae ((diracKernelAsL2_ae_eq hK hI).mono fun _ h =>
    congrArg (fun r : ℝ => r^2) h)

end SineBetaMom

end
