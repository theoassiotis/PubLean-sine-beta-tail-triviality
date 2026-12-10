module

public import SineBetaMom.DiracReflectRotateMeasure

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace SineBetaMom

/-- Observation of either fixed discrete coordinate is nonsingular with
respect to the real-time/counting product measure. -/
theorem quasiMeasurePreserving_diracHilbertCoordinate (j : Fin 2) :
    QuasiMeasurePreserving (fun s => (s,j)) diracTimeVolume diracHilbertVolume := by
  refine ⟨measurable_id.prodMk measurable_const, ?_⟩
  rw [← Measure.prod_dirac, diracHilbertVolume]
  exact Measure.absolutelyContinuous_of_le (Measure.prod_mono le_rfl (Measure.le_sum Measure.dirac j))

theorem ae_diracHilbertVolume_coordinates {p : ℝ × Fin 2 → Prop}
    (hp : ∀ᵐ x ∂diracHilbertVolume, p x) :
    ∀ᵐ s ∂diracTimeVolume, ∀ j : Fin 2, p (s,j) :=
  ae_all_iff.mpr fun j => (quasiMeasurePreserving_diracHilbertCoordinate j).ae hp

theorem ae_diracHilbertVolume_of_coordinates {p : ℝ × Fin 2 → Prop}
    (hp : ∀ᵐ s ∂diracTimeVolume, ∀ j : Fin 2, p (s,j)) :
    ∀ᵐ x ∂diracHilbertVolume, p x := by
  have hQ : QuasiMeasurePreserving Prod.fst diracHilbertVolume diracTimeVolume :=
    Measure.quasiMeasurePreserving_fst
  exact (hQ.ae hp).mono fun x hx => hx x.2

/-- Time reflection on the two-coordinate unweighted Hilbert measure. -/
def diracHilbertTimeReflect : (ℝ × Fin 2) ≃ᵐ (ℝ × Fin 2) :=
  diracTimeReflect.prodCongr (MeasurableEquiv.refl _)

theorem measurePreserving_diracHilbertTimeReflect :
    MeasurePreserving diracHilbertTimeReflect diracHilbertVolume diracHilbertVolume :=
  measurePreserving_diracTimeReflect.prod (MeasurePreserving.id _)

theorem diracHilbertTimeReflect_apply (p : ℝ × Fin 2) :
    diracHilbertTimeReflect p = (diracTimeReflect p.1,p.2) := rfl

private theorem diracHilbertTimeReflect_involutive (p : ℝ × Fin 2) :
    diracHilbertTimeReflect (diracHilbertTimeReflect p) = p := by
  rw [diracHilbertTimeReflect_apply, diracHilbertTimeReflect_apply]
  simp

noncomputable def diracHilbertTimeReflectL2 : DiracHilbertSpace ≃ₗᵢ[ℝ] DiracHilbertSpace :=
  let j := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ _ measurePreserving_diracHilbertTimeReflect
  LinearIsometryEquiv.ofSurjective j fun f => ⟨j f, by
    apply Lp.ext
    have h := Lp.coeFn_compMeasurePreserving f measurePreserving_diracHilbertTimeReflect
    have hh := measurePreserving_diracHilbertTimeReflect.quasiMeasurePreserving.ae h
    filter_upwards [Lp.coeFn_compMeasurePreserving (j f) measurePreserving_diracHilbertTimeReflect,
      hh] with p hp hhp
    change j (j f) p = _
    exact hp.trans (hhp.trans (congrArg (fun q => f q) (diracHilbertTimeReflect_involutive p)))⟩

theorem ae_diracHilbertTimeReflectL2 (f : DiracHilbertSpace) :
    diracHilbertTimeReflectL2 f =ᵐ[diracHilbertVolume] f ∘ diracHilbertTimeReflect :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_diracHilbertTimeReflect

/-- Fiberwise matrix action in the count-coordinate realization of L². -/
noncomputable def diracHilbertMatrixAction
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ × Fin 2 → ℝ) (p : ℝ × Fin 2) : ℝ :=
  (M p.1 *ᵥ (fun j => f (p.1,j))) p.2

theorem measurable_diracHilbertMatrixAction {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : Measurable M) {f : ℝ × Fin 2 → ℝ} (hf : Measurable f) :
    Measurable (diracHilbertMatrixAction M f) := by
  change Measurable (fun p : ℝ × Fin 2 => ∑ j, M p.1 p.2 j * f (p.1,j))
  apply Finset.measurable_sum
  intro j _
  have hEval : Measurable (fun p : ℝ × Fin 2 => M p.1 p.2 j) :=
    (measurable_diracFlattenKernel (hM.comp measurable_fst)).comp
      (measurable_id.prodMk (measurable_fst.prodMk measurable_const))
  exact hEval.mul (hf.comp (measurable_fst.prodMk measurable_const))

theorem ae_diracHilbertMatrixAction_congr {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f g : ℝ × Fin 2 → ℝ} (hfg : f =ᵐ[diracHilbertVolume] g) :
    diracHilbertMatrixAction M f =ᵐ[diracHilbertVolume] diracHilbertMatrixAction M g := by
  apply ae_diracHilbertVolume_of_coordinates
  filter_upwards [ae_diracHilbertVolume_coordinates hfg] with s hs i
  change (M s *ᵥ (fun j => f (s,j))) i = (M s *ᵥ (fun j => g (s,j))) i
  rw [funext hs]

private theorem lintegral_diracReflectOrthogonal_action_sq {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    {f : ℝ × Fin 2 → ℝ} (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal ((diracHilbertMatrixAction (diracReflectOrthogonal P) f p)^2)
      ∂diracHilbertVolume) = ∫⁻ p, ENNReal.ofReal ((f p)^2) ∂diracHilbertVolume := by
  have hM := measurable_diracReflectOrthogonal P hx hy
  have hg := measurable_diracHilbertMatrixAction hM hf
  rw [lintegral_diracHilbertVolume ((hg.pow_const 2).ennreal_ofReal),
    lintegral_diracHilbertVolume ((hf.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_diracTimeVolume_mem_Ioo] with t ht
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact congrArg ENNReal.ofReal (sum_diracReflectOrthogonal_mulVec_sq (hPos t ht) (fun j => f (t,j)))

private theorem memLp_diracReflectOrthogonal_action {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) :
    MemLp (diracHilbertMatrixAction (diracReflectOrthogonal P) f) 2 diracHilbertVolume := by
  have hM := measurable_diracReflectOrthogonal P hx hy
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := measurable_diracHilbertMatrixAction hM hf
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
  refine ⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_diracReflectOrthogonal_action_sq hx hy hPos hf]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp (Lp.memLp f).integrable_sq.2

private noncomputable def diracReflectOrthogonalAct {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) : DiracHilbertSpace :=
  (memLp_diracReflectOrthogonal_action hx hy hPos f).toLp _

private theorem ae_diracReflectOrthogonalAct {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) :
    diracReflectOrthogonalAct hx hy hPos f =ᵐ[diracHilbertVolume]
      diracHilbertMatrixAction (diracReflectOrthogonal P) f :=
  (memLp_diracReflectOrthogonal_action hx hy hPos f).coeFn_toLp

private theorem diracReflectOrthogonalAct_involutive {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) :
    Function.Involutive (diracReflectOrthogonalAct hx hy hPos) := by
  intro f
  apply Lp.ext
  apply (ae_diracReflectOrthogonalAct hx hy hPos _).trans
  apply (ae_diracHilbertMatrixAction_congr (ae_diracReflectOrthogonalAct hx hy hPos f)).trans
  apply ae_diracHilbertVolume_of_coordinates
  filter_upwards [ae_diracTimeVolume_mem_Ioo] with t ht i
  change (diracReflectOrthogonal P t *ᵥ
    (diracReflectOrthogonal P t *ᵥ (fun j => f (t,j)))) i = f (t,i)
  rw [Matrix.mulVec_mulVec, diracReflectOrthogonal_mul_self (hPos t ht), Matrix.one_mulVec]

private theorem norm_diracReflectOrthogonalAct {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) :
    ‖diracReflectOrthogonalAct hx hy hPos f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [realL2_norm_sq, realL2_norm_sq]
  have he := (ae_diracReflectOrthogonalAct hx hy hPos f).mono fun _ h => congrArg (fun r : ℝ => r^2) h
  rw [integral_congr_ae he]
  have hM := measurable_diracReflectOrthogonal P hx hy
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := measurable_diracHilbertMatrixAction hM hf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) (hg.pow_const 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) (hf.pow_const 2).aestronglyMeasurable,
    lintegral_diracReflectOrthogonal_action_sq hx hy hPos hf]

/-- Fiberwise multiplication by the real orthogonal matrix of Lemma 41. -/
@[no_expose]
noncomputable def diracReflectOrthogonalL2 {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) : DiracHilbertSpace ≃ₗᵢ[ℝ] DiracHilbertSpace :=
  let A := diracReflectOrthogonalAct hx hy hPos
  { toLinearEquiv :=
      { toFun := A
        invFun := A
        left_inv := diracReflectOrthogonalAct_involutive hx hy hPos
        right_inv := diracReflectOrthogonalAct_involutive hx hy hPos
        map_add' := by
          intro f g
          apply Lp.ext
          have hS := ae_diracHilbertMatrixAction_congr (M := diracReflectOrthogonal P) (Lp.coeFn_add f g)
          filter_upwards [ae_diracReflectOrthogonalAct hx hy hPos (f+g),
            ae_diracReflectOrthogonalAct hx hy hPos f, ae_diracReflectOrthogonalAct hx hy hPos g,
            Lp.coeFn_add (A f) (A g), hS] with p h₁ h₂ h₃ h₄ h₅
          change diracReflectOrthogonalAct hx hy hPos (f+g) p = (A f+A g) p
          rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
          simp [diracHilbertMatrixAction, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c f
          apply Lp.ext
          have hS := ae_diracHilbertMatrixAction_congr (M := diracReflectOrthogonal P) (Lp.coeFn_smul c f)
          filter_upwards [ae_diracReflectOrthogonalAct hx hy hPos (c • f),
            ae_diracReflectOrthogonalAct hx hy hPos f, Lp.coeFn_smul c (A f), hS] with p h₁ h₂ h₃ h₄
          change diracReflectOrthogonalAct hx hy hPos (c • f) p = (c • A f) p
          rw [h₁, h₃, Pi.smul_apply, h₂, h₄]
          simp [diracHilbertMatrixAction, Matrix.mulVec, dotProduct, mul_left_comm, mul_add] }
    norm_map' := norm_diracReflectOrthogonalAct hx hy hPos }

/-- The unweighted Hilbert-space isometry carrying the source path to the
reflected and rotated path. -/
noncomputable def diracReflectRotateL2 {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) : DiracHilbertSpace ≃ₗᵢ[ℝ] DiracHilbertSpace :=
  (diracReflectOrthogonalL2 hx hy hPos).trans diracHilbertTimeReflectL2

theorem ae_diracReflectRotateL2 {P : DiracPath} (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) :
    diracReflectRotateL2 hx hy hPos f =ᵐ[diracHilbertVolume]
      diracHilbertMatrixAction (diracReflectOrthogonal P) f ∘ diracHilbertTimeReflect := by
  apply (ae_diracHilbertTimeReflectL2 (diracReflectOrthogonalL2 hx hy hPos f)).trans
  exact measurePreserving_diracHilbertTimeReflect.quasiMeasurePreserving.ae
    (ae_diracReflectOrthogonalAct hx hy hPos f)

end SineBetaMom

end
