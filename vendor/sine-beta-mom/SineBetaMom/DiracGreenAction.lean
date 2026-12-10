module

public import SineBetaMom.DiracGreenKernel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

/-- The test of an unweighted vector against the transformed boundary. -/
noncomputable def diracGreenPairingFlat (P : DiracPath) (right : Bool) (f : DiracHilbertSpace)
    (p : ℝ × Fin 2) : ℝ := diracGreenVector P right p.1 p.2 * f p

noncomputable def diracGreenPairing (P : DiracPath) (right : Bool) (f : DiracHilbertSpace)
    (t : ℝ) : ℝ := ∑ j : Fin 2, diracGreenPairingFlat P right f (t,j)

/-- The variation-of-constants primitive in the original canonical coordinates. -/
noncomputable def diracGreenPrimitive (P : DiracPath) (f : DiracHilbertSpace) (s : ℝ) : Fin 2 → ℝ :=
  (∫ t in Ioi s, diracGreenPairing P true f t ∂diracTimeVolume) • diracLeftBoundary +
    (∫ t in Iic s, diracGreenPairing P false f t ∂diracTimeVolume) • diracRightBoundary P.endpoint

/-- The integral operator uses the literal measurable Green kernel, after
passing from its L² class to the almost-everywhere pointwise formula. -/
theorem diracResolventOperator_ae_integral (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (f : DiracHilbertSpace) :
    ∀ᵐ p ∂diracHilbertVolume, diracResolventOperator P hx hy hK f p =
      ∫ q, diracResolventKernel P (p.1,q.1) p.2 q.2 * f q ∂diracHilbertVolume := by
  let K := diracKernelAsL2 (diracResolventKernel P) (measurable_diracResolventKernel P hx hy) hK
  have hKeq : ∀ᵐ p ∂diracHilbertVolume, ∀ᵐ q ∂diracHilbertVolume,
      K (p,q) = diracResolventKernel P (p.1,q.1) p.2 q.2 :=
    Measure.ae_ae_of_ae_prod (diracKernelAsL2_ae_eq (measurable_diracResolventKernel P hx hy) hK)
  filter_upwards [realL2KernelOperator_ae_formula K f, hKeq] with p hp hEq
  change realL2KernelOperator K f p = _
  rw [hp, realL2KernelIntegral]
  exact integral_congr_ae (hEq.mono fun q hq => by simp only [hq])

theorem integrable_diracGreenPairing_of_flat (P : DiracPath) (right : Bool) (f : DiracHilbertSpace)
    (S : Set ℝ) (h : IntegrableOn (diracGreenPairingFlat P right f) (S ×ˢ univ) diracHilbertVolume) :
    IntegrableOn (diracGreenPairing P right f) S diracTimeVolume := by
  have h' : Integrable (diracGreenPairingFlat P right f) ((diracTimeVolume.restrict S).prod Measure.count) := by
    have he := Measure.prod_restrict (μ := diracTimeVolume) (ν := Measure.count) S (univ : Set (Fin 2))
    rw [Measure.restrict_univ] at he
    simpa only [diracHilbertVolume, IntegrableOn, ← he] using h
  change Integrable (fun t => ∑ j : Fin 2, diracGreenPairingFlat P right f (t,j))
    (diracTimeVolume.restrict S)
  simpa only [integral_count] using h'.integral_prod_left

theorem integral_diracGreenPairing_of_flat (P : DiracPath) (right : Bool) (f : DiracHilbertSpace)
    (S : Set ℝ) (h : IntegrableOn (diracGreenPairingFlat P right f) (S ×ˢ univ) diracHilbertVolume) :
    (∫ p in S ×ˢ univ, diracGreenPairingFlat P right f p ∂diracHilbertVolume) =
      ∫ t in S, diracGreenPairing P right f t ∂diracTimeVolume := by
  have h' : Integrable (diracGreenPairingFlat P right f) ((diracTimeVolume.restrict S).prod Measure.count) := by
    have he := Measure.prod_restrict (μ := diracTimeVolume) (ν := Measure.count) S (univ : Set (Fin 2))
    rw [Measure.restrict_univ] at he
    simpa only [diracHilbertVolume, IntegrableOn, ← he] using h
  rw [diracHilbertVolume, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ h']
  simp [diracGreenPairing]

/-- The frame-transformed Green action uses only the two truncated pairing
integrals at each interior point. Either endpoint may be singular. -/
theorem diracResolventOperator_ae_greenPrimitive_of_localPairings (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace)
    (hRight : ∀ s ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (diracGreenPairingFlat P true f) (Ioi s ×ˢ univ) diracHilbertVolume)
    (hLeft : ∀ s ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (diracGreenPairingFlat P false f) (Iic s ×ˢ univ) diracHilbertVolume) :
    ∀ᵐ p ∂diracHilbertVolume, diracResolventOperator P hx hy hK f p =
      (diracFrame P p.1 *ᵥ diracGreenPrimitive P f p.1) p.2 := by
  have hAE : Ioo (0 : ℝ) 1 =ᵐ[diracTimeVolume] Ico (0 : ℝ) 1 :=
    (Ioo_ae_eq_Ico (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)
  have hInterior : ∀ᵐ t ∂diracTimeVolume, t ∈ Ioo (0 : ℝ) 1 :=
    (hAE.and ae_diracTimeVolume_mem).mono fun _ ht => ht.1.mpr ht.2
  have hTime : ∀ᵐ p ∂diracHilbertVolume, p.1 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae hInterior
  filter_upwards [diracResolventOperator_ae_integral P hx hy hK f, hTime] with p hAction hp
  rw [hAction]
  let A : Set (ℝ × Fin 2) := Ioi p.1 ×ˢ univ
  let B : Set (ℝ × Fin 2) := Iic p.1 ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioi.prod MeasurableSet.univ
  have hB : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  let F (q : ℝ × Fin 2) :=
    diracGreenVector P false p.1 p.2 * diracGreenPairingFlat P true f q
  let G (q : ℝ × Fin 2) :=
    diracGreenVector P true p.1 p.2 * diracGreenPairingFlat P false f q
  have hF : IntegrableOn F A diracHilbertVolume := (hRight p.1 hp).const_mul _
  have hG : IntegrableOn G B diracHilbertVolume := (hLeft p.1 hp).const_mul _
  have hEq : (fun q : ℝ × Fin 2 => diracResolventKernel P (p.1,q.1) p.2 q.2 * f q)
      =ᵐ[diracHilbertVolume] A.indicator F + B.indicator G := by
    filter_upwards [hTime] with q hq
    rw [diracResolventKernel_eq_greenVectors P (hPos _ hp) (hPos _ hq)]
    by_cases h : p.1 < q.1
    · have hAq : q ∈ A := ⟨h, mem_univ _⟩
      have hBq : q ∉ B := fun hh => h.not_ge hh.1
      simp [h,hAq,hBq,F,diracGreenPairingFlat,mul_assoc]
    · have hBq : q ∈ B := ⟨le_of_not_gt h, mem_univ _⟩
      have hAq : q ∉ A := fun hh => h hh.1
      simp [h,hAq,hBq,G,diracGreenPairingFlat,mul_assoc]
  rw [integral_congr_ae hEq]
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_indicator_iff hA).2 hF)
    ((integrable_indicator_iff hB).2 hG), integral_indicator hA, integral_indicator hB]
  change (∫ q in A, diracGreenVector P false p.1 p.2 * diracGreenPairingFlat P true f q ∂diracHilbertVolume) +
    (∫ q in B, diracGreenVector P true p.1 p.2 * diracGreenPairingFlat P false f q ∂diracHilbertVolume) = _
  rw [integral_const_mul, integral_const_mul,
    integral_diracGreenPairing_of_flat P true f _ (hRight p.1 hp),
    integral_diracGreenPairing_of_flat P false f _ (hLeft p.1 hp)]
  simp [diracGreenPrimitive, diracGreenVector, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The inverse-kernel action is the frame-transformed Green primitive on the
canonical time domain. The two integrability hypotheses are local at the
left boundary and global at the right, as required at a singular endpoint. -/
theorem diracResolventOperator_ae_greenPrimitive (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace)
    (hRight : Integrable (diracGreenPairingFlat P true f) diracHilbertVolume)
    (hLeft : ∀ s ∈ Ico (0 : ℝ) 1,
      IntegrableOn (diracGreenPairingFlat P false f) (Iic s ×ˢ univ) diracHilbertVolume) :
    ∀ᵐ p ∂diracHilbertVolume, diracResolventOperator P hx hy hK f p =
      (diracFrame P p.1 *ᵥ diracGreenPrimitive P f p.1) p.2 := by
  exact diracResolventOperator_ae_greenPrimitive_of_localPairings P hx hy hK
    (fun t ht => hPos t (Ioo_subset_Ico_self ht)) f (fun _ _ => hRight.integrableOn)
    (fun s hs => hLeft s (Ioo_subset_Ico_self hs))

end SineBetaMom

end
