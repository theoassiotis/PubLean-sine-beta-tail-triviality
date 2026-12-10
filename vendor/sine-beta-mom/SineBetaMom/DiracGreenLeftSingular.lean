module

public import SineBetaMom.DiracGreenEigenfunction
public import SineBetaMom.DiracCanonicalAffine
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem ae_diracTime_interior : ∀ᵐ t ∂diracTimeVolume, t ∈ Ioo (0 : ℝ) 1 := by
  have he : Ioo (0 : ℝ) 1 =ᵐ[diracTimeVolume] Ico (0 : ℝ) 1 :=
    (Ioo_ae_eq_Ico (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)
  exact (he.and ae_diracTimeVolume_mem).mono fun _ h => h.1.mpr h.2

private theorem diracGreenPrimitive_pairings_of_leftL2 (P : DiracPath) (f : DiracHilbertSpace)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    (hRight : ∀ s ∈ Ioo (0 : ℝ) 1, MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2
      (diracHilbertVolume.restrict (Ioi s ×ˢ univ))) :
    Integrable (diracGreenPairingFlat P false f) diracHilbertVolume ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn (diracGreenPairingFlat P true f) (Ioi s ×ˢ univ) diracHilbertVolume) ∧
      IntervalIntegrable (diracGreenPairing P false f) volume 0 1 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (diracGreenPairing P true f) volume s 1) := by
  have hLF := integrable_realL2_product hLeft (Lp.memLp f)
  have hRF (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) := integrable_realL2_product (hRight s hs)
    ((Lp.memLp f).mono_measure Measure.restrict_le_self)
  refine ⟨hLF,hRF,intervalIntegrable_diracTime ?_,?_⟩
  · simpa only [integrableOn_univ] using integrable_diracGreenPairing_of_flat P false f univ hLF.integrableOn
  · intro s hs
    apply intervalIntegrable_diracTime_right (Ioo_subset_Icc_self hs)
    exact integrable_diracGreenPairing_of_flat P true f (Ioi s) (hRF s hs)

/-- Only global left-boundary energy is needed for the second coordinate
of the Green primitive to vanish at a singular left endpoint. -/
theorem tendsto_diracGreenPrimitive_second_left (P : DiracPath) (f : DiracHilbertSpace)
    (hL : IntervalIntegrable (diracGreenPairing P false f) volume 0 1) :
    Tendsto (fun t => diracGreenPrimitive P f t 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  have hC := (hL.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 1)).continuousOn
  rw [uIcc_of_le zero_le_one] at hC
  have hc := ((hC 0 ⟨le_rfl,zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto.neg
  have hLim : Tendsto (fun t => -(∫ s in 0..t, diracGreenPairing P false f s)) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same, neg_zero] using hc
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (diracGreenPrimitive_second P f (Ioo_subset_Icc_self ht)).symm

/-- A Green eigenvector on a path with a singular left endpoint satisfies
the canonical equation on compact intervals away from that endpoint. -/
theorem diracGreenPrimitive_of_eigenvector_leftSingular
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    (hRight : ∀ a ∈ Ioo (0 : ℝ) 1, MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2
      (diracHilbertVolume.restrict (Ioi a ×ˢ univ))) {z : ℝ} (hz : z ≠ 0) (f : DiracHilbertSpace)
    (hEigen : diracResolventOperator P hx hy hK f = z⁻¹ • f) :
    let F := diracGreenPrimitive P f
    (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval F a 1 ∧
      (∀ᵐ t ∂volume, t ∈ Ioo a 1 → HasDerivAt F (diracCanonicalRHS P z t (F t)) t)) ∧
    (∀ᵐ p ∂diracHilbertVolume, f p = z * diracFrameCoordinates P F p) ∧
    Tendsto (fun t => F t 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  let F := diracGreenPrimitive P f
  obtain ⟨hLF,hRF,hL,hR⟩ := diracGreenPrimitive_pairings_of_leftL2 P f hLeft hRight
  have hA := diracResolventOperator_ae_greenPrimitive_of_localPairings P hx hy hK hPos f hRF
    (fun _ _ => hLF.integrableOn)
  have hRep : ∀ᵐ p ∂diracHilbertVolume, f p = z*diracFrameCoordinates P F p := by
    rw [hEigen] at hA
    filter_upwards [hA, Lp.coeFn_smul z⁻¹ f] with p hp hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hp
    change z⁻¹ * f p = diracFrameCoordinates P F p at hp
    rw [← hp, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  refine ⟨fun a ha => ⟨absolutelyContinuousOnInterval_diracGreenPrimitive_on P f ha.1.le ha.2.le le_rfl
    (hR a ha) hL, ?_⟩, hRep, tendsto_diracGreenPrimitive_second_left P f hL⟩
  have hRepTime := ae_volume_of_ae_diracTime (ae_diracTime_forall_coordinates hRep)
  filter_upwards [ae_hasDerivAt_diracGreenPrimitive_on P f ha.1.le ha.2.le le_rfl (hR a ha) hL,
    hRepTime] with t hd hr ht
  have he : (fun i => f (t,i)) = z • (diracFrame P t *ᵥ F t) := by
    funext i
    exact hr ⟨ha.1.le.trans ht.1.le,ht.2⟩ i
  have hd' := hd ht
  rw [he, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_neg,
    Matrix.mulVec_mulVec (F t) (diracFrame P t)ᵀ (diracFrame P t)] at hd'
  exact hd'

/-- The terminal pairing for a left-normalized canonical solution gives a
Green eigenfunction, allowing a singular left endpoint. -/
theorem diracResolventOperator_hasEigenvector_of_leftSingular_boundarySolution
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    (hRight : ∀ a ∈ Ioo (0 : ℝ) 1, MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2
      (diracHilbertVolume.restrict (Ioi a ×ˢ univ))) {z : ℝ} (hz : z ≠ 0) (H : ℝ → Fin 2 → ℝ)
    (hAC : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hZero : Tendsto H (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 diracLeftBoundary))
    (hOne : H 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0)
    (hMem : MemLp (diracFrameCoordinates P H) 2 diracHilbertVolume)
    (hNe : hMem.toLp (diracFrameCoordinates P H) ≠ 0) :
    Module.End.HasEigenvector (diracResolventOperator P hx hy hK).toLinearMap z⁻¹
      (hMem.toLp (diracFrameCoordinates P H)) := by
  let f := hMem.toLp (diracFrameCoordinates P H)
  let F := diracGreenPrimitive P f
  let C := H 1 - z • F 1
  obtain ⟨hLF,hRF,hL,hR⟩ := diracGreenPrimitive_pairings_of_leftL2 P f hLeft hRight
  have hRepTime := ae_volume_of_ae_diracTime (ae_diracTime_forall_coordinates hMem.coeFn_toLp)
  have hC (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : H a - z • F a = C := by
    have hACF := absolutelyContinuousOnInterval_diracGreenPrimitive_on P f ha.1.le ha.2.le le_rfl (hR a ha) hL
    have hDiff : ∀ᵐ t ∂volume, t ∈ uIcc a 1 → HasDerivAt (H-z • F) 0 t := by
      have hInterior : Ioo a 1 =ᵐ[volume] uIcc a 1 := by
        rw [uIcc_of_le ha.2.le]
        exact Ioo_ae_eq_Icc
      filter_upwards [hD,ae_hasDerivAt_diracGreenPrimitive_on P f ha.1.le ha.2.le le_rfl (hR a ha) hL,
        hRepTime,hInterior] with t htH htF htRep htI ht
      have ht' := htI.mpr ht
      have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans ht'.1,ht'.2⟩
      have he : (fun i => f (t,i)) = diracFrame P t *ᵥ H t := by
        funext i
        exact htRep (Ioo_subset_Ico_self hti) i
      have hDF := htF ht'
      rw [he, Matrix.mulVec_mulVec (H t) (diracFrame P t)ᵀ (diracFrame P t)] at hDF
      convert (htH hti).sub (hDF.const_smul z) using 1
      simp [diracCanonicalRHS, diracHamiltonian]
    obtain ⟨c,hc⟩ := ((hAC a ha).sub (hACF.const_smul z)).const_of_ae_hasDerivAt_zero hDiff
    exact (hc a left_mem_uIcc).trans (hc 1 right_mem_uIcc).symm
  have hC₂ : C 1 = 0 := by
    have hH := ((continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hZero)
    have hF := tendsto_diracGreenPrimitive_second_left P f hL
    have hLim : Tendsto (fun t => H t 1 - z * F t 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
      simpa [diracLeftBoundary] using hH.sub (tendsto_const_nhds.mul hF :
        Tendsto (fun t => z * F t 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (z*0)))
    have hLim' : Tendsto (fun t => H t 1 - z * F t 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (C 1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (congrFun (hC t ht) 1).symm
    exact tendsto_nhds_unique' (left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)) hLim' hLim
  have hCpair : C ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 := by
    have hF₁ := diracGreenPrimitive_rightPairing P f (t := 1) (by norm_num)
    simp only [intervalIntegral.integral_same] at hF₁
    change F 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 at hF₁
    simp only [C, sub_dotProduct, smul_dotProduct, hOne, hF₁, smul_zero, sub_zero]
  have hC₁ : C 0 = 0 := by
    simpa [diracJ, diracRightBoundary, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hC₂] using hCpair
  have hCzero : C = 0 := by
    funext i
    fin_cases i
    · exact hC₁
    · exact hC₂
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hNe⟩
  change diracResolventOperator P hx hy hK f = z⁻¹ • f
  apply Lp.ext
  filter_upwards [diracResolventOperator_ae_greenPrimitive_of_localPairings P hx hy hK hPos f hRF
      (fun _ _ => hLF.integrableOn), hMem.coeFn_toLp, Lp.coeFn_smul z⁻¹ f,
    (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae ae_diracTime_interior]
    with p hp hpf hpS ht
  have h := sub_eq_zero.mp ((hC p.1 ht).trans hCzero)
  rw [hp,hpS,Pi.smul_apply,hpf]
  unfold diracFrameCoordinates
  rw [h,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hz,one_mul]

end SineBetaMom

end
