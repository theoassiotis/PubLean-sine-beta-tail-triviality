module

public import SineBetaMom.DiracGreenLeftSingular
import SineBetaMom.CanonicalLinearUniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private def diracWronskian (u v : Fin 2 → ℝ) : ℝ := u 0*v 1-u 1*v 0

private theorem diracCanonicalWronskian_eq_terminal {P : DiracPath} {H F : ℝ → Fin 2 → ℝ} {a z : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t)
    (hH : AbsolutelyContinuousOnInterval H a 1) (hF : AbsolutelyContinuousOnInterval F a 1)
    (hHD : ∀ᵐ t ∂volume, t ∈ Ioo a 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hFD : ∀ᵐ t ∂volume, t ∈ Ioo a 1 → HasDerivAt F (diracCanonicalRHS P z t (F t)) t) :
    diracWronskian (H a) (F a) = diracWronskian (H 1) (F 1) := by
  have hproj {G : ℝ → Fin 2 → ℝ} (hG : AbsolutelyContinuousOnInterval G a 1) (i : Fin 2) :
      AbsolutelyContinuousOnInterval (fun t => G t i) a 1 :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hG
  have hW : AbsolutelyContinuousOnInterval (fun t => diracWronskian (H t) (F t)) a 1 :=
    ((hproj hH 0).mul (hproj hF 1)).sub ((hproj hH 1).mul (hproj hF 0))
  have hin : Ioo a 1 =ᵐ[volume] uIcc a 1 := by
    rw [uIcc_of_le ha.2.le]
    exact Ioo_ae_eq_Icc
  have hD : ∀ᵐ t ∂volume, t ∈ uIcc a 1 → HasDerivAt (fun t => diracWronskian (H t) (F t)) 0 t := by
    filter_upwards [hHD,hFD,hin] with t hH' hF' ht hi
    have hit := ht.mpr hi
    have hp := hPos t ⟨ha.1.trans hit.1,hit.2⟩
    have h₁ := hasDerivAt_pi.mp (hH' hit)
    have h₂ := hasDerivAt_pi.mp (hF' hit)
    have hW' := ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))
    change HasDerivAt (fun t => diracWronskian (H t) (F t)) _ t at hW'
    convert hW' using 1
    rw [diracCanonicalRHS_eq_components hp z, diracCanonicalRHS_eq_components hp z]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨c,hc⟩ := hW.const_of_ae_hasDerivAt_zero hD
  exact (hc a left_mem_uIcc).trans (hc 1 right_mem_uIcc).symm

private theorem exists_smul_eq_of_diracWronskian_zero {u v : Fin 2 → ℝ} (hu : u ≠ 0)
    (h : diracWronskian u v = 0) : ∃ c : ℝ, v = c • u := by
  unfold diracWronskian at h
  by_cases hu₀ : u 0 = 0
  · have hu₁ : u 1 ≠ 0 := fun h₁ => hu (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 1 / u 1, ?_⟩
    funext i
    fin_cases i
    · have hv₀ : v 0 = 0 := by
        rw [hu₀,zero_mul,zero_sub,neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₁
      simp [hu₀,hv₀]
    · simp [div_mul_cancel₀ _ hu₁]
  · refine ⟨v 0 / u 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hu₀]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hu₀]
      change v 1 * u 0 = v 0 * u 1
      linear_combination h

/-- Vanishing of the mixed left-endpoint term is the only asymptotic input
needed to identify Green eigenvalues with zeros of the terminal pairing. -/
theorem dirac_boundary_zero_of_leftSingular_hasEigenvalue
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    (hRight : ∀ a ∈ Ioo (0 : ℝ) 1, MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2
      (diracHilbertVolume.restrict (Ioi a ×ˢ univ))) {z : ℝ} (hz : z ≠ 0)
    (hEigen : Module.End.HasEigenvalue (diracResolventOperator P hx hy hK).toLinearMap z⁻¹)
    (H : ℝ → Fin 2 → ℝ) (hNonzero : ∀ t ∈ Ioo (0 : ℝ) 1, H t ≠ 0)
    (hAC : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hZero : Tendsto H (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 diracLeftBoundary))
    (hMixed : ∀ f : DiracHilbertSpace, Tendsto (fun t => H t 1 * diracGreenPrimitive P f t 0)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0))
    (hBound : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᵐ t ∂volume, t ∈ Icc a 1 →
      ∀ v : Fin 2 → ℝ, ‖diracCanonicalRHS P z t v‖ ≤ C*‖v‖) :
    H 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 := by
  obtain ⟨f,hf⟩ := hEigen.exists_hasEigenvector
  let F := diracGreenPrimitive P f
  obtain ⟨hF,hRep,hFzero⟩ := diracGreenPrimitive_of_eigenvector_leftSingular P hx hy hK hPos hLeft hRight
    hz f hf.apply_eq_smul
  have hW (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      diracWronskian (H t) (F t) = diracWronskian (H 1) (F 1) :=
    diracCanonicalWronskian_eq_terminal ht hPos (hAC t ht) (hF t ht).1
      (hD.mono fun _ ht' hi => ht' ⟨ht.1.trans hi.1,hi.2⟩) (hF t ht).2
  have hWzero : diracWronskian (H 1) (F 1) = 0 := by
    have hH₁ := ((continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hZero)
    have hl : Tendsto (fun t => diracWronskian (H t) (F t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
      simpa only [F, diracWronskian, Function.comp_def, mul_zero, sub_zero] using (hH₁.mul hFzero).sub (hMixed f)
    have hi : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    have hc : Tendsto (fun t => diracWronskian (H t) (F t)) (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 (diracWronskian (H 1) (F 1))) :=
      tendsto_const_nhds.congr' (hi.mono fun t ht => (hW t ht).symm)
    exact tendsto_nhds_unique' (left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)) hc hl
  obtain ⟨a,ha,hFa⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, F a ≠ 0 := by
    by_contra! h
    apply hf.2
    apply Lp.ext
    have hTime : ∀ᵐ t ∂diracTimeVolume, t ∈ Ioo (0 : ℝ) 1 := by
      have he : Ioo (0 : ℝ) 1 =ᵐ[diracTimeVolume] Ico (0 : ℝ) 1 :=
        (Ioo_ae_eq_Ico (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)
      exact (he.and ae_diracTimeVolume_mem).mono fun _ ht => ht.1.mpr ht.2
    filter_upwards [hRep,Lp.coeFn_zero ℝ 2 diracHilbertVolume,
      (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae hTime]
      with p hp hzero hpt
    rw [hp, hzero]
    change z * (diracFrame P p.1 *ᵥ F p.1) p.2 = _
    rw [h _ hpt, Matrix.mulVec_zero]
    simp
  obtain ⟨c,hc⟩ := exists_smul_eq_of_diracWronskian_zero (hNonzero a ha) ((hW a ha).trans hWzero)
  have hc₀ : c ≠ 0 := fun hz => hFa (by rw [hc,hz,zero_smul])
  obtain ⟨C,hC⟩ := hBound a ha
  have hG : ∀ᵐ t ∂volume, t ∈ Icc a 1 →
      HasDerivAt (F-c • H) (diracCanonicalRHS P z t ((F-c • H) t)) t ∧
        ‖diracCanonicalRHS P z t ((F-c • H) t)‖ ≤ C*‖(F-c • H) t‖ := by
    filter_upwards [(hF a ha).2,hD,hC,(Ioo_ae_eq_Icc (μ := volume) (a := a) (b := (1:ℝ)))]
      with t htF htH htC hi ht
    have ht' := hi.mpr ht
    refine ⟨?_,htC ht _⟩
    convert (htF ht').sub ((htH ⟨ha.1.trans ht'.1,ht'.2⟩).const_smul c) using 1
    simp only [F, Pi.sub_apply, Pi.smul_apply, diracCanonicalRHS, Matrix.mulVec_sub, Matrix.mulVec_smul,
      neg_sub, smul_neg, smul_sub, smul_smul, mul_comm c z]
    abel
  have hAtOne := eq_zero_of_ac_ae_norm_deriv_le ha.2.le ((hF a ha).1.sub ((hAC a ha).const_smul c))
    (show (F-c • H) a = 0 from sub_eq_zero.mpr hc) hG 1 ⟨ha.2.le,le_rfl⟩
  have hFone : F 1 = c • H 1 := sub_eq_zero.mp hAtOne
  have hR := diracGreenPrimitive_rightPairing P f (t := 1) (by norm_num)
  change F 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = _ at hR
  rw [hFone, smul_dotProduct, smul_eq_mul, intervalIntegral.integral_same] at hR
  exact (mul_eq_zero.mp hR).resolve_left hc₀

end SineBetaMom

end
