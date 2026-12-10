module

public import SineBetaMom.PhaseEulerEquation
public import SineBetaMom.PhaseEulerCommonCells
public import SineBetaMom.PhaseEulerCoefficientContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem phaseEulerUniformLimit_clipped_step_error_L2
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    let Y (n : ℕ) := phaseEulerUniform P β δ spectral a b n x₀
    let σ (n : ℕ) := phaseEulerUniformGrid c d n
    let R (n : ℕ) (ω : P.Sample) := Y n d ω - Y n c ω -
      ∑ j ∈ Finset.range n,
        phaseEulerStep P β δ spectral (σ n j) (σ n (j+1)) (X (σ n j) ω) ω
    (∀ n, MemLp (R n) 2 P.law) ∧ Tendsto (fun n => ∫ ω, R n ω ^ 2 ∂P.law) atTop (𝓝 0) := by
  classical
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let Y (n : ℕ) := phaseEulerUniform P β δ spectral a b n x₀
  let σ (n : ℕ) := phaseEulerUniformGrid c d n
  let R (n : ℕ) (ω : P.Sample) := Y n d ω - Y n c ω -
    ∑ j ∈ Finset.range n,
      phaseEulerStep P β δ spectral (σ n j) (σ n (j+1)) (X (σ n j) ω) ω
  have hσ (n : ℕ) : Monotone (σ n) := monotone_phaseEulerUniformGrid hcd n
  have hσ0 (n : ℕ) : σ n 0 = c := phaseEulerUniformGrid_zero c d n
  have hA (n j : ℕ) : a ≤ σ n j :=
    hc.trans ((hσ0 n).ge.trans (hσ n (Nat.zero_le _)))
  have hXm (t : ℝ) (ht : a ≤ t) :
      @Measurable P.Sample ℝ (noisePast P t) _ (X t) :=
    measurable_phaseEulerUniformLimit_past hab.le hx₀ ht
  have hRLp (n : ℕ) : MemLp (R n) 2 P.law := by
    have hY (t : ℝ) : MemLp (fun ω => Y n t ω - x₀ ω) 2 P.law :=
      phaseEulerUniform_sub_initial_memLp hNoise hab.le hx₀ n t
    have hDiff : MemLp (fun ω => Y n d ω - Y n c ω) 2 P.law := by
      convert (hY d).sub (hY c) using 1
      funext ω
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right, Y]
    have hF : MemLp (fun ω => ∑ j ∈ Finset.range n,
        phaseEulerStep P β δ spectral (σ n j) (σ n (j+1)) (X (σ n j) ω) ω) 2 P.law :=
      memLp_finsetSum _ fun j _ => phaseEulerStep_memLp hNoise (hσ n (Nat.le_succ j)) (hXm _ (hA n j))
    exact hDiff.sub hF
  refine ⟨hRLp, ?_⟩
  obtain ⟨C,hC,hErr⟩ := exists_integral_phaseEulerUniformLimit_error_sq_bound
    hNoise β δ spectral hab hx₀
  let T := d-c
  let L := b-a
  let D := 2*(δ^2*T+1)*T
  have hT : 0 ≤ T := sub_nonneg.mpr hcd
  have hL : 0 ≤ L := sub_nonneg.mpr hab.le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (4*(D+1))
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨κ,hκ,hMod⟩ := phaseEulerUniformLimit_coefficients_uniform_mean hNoise β δ spectral hab hx₀ he
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLmt : Tendsto (fun n : ℕ => 2*L / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2*L)
  have hCmt : Tendsto (fun n : ℕ => 4*C*(n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul (4*C)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLmt.eventually_lt_const hκ, hCmt.eventually_lt_const he]
    with n hn hMesh hSmall
  let τ := phaseEulerUniformGrid a b n
  let ν (i : ℕ) := phaseEulerClip c d (τ i)
  let ξ := σ n
  let W := phaseEulerGrid P β δ spectral τ x₀
  let U (i : ℕ) : P.Sample → ℝ := if τ i ≤ d then W i else 0
  let V (j : ℕ) := X (ξ j)
  let S := Finset.range n ×ˢ Finset.range n
  let A (p : ℕ × ℕ) := phaseEulerIntersectionStart (ν p.1) (ξ p.2)
  let B (p : ℕ × ℕ) := phaseEulerIntersectionEnd (ν p.1) (ν (p.1+1)) (ξ p.2) (ξ (p.2+1))
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab.le n
  have hν : Monotone ν := (monotone_phaseEulerClip c d).comp hτ
  have hξ : Monotone ξ := hσ n
  have hτ0 : τ 0 = a := phaseEulerUniformGrid_zero a b n
  have hτ1 : τ n = b := phaseEulerUniformGrid_last a b hn
  have hν0 : ν 0 = c := phaseEulerClip_of_le_left (hτ0.trans_le hc)
  have hν1 : ν n = d := phaseEulerClip_of_ge_right hcd (hd.trans_eq hτ1.symm)
  have hξ1 : ξ n = d := phaseEulerUniformGrid_last c d hn
  have hInit : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀ := by rw [hτ0]; exact hx₀
  have hU (p : ℕ × ℕ) (_ : p ∈ S) :
      @Measurable P.Sample ℝ (noisePast P (A p)) _ (U p.1) := by
    by_cases hi : τ p.1 ≤ d
    · unfold U
      rw [ite_eq_left hi]
      have hτν : τ p.1 ≤ ν p.1 := by
        unfold ν phaseEulerClip
        rw [min_eq_left hi]
        exact le_max_right _ _
      exact (measurable_phaseEulerGrid_past hτ hInit p.1).mono
        (monotone_noisePast P (hτν.trans (le_max_left _ _))) le_rfl
    · unfold U
      rw [ite_eq_right hi]
      exact measurable_const
  have hV (p : ℕ × ℕ) (_ : p ∈ S) :
      @Measurable P.Sample ℝ (noisePast P (A p)) _ (V p.2) :=
    (hXm _ (hA n p.2)).mono (monotone_noisePast P (le_max_right _ _)) le_rfl
  have hCommon : NonoverlappingTimeCells S A B := nonoverlappingTimeCells_phaseEulerIntersections hν hξ n n
  have hLength : (∑ p ∈ S, (B p - A p)) = T := by
    calc
      _ = ν n - ν 0 := phaseEulerIntersection_total_length hν hξ
        (hν0.trans (hσ0 n).symm) (hν1.trans hξ1.symm)
      _ = _ := by rw [hν0,hν1]
  have hRep (ω : P.Sample) : R n ω = ∑ p ∈ S,
      (phaseEulerStep P β δ spectral (A p) (B p) (U p.1 ω) ω -
        phaseEulerStep P β δ spectral (A p) (B p) (V p.2 ω) ω) := by
    have hEuler : Y n d ω - Y n c ω = ∑ i ∈ Finset.range n,
        phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (W i ω) ω :=
      phaseEulerInterpolated_increment_eq_clipped hτ n x₀ hcd ω
    have hMask : (∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (W i ω) ω) =
        ∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (U i ω) ω := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : τ i ≤ d
      · simp only [U, ite_eq_left hi]
      · have hdτ : d ≤ τ i := le_of_not_ge hi
        have h1 : ν i = d := phaseEulerClip_of_ge_right hcd hdτ
        have h2 : ν (i+1) = d := phaseEulerClip_of_ge_right hcd (hdτ.trans (hτ (Nat.le_succ i)))
        simp only [h1,h2,phaseEulerStep_self]
    have hLeft := sum_phaseEulerStep_intersection hν hξ
      (hν0.trans (hσ0 n).symm) (hν1.trans hξ1.symm) U ω
      (β := β) (δ := δ) (spectral := spectral)
    have hRight := sum_phaseEulerStep_intersection_right hν hξ
      (hν0.trans (hσ0 n).symm) (hν1.trans hξ1.symm) V ω
      (β := β) (δ := δ) (spectral := spectral)
    change Y n d ω - Y n c ω - ∑ j ∈ Finset.range n,
      phaseEulerStep P β δ spectral (ξ j) (ξ (j+1)) (V j ω) ω = _
    rw [hEuler, hMask, hLeft, hRight, ← Finset.sum_sub_distrib]
  have hActive (p : ℕ × ℕ) (hp : p ∈ S) (hAB : A p < B p) :
      (B p - A p) * (∫ ω, phaseCoefficientsSqDist (U p.1 ω) (V p.2 ω) ∂P.law) ≤
        (B p - A p) * (4*C*(n : ℝ)⁻¹ + 2*e) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hAB.le)
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    have hi := Finset.mem_range.mp hp₁
    have hj := Finset.mem_range.mp hp₂
    have hB : B p = min (ν (p.1+1)) (ξ (p.2+1)) := phaseEulerIntersectionEnd_eq_min hAB
    have hτd : τ p.1 ≤ d := by
      by_contra! h
      have hv : ν (p.1+1) = d := phaseEulerClip_of_ge_right hcd
        (h.le.trans (hτ (Nat.le_succ p.1)))
      have ha : d ≤ A p := by
        have h' : ν p.1 = d := phaseEulerClip_of_ge_right hcd h.le
        change d ≤ max (ν p.1) _
        rw [h']
        exact le_max_left _ _
      rw [hB,hv] at hAB
      exact (not_lt_of_ge (ha.trans' (min_le_left _ _))) hAB
    have hτc : c ≤ τ (p.1+1) := by
      by_contra! h
      have hv : ν (p.1+1) = c := phaseEulerClip_of_le_left h.le
      have ha : c ≤ A p := (phaseEulerClip_mem_Icc hcd _).1.trans (le_max_left _ _)
      rw [hB,hv] at hAB
      exact (not_lt_of_ge (ha.trans' (min_le_left _ _))) hAB
    have hτa : τ p.1 ≤ A p := by
      have h : τ p.1 ≤ ν p.1 := by unfold ν phaseEulerClip; rw [min_eq_left hτd]; exact le_max_right _ _
      exact h.trans (le_max_left _ _)
    have hTb : B p ≤ τ (p.1+1) := by
      rw [hB]
      exact (min_le_left _ _).trans (max_le hτc (min_le_left _ _))
    have hσa : ξ p.2 ≤ A p := le_max_right _ _
    have hσb : B p ≤ ξ (p.2+1) := by rw [hB]; exact min_le_right _ _
    have hτξ : |τ p.1 - ξ p.2| ≤ 2*L/(n : ℝ) := by
      have hδ₁ : τ p.1 - ξ p.2 ≤ (d-c)/(n : ℝ) :=
        (sub_le_sub_right (hτa.trans (hAB.le.trans hσb)) _).trans_eq
          (phaseEulerUniformGrid_step c d n p.2)
      have hδ₂ : ξ p.2 - τ p.1 ≤ (b-a)/(n : ℝ) :=
        (sub_le_sub_right (hσa.trans (hAB.le.trans hTb)) _).trans_eq
          (phaseEulerUniformGrid_step a b n p.1)
      have hLen : (d-c)/(n : ℝ) ≤ L/(n : ℝ) :=
        div_le_div_of_nonneg_right (sub_le_sub hd hc) (Nat.cast_nonneg _)
      have hNonneg : 0 ≤ L/(n : ℝ) := div_nonneg hL (Nat.cast_nonneg _)
      rw [mul_div_assoc]
      exact abs_le.mpr ⟨by linarith only [hδ₂, hNonneg],
        by linarith only [hδ₁.trans hLen, hNonneg]⟩
    have hTM : τ p.1 ∈ Icc a b :=
      ⟨hτ0.ge.trans (hτ (Nat.zero_le _)), (hτ hi.le).trans hτ1.le⟩
    have hSM : ξ p.2 ∈ Icc a b := ⟨hA n p.2, (hξ hj.le).trans (hξ1.le.trans hd)⟩
    have hCoarse := hMod (τ p.1) hTM (ξ p.2) hSM (hτξ.trans_lt hMesh)
    have hUm : Measurable (U p.1) := (hU p hp).mono (noisePast_le_space hNoise _) le_rfl
    have hVm : Measurable (V p.2) := (hV p hp).mono (noisePast_le_space hNoise _) le_rfl
    have hXm' : Measurable (X (τ p.1)) := (hXm _ hTM.1).mono (noisePast_le_space hNoise _) le_rfl
    have hEff : U p.1 = Y n (τ p.1) := by
      unfold U
      rw [ite_eq_left hτd]
      funext ω
      exact (phaseEulerInterpolated_at_grid hτ x₀ hi.le ω).symm
    have hLp : MemLp (fun ω => U p.1 ω - X (τ p.1) ω) 2 P.law := by
      rw [hEff]
      have hY := phaseEulerUniform_sub_initial_memLp hNoise hab.le hx₀ n (τ p.1)
        (β := β) (δ := δ) (spectral := spectral)
      have hX := (phaseEulerUniformLimit_L2_at hNoise β δ spectral hab hx₀ hTM).1
      convert hY.sub hX using 1
      funext ω
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right, X, Y]
    have hFine : (∫ ω, phaseCoefficientsSqDist (U p.1 ω) (X (τ p.1) ω) ∂P.law) ≤
        2*(C*(n : ℝ)⁻¹) := by
      calc
        _ ≤ ∫ ω, 2*(U p.1 ω - X (τ p.1) ω)^2 ∂P.law :=
          integral_mono (integrable_phaseCoefficientsSqDist hUm hXm') (hLp.integrable_sq.const_mul 2)
            (fun ω => phaseCoefficientsSqDist_le_two_sq _ _)
        _ = 2*(∫ ω, (U p.1 ω - X (τ p.1) ω)^2 ∂P.law) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hEff]; exact hErr hn hTM) (by norm_num)
    exact (integral_phaseCoefficientsSqDist_triangle hUm hXm' hVm).trans
      (by have h := add_le_add hFine hCoarse; dsimp only [V]; linarith only [h])
  have hQV : (∑ p ∈ S, (B p-A p) *
      (∫ ω, phaseCoefficientsSqDist (U p.1 ω) (V p.2 ω) ∂P.law)) ≤ T * (4*C*(n : ℝ)⁻¹ + 2*e) := by
    rw [← hLength, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    rcases (hCommon.1 p hp).eq_or_lt with h | h
    · rw [h, sub_self, zero_mul, zero_mul]
    · exact hActive p hp h
  have hStage := integral_phaseEulerFrozen_difference_cells_sq_le hNoise S hCommon
    hU hV (β := β) (δ := δ) (spectral := spectral)
  dsimp only at hStage
  rw [hLength] at hStage
  have hRes : (∫ ω, R n ω^2 ∂P.law) ≤ D * (4*C*(n : ℝ)⁻¹ + 2*e) := by
    simp_rw [hRep]
    refine hStage.trans ?_
    have hQ := mul_le_mul_of_nonneg_left hQV (show 0 ≤ 2*(δ^2*T+1) by positivity)
    exact hQ.trans_eq (by unfold D; ring)
  have hBound : D * (4*C*(n : ℝ)⁻¹ + 2*e) ≤ 3*D*e := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hSmall.le (le_rfl (a := 2*e))) hD
    exact h.trans_eq (by ring)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  refine (hRes.trans hBound).trans_lt ?_
  dsimp only [e]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 4*(D+1))]
  nlinarith

/-- The continuous, adapted Euler limit satisfies the raw left-sum phase
equation on every deterministic subinterval of its construction interval. -/
theorem phaseEulerUniformLimit_solves_interval {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    let Q := phaseWithSameNoise P (fun _ t => X t)
    Tendsto (fun n : ℕ =>
      ∫⁻ ω, ENNReal.ofReal
        ((X d ω - X c ω - (∫ t in Icc c d, phaseDrift β δ spectral t (X t ω)) -
          phaseNoiseSum Q spectral c d n ω)^2) ∂P.law) atTop (𝓝 0) := by
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let Q := phaseWithSameNoise P (fun _ t => X t)
  let Y (n : ℕ) := phaseEulerUniform P β δ spectral a b n x₀
  let σ (n : ℕ) := phaseEulerUniformGrid c d n
  let R (n : ℕ) (ω : P.Sample) := Y n d ω - Y n c ω -
    ∑ j ∈ Finset.range n, phaseEulerStep P β δ spectral (σ n j) (σ n (j+1)) (X (σ n j) ω) ω
  let I (ω : P.Sample) := ∫ t in Icc c d, Real.sin (X t ω)
  let S (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum c d n (fun t => Real.sin (X t ω))
  let F (n : ℕ) (ω : P.Sample) := (X d ω - Y n d ω) - (X c ω - Y n c ω)
  let H (n : ℕ) (ω : P.Sample) := δ * (I ω - S n ω)
  let Z (n : ℕ) (ω : P.Sample) := X d ω - X c ω -
    (∫ t in Icc c d, phaseDrift β δ spectral t (X t ω)) - phaseNoiseSum Q spectral c d n ω
  have hcm : c ∈ Icc a b := ⟨hc, hcd.trans hd⟩
  have hdm : d ∈ Icc a b := ⟨hc.trans hcd, hd⟩
  obtain ⟨C, hC, hBound⟩ := exists_integral_phaseEulerUniformLimit_error_sq_bound
    hNoise β δ spectral hab hx₀
  obtain ⟨hRLp, hRT⟩ := phaseEulerUniformLimit_clipped_step_error_L2
    hNoise β δ spectral hab hx₀ hc hd hcd
  obtain ⟨hSLp, hST⟩ := phaseEulerUniformLimit_riemann_L2 hNoise β δ spectral hab hx₀ hc hd hcd
  have hDiff (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      MemLp (fun ω => X t ω - Y n t ω) 2 P.law := by
    have hX := (phaseEulerUniformLimit_L2_at hNoise β δ spectral hab hx₀ ht).1
    have hY := phaseEulerUniform_sub_initial_memLp hNoise hab.le hx₀ n t
      (β := β) (δ := δ) (spectral := spectral)
    convert hX.sub hY using 1
    funext ω
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right, X, Y]
  have hFLp (n : ℕ) : MemLp (F n) 2 P.law := (hDiff n d hdm).sub (hDiff n c hcm)
  have hHLp (n : ℕ) : MemLp (H n) 2 P.law := (hSLp n).const_mul δ
  have hFT : Tendsto (fun n => ∫ ω, F n ω^2 ∂P.law) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hT : Tendsto (fun n : ℕ => (4*C)*(n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul (4*C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hE (t : ℝ) (ht : t ∈ Icc a b) :
        (∫ ω, (X t ω - Y n t ω)^2 ∂P.law) ≤ C*(n : ℝ)⁻¹ := by
      have h : (∫ ω, (X t ω - Y n t ω)^2 ∂P.law) = ∫ ω, (Y n t ω - X t ω)^2 ∂P.law := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by
          change (X t ω - Y n t ω)^2 = (Y n t ω - X t ω)^2
          ring
      exact h.trans_le (hBound hn ht)
    have hC' : (∫ ω, (-(X c ω - Y n c ω))^2 ∂P.law) ≤ C*(n : ℝ)⁻¹ := by
      simp only [neg_sq]
      exact hE c hcm
    have h := integral_sq_add_le_of_memLp (hDiff n d hdm) (hDiff n c hcm).neg
    change (∫ ω, F n ω^2 ∂P.law) ≤ _ at h
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hE d hdm) hC') (by norm_num)).trans_eq
      (by ring))
  have hHT : Tendsto (fun n => ∫ ω, H n ω^2 ∂P.law) atTop (𝓝 0) := by
    have hEq (n : ℕ) : (∫ ω, H n ω^2 ∂P.law) = δ^2 * (∫ ω, (I ω - S n ω)^2 ∂P.law) := by
      simp only [H, mul_pow, integral_const_mul]
    simp_rw [hEq]
    simpa only [mul_zero] using hST.const_mul (δ^2)
  have hZ (n : ℕ) (hn : 0 < n) : Z n =ᵐ[P.law] (F n + R n) + H n := by
    filter_upwards [ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀] with ω hω
    have hSpec : Continuous (fun t : ℝ => spectral * (β / 4) * Real.exp (β*t/4)) := by fun_prop
    have hIntSpec := hSpec.continuousOn.integrableOn_compact (μ := volume) (K := Icc c d) isCompact_Icc
    have hIntSin : IntegrableOn (fun t => Real.sin (X t ω)) (Icc c d) volume :=
      (Real.continuous_sin.comp_continuousOn (hω.mono (Icc_subset_Icc hc hd))).integrableOn_compact
        isCompact_Icc
    have hD : (∫ t in Icc c d, phaseDrift β δ spectral t (X t ω)) =
        phaseEulerSpectral β spectral d - phaseEulerSpectral β spectral c - δ * I ω := by
      unfold phaseDrift I
      rw [integral_sub hIntSpec (hIntSin.const_mul δ),
        show (∫ t in Icc c d, δ * Real.sin (X t ω)) = δ * ∫ t in Icc c d, Real.sin (X t ω)
          from integral_const_mul _ _,
        integral_phaseEulerSpectral_drift β spectral c d hcd]
    have hP := sum_phaseEulerStep_for_uniform_path hn X ω (β := β) (δ := δ)
      (spectral := spectral) (a := c) (b := d)
    change Z n ω = F n ω + R n ω + H n ω
    unfold Z F R H
    rw [hD]
    rw [show (∑ j ∈ Finset.range n,
        phaseEulerStep P β δ spectral (σ n j) (σ n (j+1)) (X (σ n j) ω) ω) = _ from hP]
    dsimp only [Q,S]
    ring
  exact tendsto_lintegral_sq_of_three_errors
    (Eventually.of_forall fun n => ⟨hFLp n, hRLp n, hHLp n⟩)
    ((eventually_gt_atTop (0 : ℕ)).mono hZ) hFT hRT hHT

/-- Endpoint form of the raw phase equation. -/
theorem phaseEulerUniformLimit_solves_endpoint {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    let Q := phaseWithSameNoise P (fun _ t => X t)
    Tendsto (fun n : ℕ =>
      ∫⁻ ω, ENNReal.ofReal
        ((X b ω - X a ω - (∫ t in Icc a b, phaseDrift β δ spectral t (X t ω)) -
          phaseNoiseSum Q spectral a b n ω)^2) ∂P.law) atTop (𝓝 0) :=
  phaseEulerUniformLimit_solves_interval hNoise β δ spectral hab hx₀ le_rfl le_rfl hab.le

/-- Existence of a finite-start solution in exactly the raw-past and
left-point-sum conventions of the phase equation. -/
theorem exists_finiteStartPhaseSolution {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x₀ : P.Sample → ℝ) (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ X : ℝ → P.Sample → ℝ,
      X a = x₀ ∧
      (∀ t ∈ Icc a b, @Measurable P.Sample ℝ (noisePast P t) _ (X t)) ∧
      (∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc a b)) ∧
      ∀ c d : ℝ, a ≤ c → d ≤ b → c ≤ d →
        Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
          ((X d ω - X c ω - (∫ t in Icc c d, phaseDrift β δ spectral t (X t ω)) -
            phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) spectral c d n ω)^2) ∂P.law)
          atTop (𝓝 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨fun _ => x₀, rfl, ?_, Eventually.of_forall fun _ => continuousOn_const, ?_⟩
    · intro t ht
      exact hx₀.mono (monotone_noisePast P ht.1) le_rfl
    · intro c d hc hd hcd
      have hca : c = a := le_antisymm (hcd.trans hd) hc
      have hda : d = a := le_antisymm hd (hc.trans hcd)
      subst c
      subst d
      simp [phaseNoiseSum, phaseWithSameNoise, noiseIncrement]
  · let X := phaseEulerUniformLimit P β δ spectral a b x₀
    refine ⟨X, funext (phaseEulerUniformLimit_start hab.le x₀),
      fun _ ht => measurable_phaseEulerUniformLimit_past hab.le hx₀ ht.1,
      ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀, ?_⟩
    intro c d hc hd hcd
    exact phaseEulerUniformLimit_solves_interval hNoise β δ spectral hab hx₀ hc hd hcd

end SineBetaMom

end
