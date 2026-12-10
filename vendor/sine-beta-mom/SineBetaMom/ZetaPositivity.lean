module

public import SineBetaMom.Statements
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem noisePast_le_space {P : PhaseModel} (hNoise : IsBrownianNoise P) (t : ℝ) :
    noisePast P t ≤ P.space := by
  unfold noisePast
  refine iSup_le fun a => iSup_le fun b => iSup_le fun _ => iSup_le fun _ => ?_
  exact ((hNoise.1 b).sub (hNoise.1 a)).comap_le

private theorem terminalLaw_singleton (δ t : ℝ) : terminalLaw δ {t} = 0 := by
  apply (withDensity_absolutelyContinuous _ _ : terminalLaw δ ≪
    (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi)))
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton t).le) zero_le

/-- Independence and the terminal density exclude every deterministic real point almost surely. -/
theorem ae_notMem_phasePoints {P : PhaseModel} {β δ : ℝ} (hP : IsPhaseModel P β δ) (x : ℝ) :
    ∀ᵐ ω ∂P.law, x ∉ phasePoints P ω := by
  rcases hP with ⟨hprob, hNoise, hSDE, hTerminal, hLaw, hIndep, -, -⟩
  have hAdapted := (hSDE x).1 0
  have hPhase : Measurable (P.phase x 0) := hAdapted.mono (noisePast_le_space hNoise 0) le_rfl
  have hevents : IndepFun (P.phase x 0) P.terminal P.law := by
    rw [IndepFun_iff_Indep]
    apply indep_of_indep_of_le_left hIndep.symm
    exact hAdapted.comap_le.trans (le_iSup (fun t => noisePast P t) 0)
  have hProd := hevents.map_prod_eq_prod_map_map hPhase.aemeasurable hTerminal.aemeasurable
  have hNull (j : ℤ) : P.law {ω | P.phase x 0 ω = P.terminal ω + (2 * Real.pi) * (j : ℝ)} = 0 := by
    let c : ℝ := (2 * Real.pi) * (j : ℝ)
    let E : Set (ℝ × ℝ) := {p | p.1 = p.2 + c}
    have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst (measurable_snd.add_const c)
    have hsection (u : ℝ) : (fun t => (u, t)) ⁻¹' E = {u - c} := by
      ext t
      change u = t + c ↔ t = u - c
      constructor <;> intro h <;> linarith
    change P.law ((fun ω => (P.phase x 0 ω, P.terminal ω)) ⁻¹' E) = 0
    rw [← Measure.map_apply (hPhase.prodMk hTerminal) hE, hProd, Measure.prod_apply hE]
    simp_rw [hsection, hLaw, terminalLaw_singleton, lintegral_zero]
  rw [ae_iff, show {ω | ¬ x ∉ phasePoints P ω} =
    ⋃ j : ℤ, {ω | P.phase x 0 ω = P.terminal ω + (2 * Real.pi) * (j : ℝ)} by
    ext ω
    simp [phasePoints]]
  exact measure_iUnion_null hNull

private theorem finite_truncation {s : Set ℝ} (hlocal : ∀ R, (s ∩ Icc (-R) R).Finite)
    (R : ℝ) : (s ∩ {x | |x| < R}).Finite :=
  (hlocal R).subset fun _ hx => ⟨hx.1, abs_le.mp hx.2.le⟩

private theorem mem_symmetricTruncation {s : Set ℝ} {R x : ℝ}
    (hx : x ∈ symmetricTruncation s R) : x ∈ s := by
  unfold symmetricTruncation at hx
  split_ifs at hx with h
  · exact (h.mem_toFinset.mp hx).1
  · simp at hx

private theorem isClosed_complex_ofReal_image {s : Set ℝ}
    (hlocal : ∀ R, (s ∩ Icc (-R) R).Finite) : IsClosed (Complex.ofReal '' s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  let R := ‖z‖ + 1
  let small := Complex.ofReal '' (s ∩ Icc (-R) R)
  have hsmall : small.Finite := (hlocal R).image _
  have hzsmall : z ∈ smallᶜ := fun h => hz (image_mono inter_subset_left h)
  apply mem_of_superset (inter_mem (ball_mem_nhds z zero_lt_one)
    (hsmall.isClosed.isOpen_compl.mem_nhds hzsmall))
  rintro w ⟨hw, hwsmall⟩ ⟨x, hx, rfl⟩
  have hnorm : |x| ≤ R := calc
    _ = ‖(x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(x : ℂ) - z‖ + ‖z‖ := by simpa using norm_add_le ((x : ℂ) - z) z
    _ ≤ R := by
      rw [← dist_eq_norm]
      dsimp only [R]
      linarith [mem_ball.mp hw]
  exact hwsmall ⟨x, ⟨hx, abs_le.mp hnorm⟩, rfl⟩

private theorem differentiable_truncatedZeta (P : PhaseModel) (ω : P.Sample) (R : ℝ) :
    Differentiable ℂ (truncatedZeta P ω R) := by
  unfold truncatedZeta
  fun_prop

private theorem truncatedZeta_ne_zero {P : PhaseModel} {ω : P.Sample}
    (h0 : 0 ∉ phasePoints P ω) {z : ℂ} (hz : z ∉ Complex.ofReal '' phasePoints P ω) (R : ℝ) :
    truncatedZeta P ω R z ≠ 0 := by
  unfold truncatedZeta
  refine Finset.prod_ne_zero_iff.mpr fun x hx hfactor => hz ⟨x, mem_symmetricTruncation hx, ?_⟩
  have hreal : x ≠ 0 := fun he => h0 (he ▸ mem_symmetricTruncation hx)
  have hcomplex : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hreal
  symm
  simpa only [one_mul] using (div_eq_iff hcomplex).mp (sub_eq_zero.mp hfactor).symm

private theorem tendsto_of_locally_uniform {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly F f atTop) (z : ℂ) :
    Tendsto (fun R => F R z) atTop (𝓝 (f z)) :=
  (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)

private theorem normalized_of_truncatedZeta_limit {P : PhaseModel} {ω : P.Sample} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformly (truncatedZeta P ω) f atTop) : f 0 = 1 := by
  refine tendsto_nhds_unique (tendsto_of_locally_uniform hlim 0) ?_
  simpa only [truncatedZeta, zero_div, sub_zero, Finset.prod_const_one] using
    (tendsto_const_nhds (f := atTop) (x := (1 : ℂ)))

private theorem zero_of_mem_phasePoints {P : PhaseModel} {ω : P.Sample} {f : ℂ → ℂ}
    (h0 : 0 ∉ phasePoints P ω) (hlocal : ∀ R, (phasePoints P ω ∩ Icc (-R) R).Finite)
    (hlim : TendstoLocallyUniformly (truncatedZeta P ω) f atTop)
    {x : ℝ} (hx : x ∈ phasePoints P ω) : f (x : ℂ) = 0 := by
  refine tendsto_nhds_unique (tendsto_of_locally_uniform hlim _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop |x|] with R hR
  symm
  have hxR : x ∈ symmetricTruncation (phasePoints P ω) R := by
    unfold symmetricTruncation
    rw [dite_eq_left (finite_truncation hlocal R)]
    exact (finite_truncation hlocal R).mem_toFinset.mpr ⟨hx, hR⟩
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h => h0 (h ▸ hx))
  exact Finset.prod_eq_zero hxR (by simp [div_self hx0])

/-- The local zero-free case of Hurwitz's theorem, via the maximum modulus principle
for the reciprocals on a smaller disk. -/
private theorem limit_ne_zero_of_locally_uniform {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hF : ∀ R, Differentiable ℂ (F R)) (hf : Differentiable ℂ f) (hf0 : f 0 = 1)
    (hlim : TendstoLocallyUniformly F f atTop) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hnonzero : ∀ R w, w ∈ closedBall z r₀ → F R w ≠ 0) : f z ≠ 0 := by
  have hisolated : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
    by_contra h
    have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by simpa only [not_eventually, not_ne_iff] using h
    have han : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
    have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) hfreq
    exact one_ne_zero (hf0.symm.trans (heq (mem_univ 0)))
  have hnhds : {w | w ≠ z → f w ≠ 0} ∈ 𝓝 z := by
    change ∀ᶠ w in 𝓝 z, w ≠ z → f w ≠ 0
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hisolated
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhds_iff.mp hnhds
  let r := min r₀ (ε / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr₁ : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hr₂ : r ≤ r₀ := min_le_left _ _
  have hSphere (w : ℂ) (hw : w ∈ sphere z r) : f w ≠ 0 := by
    have hdist := mem_sphere.mp hw
    have hwz : w ≠ z := dist_pos.mp (hdist.symm ▸ hr)
    exact hlocal (mem_ball.mpr (hdist.trans_lt hr₁)) hwz
  have hcompact := isCompact_sphere z r
  obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le)
    hf.continuous.norm.continuousOn
  let c := ‖f u‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr (hSphere u hu))
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).mp
    (hlim.tendstoLocallyUniformlyOn (s := sphere z r))
  have hlower : ∀ᶠ R in atTop, ∀ w ∈ sphere z r, c ≤ ‖F R w‖ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) c hc] with R hR w hw
    have hdist := hR w hw
    rw [dist_eq_norm] at hdist
    have htri := norm_sub_norm_le (f w) (F R w)
    have hmu : ‖f u‖ ≤ ‖f w‖ := hmin hw
    dsimp [c] at *
    linarith
  have hcenter : ∀ᶠ R in atTop, c ≤ ‖F R z‖ := by
    filter_upwards [hlower] with R hR
    have hrecip : DiffContOnCl ℂ (fun w => (F R w)⁻¹) (ball z r) := by
      apply DifferentiableOn.diffContOnCl
      exact (hF R).differentiableOn.inv fun w hw => hnonzero R w
        (closedBall_subset_closedBall hr₂ (closure_ball_subset_closedBall hw))
    have hfrontier (w : ℂ) (hw : w ∈ frontier (ball z r)) : ‖(F R w)⁻¹‖ ≤ c⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hc (hR w (frontier_ball_subset_sphere hw))
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hrecip hfrontier
      (subset_closure (mem_ball_self hr))
    change ‖(F R z)⁻¹‖ ≤ c⁻¹ at hmax
    rw [norm_inv] at hmax
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hnonzero R z (mem_closedBall_self hr₀.le))) hc).mp hmax
  have hnorm := (tendsto_of_locally_uniform hlim z).norm
  exact norm_pos_iff.mp (hc.trans_le (ge_of_tendsto hnorm hcenter))

/-- The product is normalized at the origin and has exactly the prescribed phase zeros. -/
theorem ae_zeta_normalized_and_zeroSet_eq {P : PhaseModel} {β δ : ℝ} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) :
    ∀ᵐ ω ∂P.law, ζ ω 0 = 1 ∧ ζ ω ⁻¹' {0} = Complex.ofReal '' phasePoints P ω := by
  obtain ⟨-, -, -, -, -, -, -, hlocallyFinite⟩ := hP
  filter_upwards [hlocallyFinite, hzeta.2] with ω hlocal hζ
  obtain ⟨-, hlocal⟩ := hlocal
  obtain ⟨h0, hdiff, hlim⟩ := hζ
  have hone := normalized_of_truncatedZeta_limit hlim
  refine ⟨hone, ?_⟩
  ext z
  change ζ ω z = 0 ↔ z ∈ Complex.ofReal '' phasePoints P ω
  constructor
  · intro hzero
    by_contra hz
    have hopen := (isClosed_complex_ofReal_image hlocal).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
    have hrootfree (R : ℝ) (w : ℂ) (hw : w ∈ closedBall z (ε / 2)) :
        truncatedZeta P ω R w ≠ 0 :=
      truncatedZeta_ne_zero h0 (hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (half_lt_self hε)))) R
    exact limit_ne_zero_of_locally_uniform (differentiable_truncatedZeta P ω) hdiff hone hlim
      (half_pos hε) hrootfree hzero
  · rintro ⟨x, hx, rfl⟩
    exact zero_of_mem_phasePoints h0 hlocal hlim hx

/-- A deterministic real argument is almost surely not a zero of the zeta function. -/
theorem ae_zeta_eval_ne_zero {P : PhaseModel} {β δ : ℝ} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) (x : ℝ) :
    ∀ᵐ ω ∂P.law, ζ ω (x : ℂ) ≠ 0 := by
  filter_upwards [ae_zeta_normalized_and_zeroSet_eq hP hzeta, ae_notMem_phasePoints hP x] with ω hζ hx
  intro hzero
  have hmem : (x : ℂ) ∈ ζ ω ⁻¹' {0} := hzero
  rw [hζ.2] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact hx (Complex.ofReal_injective hyx ▸ hy)

/-- Strict positivity of the factor in (13), assuming its integrability. -/
theorem correlationFactor_pos_of_integrable {P : PhaseModel} {β δ : ℝ} {ζ : P.Sample → ℂ → ℂ}
    (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hint : Integrable (correlationWeight hm P ζ β x) P.law) :
    0 < correlationFactor hm P ζ β x := by
  have hprob := hP.1
  have hEval (j : Fin m) : ∀ᵐ ω ∂P.law, ζ ω ((x j - x (anchor hm) : ℝ) : ℂ) ≠ 0 :=
    ae_zeta_eval_ne_zero hP hzeta (x j - x (anchor hm))
  have hpos : ∀ᵐ ω ∂P.law, 0 < correlationWeight hm P ζ β x ω := by
    filter_upwards [eventually_all.mpr hEval] with ω hω
    unfold correlationWeight
    exact Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (norm_pos_iff.mpr (hω j)) β
  unfold correlationFactor
  apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hint).mpr
  have hfull : Function.support (correlationWeight hm P ζ β x) =ᵐ[P.law] univ := by
    filter_upwards [hpos] with ω hω
    exact propext (iff_of_true hω.ne' trivial)
  rw [measure_congr hfull, measure_univ]
  exact zero_lt_one

end SineBetaMom

end
