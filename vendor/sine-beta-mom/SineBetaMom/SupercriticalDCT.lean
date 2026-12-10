module

public import SineBetaMom.RadialIntegrability
public import SineBetaMom.Statements
public import SineBetaMom.MomentIdentity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace SineBetaMom

/-- The limiting joint moment in (26), using the zeta representation of the secular limit. -/
noncomputable def zetaJointMoment {m : ℕ} (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (s : ℝ) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (∏ j, ‖ζ ω (x j : ℂ)‖ ^ (2 * s)) ∂P.law

/-- Equation (26) of arXiv:2602.08739v1. The source proves this using compact-uniform
secular convergence, the product identification, and uniform integrability. -/
def PointwiseZetaJointMomentLimit (β δ s : ℝ) (m : ℕ) (P : PhaseModel)
    (ζ : P.Sample → ℂ → ℂ) : Prop :=
  ∀ x : Fin m → ℝ, Tendsto (fun N : ℕ => multipointMoment β δ N (fun _ => 2 * s) x)
    atTop (𝓝 (zetaJointMoment P ζ s x))

/-- The product of the principal spatial charts for `m` evaluation points at size `N`. -/
noncomputable def spatialBox (m N : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun _ => spatialInterval N)

private theorem measurableSet_spatialBox (m N : ℕ) : MeasurableSet (spatialBox m N) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

private theorem eventually_mem_spatialBox {m : ℕ} (x : Fin m → ℝ) :
    ∀ᶠ N : ℕ in atTop, x ∈ spatialBox m N := by
  have hπ : Tendsto (fun N : ℕ => Real.pi * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  filter_upwards [eventually_all.mpr fun j => hπ.eventually_gt_atTop (|x j|)] with N hx
  refine mem_univ_pi.mpr fun j => ?_
  change -Real.pi * (N : ℝ) ≤ x j ∧ x j < Real.pi * (N : ℝ)
  constructor
  · rw [neg_mul]
    exact (neg_le_neg (hx j).le).trans (neg_abs_le _)
  · exact (le_abs_self _).trans_lt (hx j)

private theorem measurable_q_uncurry (N : ℕ) :
    Measurable (fun z : Angles N × ℂ => q z.1 z.2) := by
  unfold q unitPoint
  fun_prop

theorem measurable_scaledQ_real_uncurry (N : ℕ) :
    Measurable (fun z : Angles N × ℝ => scaledQ z.1 (z.2 : ℂ)) :=
  (measurable_q_uncurry N).comp (show
    Measurable (fun z : Angles N × ℝ => (z.1, Complex.exp (Complex.I * (z.2 : ℂ) / (N : ℂ))))
    by fun_prop)

private theorem measurable_scaledQ_power (N : ℕ) (s : ℝ) :
    Measurable (fun z : Angles N × ℝ => ‖scaledQ z.1 (z.2 : ℂ)‖ ^ (2 * s)) :=
  (measurable_scaledQ_real_uncurry N).norm.pow_const _

private theorem measurable_joint_product {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f : Ω → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : Ω × (Fin m → ℝ) => ∏ j, f z.1 (z.2 j)) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  exact hf.comp (show Measurable (fun z : Ω × (Fin m → ℝ) => (z.1, z.2 j)) by fun_prop)

private theorem measurable_multipointMoment_const {m N : ℕ} {β δ s : ℝ}
    [IsFiniteMeasure (jacobiLaw β δ N)] :
    Measurable (fun x : Fin m → ℝ => multipointMoment β δ N (fun _ => 2 * s) x) := by
  unfold multipointMoment
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact (measurable_joint_product (f := fun θ x => ENNReal.ofReal (‖scaledQ θ (x : ℂ)‖ ^ (2 * s)))
    (measurable_scaledQ_power N s).ennreal_ofReal).lintegral_prod_left'

private theorem rsum_and_delta {β δ s : ℝ} {m : ℕ} (hβ : 0 < β) (hs : 0 < s)
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) :
    0 < δ ∧ (∑ _ : Fin m, 2 * s) ≤ 2 * δ := by
  have hd : 0 < δ - (m : ℝ) * s := by
    by_contra! h
    have : 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hs.le
    linarith
  have hms : 0 ≤ (m : ℝ) * s := by positivity
  refine ⟨by linarith, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem exists_spatialBox_joint_majorant {β δ s : ℝ} {m : ℕ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) :
    ∃ D : (Fin m → ℝ) → ℝ≥0∞, (∫⁻ x, D x) < ⊤ ∧ ∀ N, 0 < N → ∀ x,
      (spatialBox m N).indicator (fun y => multipointMoment β δ N (fun _ => 2 * s) y) x ≤ D x := by
  obtain ⟨hδ, hsum⟩ := rsum_and_delta hβ hs h₂
  obtain ⟨C₁, hC₁, hfinite⟩ := hsharp β δ hβ hδ m (fun _ => 2 * s) (fun _ => by positivity) hsum
  obtain ⟨C₂, -, hint, hchart⟩ := exists_integrable_radial_multipointBound_majorant hβ hs h₁ h₂
  let D (x : Fin m → ℝ) := C₁ *
    (C₂ * multipointBound (fun u v => |u - v|) β δ (fun _ => 2 * s) (fun j => |x j|))
  have hDint : Integrable D := hint.const_mul C₁
  refine ⟨fun x => ENNReal.ofReal (D x), ?_, fun N hN x => ?_⟩
  · apply lt_of_le_of_lt (lintegral_mono fun x => ?_) hDint.hasFiniteIntegral
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · by_cases hx : x ∈ spatialBox m N
    · rw [indicator_of_mem hx]
      exact (hfinite N hN x).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hchart hN x (mem_univ_pi.mp hx)) hC₁.le))
    · rw [indicator_of_notMem hx]
      exact zero_le

/-- The moving-chart dominated convergence step of Proposition 2.17. -/
theorem tendsto_integrals_multipointMoment_on_spatialBox {β δ s : ℝ} {m : ℕ}
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s)
    (hpoint : PointwiseZetaJointMomentLimit β δ s m P ζ) :
    (∫⁻ x : Fin m → ℝ, zetaJointMoment P ζ s x) < ⊤ ∧
    Tendsto (fun N : ℕ => ∫⁻ x in spatialBox m N,
      multipointMoment β δ N (fun _ => 2 * s) x) atTop
        (𝓝 (∫⁻ x : Fin m → ℝ, zetaJointMoment P ζ s x)) := by
  obtain ⟨D, hDfinite, hbound⟩ := exists_spatialBox_joint_majorant hsharp hβ hs h₁ h₂
  let F (N : ℕ) := (spatialBox m N).indicator
    (fun x => multipointMoment β δ N (fun _ => 2 * s) x)
  have hlim (x : Fin m → ℝ) : Tendsto (fun N => F N x) atTop (𝓝 (zetaJointMoment P ζ s x)) := by
    apply (hpoint x).congr'
    filter_upwards [eventually_mem_spatialBox x] with N hN
    exact (indicator_of_mem hN _).symm
  have hzeta : ∀ x, zetaJointMoment P ζ s x ≤ D x := fun x =>
    le_of_tendsto (hlim x) ((eventually_gt_atTop 0).mono fun N hN => hbound N hN x)
  refine ⟨lt_of_le_of_lt (lintegral_mono hzeta) hDfinite, ?_⟩
  simp_rw [← lintegral_indicator (measurableSet_spatialBox m _)]
  refine tendsto_lintegral_filter_of_dominated_convergence D
    (Eventually.of_forall fun N => ?_) ((eventually_gt_atTop 0).mono fun N hN =>
      Eventually.of_forall (hbound N hN)) hDfinite.ne (Eventually.of_forall hlim)
  have hδ := (rsum_and_delta hβ hs h₂).1
  have := jacobiLaw_isProbabilityMeasure hβ.le hδ.le N
  exact measurable_multipointMoment_const.indicator (measurableSet_spatialBox m N)

private theorem lintegral_fin_prod_eq_pow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    (∫⁻ x : Fin m → α, ∏ j, f (x j) ∂(Measure.pi fun _ => μ)) = (∫⁻ t, f t ∂μ) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    let ν : Fin (n + 1) → Measure α := fun _ => μ
    calc
      _ = ∫⁻ x : α × (Fin n → α), f x.1 * ∏ j, f (x.2 j)
          ∂(μ.prod (Measure.pi fun _ => μ)) := by
        rw [← ((measurePreserving_piFinSuccAbove ν 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        rfl
      _ = _ := by
        have hg : Measurable (fun y : Fin n → α => ∏ j, f (y j)) :=
          Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)
        rw [lintegral_prod_mul (g := fun y : Fin n → α => ∏ j, f (y j))
          hf.aemeasurable hg.aemeasurable, ih, pow_succ']

private theorem lintegral_power_eq_spatialJoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {ν : Measure ℝ} [SigmaFinite ν]
    {f : Ω → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) (m : ℕ) :
    (∫⁻ ω, (∫⁻ t, f ω t ∂ν) ^ m ∂μ) =
      ∫⁻ x : Fin m → ℝ, (∫⁻ ω, ∏ j, f ω (x j) ∂μ) ∂(Measure.pi fun _ => ν) := by
  have hpow (ω : Ω) : (∫⁻ t, f ω t ∂ν) ^ m =
      ∫⁻ x : Fin m → ℝ, ∏ j, f ω (x j) ∂(Measure.pi fun _ => ν) :=
    (lintegral_fin_prod_eq_pow (μ := ν) (f := f ω) (hf.comp measurable_prodMk_left) m).symm
  simp_rw [hpow]
  exact lintegral_lintegral_swap (measurable_joint_product hf).aemeasurable

/-- The usual finite spatial integral agrees with its nonnegative integral. -/
theorem ofReal_jacobiSpatialMass {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (θ : Angles N) :
    ENNReal.ofReal (jacobiSpatialMass s θ) =
      ∫⁻ x in spatialInterval N, ENNReal.ofReal (‖scaledQ θ (x : ℂ)‖ ^ (2 * s)) := by
  unfold jacobiSpatialMass
  refine ofReal_integral_eq_lintegral_ofReal ?_
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (scaledQ θ (x : ℂ))) _)
  have hcont : Continuous (fun x : ℝ => ‖scaledQ θ (x : ℂ)‖ ^ (2 * s)) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
    unfold scaledQ q unitPoint
    fun_prop
  exact (hcont.continuousOn.integrableOn_compact (K := Icc (-Real.pi * (N : ℝ))
    (Real.pi * (N : ℝ))) isCompact_Icc).mono_set Ico_subset_Icc_self

private theorem measurable_ofReal_jacobiSpatialMass (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun θ : Angles N => ENNReal.ofReal (jacobiSpatialMass s θ)) := by
  simp_rw [ofReal_jacobiSpatialMass hs]
  exact (measurable_scaledQ_power N s).ennreal_ofReal.lintegral_prod_right'

theorem jacobiSpatialMass_nonneg {N : ℕ} (s : ℝ) (θ : Angles N) :
    0 ≤ jacobiSpatialMass s θ :=
  integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (scaledQ θ (x : ℂ))) _

theorem measurable_jacobiSpatialMass {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun θ : Angles N => jacobiSpatialMass s θ) := by
  have heq (θ : Angles N) : (ENNReal.ofReal (jacobiSpatialMass s θ)).toReal = jacobiSpatialMass s θ :=
    ENNReal.toReal_ofReal (jacobiSpatialMass_nonneg s θ)
  simpa only [heq] using (measurable_ofReal_jacobiSpatialMass N hs).ennreal_toReal

private theorem lintegral_ofReal_jacobiSpatialNatMoment_eq_spatialJoint {N m : ℕ} {β δ s : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    (∫⁻ θ, (ENNReal.ofReal (jacobiSpatialMass s θ)) ^ m ∂jacobiLaw β δ N) =
      ∫⁻ x in spatialBox m N, multipointMoment β δ N (fun _ => 2 * s) x := by
  have := jacobiLaw_isProbabilityMeasure hβ hδ N
  have hTonelli := lintegral_power_eq_spatialJoint (μ := jacobiLaw β δ N)
    (ν := (volume : Measure ℝ).restrict (spatialInterval N))
    (f := fun θ x => ENNReal.ofReal (‖scaledQ θ (x : ℂ)‖ ^ (2 * s)))
    (measurable_scaledQ_power N s).ennreal_ofReal m
  simp_rw [ofReal_jacobiSpatialMass hs]
  rw [spatialBox, volume_pi, Measure.restrict_pi_pi, hTonelli]
  simp_rw [multipointMoment, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]

private theorem jacobiSpatialNatMoment_eq_lintegral_joint {N m : ℕ} {β δ s : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    (∫ θ, jacobiSpatialMass s θ ^ m ∂jacobiLaw β δ N) =
      (∫⁻ x in spatialBox m N, multipointMoment β δ N (fun _ => 2 * s) x).toReal := by
  rw [← lintegral_ofReal_jacobiSpatialNatMoment_eq_spatialJoint hβ hδ hs]
  rw [← integral_toReal ((measurable_ofReal_jacobiSpatialMass N hs).pow_const m).aemeasurable
    (Eventually.of_forall fun θ => ENNReal.pow_lt_top ENNReal.ofReal_lt_top)]
  congr 1
  ext θ
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal]
  exact jacobiSpatialMass_nonneg s θ

/-- Finite chart integer moments are integrable under the conditions of Proposition 2.17. -/
theorem integrable_jacobiSpatialMass_natPower {β δ s : ℝ} {N m : ℕ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s) (hN : 0 < N)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s) :
    Integrable (fun θ => jacobiSpatialMass s θ ^ m) (jacobiLaw β δ N) := by
  have hδ := (rsum_and_delta hβ hs h₂).1
  obtain ⟨D, hDfinite, hbound⟩ := exists_spatialBox_joint_majorant hsharp hβ hs h₁ h₂
  apply (lintegral_ofReal_ne_top_iff_integrable ((measurable_jacobiSpatialMass hs.le).pow_const m).aestronglyMeasurable
    (Eventually.of_forall fun θ => pow_nonneg (jacobiSpatialMass_nonneg s θ) _)).mp
  simp_rw [ENNReal.ofReal_pow (jacobiSpatialMass_nonneg s _)]
  rw [lintegral_ofReal_jacobiSpatialNatMoment_eq_spatialJoint hβ.le hδ.le hs.le,
    ← lintegral_indicator (measurableSet_spatialBox m N)]
  exact ((lintegral_mono (hbound N hN)).trans_lt hDfinite).ne

private theorem measurable_zeta_power_uncurry {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hz : IsZeta P ζ) (s : ℝ) :
    Measurable (fun w : P.Sample × ℝ => ENNReal.ofReal (‖ζ w.1 (w.2 : ℂ)‖ ^ (2 * s))) := by
  have hmeas : Measurable (fun w : P.Sample × ℝ => ζ w.1 (w.2 : ℂ)) :=
    hz.1.comp (show Measurable (fun w : P.Sample × ℝ => (w.1, (w.2 : ℂ))) by fun_prop)
  exact (hmeas.norm.pow_const _).ennreal_ofReal

theorem measurable_zetaSpatialMass {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hz : IsZeta P ζ) (s : ℝ) : Measurable (zetaSpatialMass P s ζ) :=
  (measurable_zeta_power_uncurry hz s).lintegral_prod_right'

private theorem zetaSpatialNatMoment_eq_lintegral_joint {m : ℕ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} [IsFiniteMeasure P.law] (hz : IsZeta P ζ) (s : ℝ) :
    zetaSpatialMoment P ((m : ℝ) + 1) s ζ = ∫⁻ x : Fin m → ℝ, zetaJointMoment P ζ s x := by
  have hTonelli := lintegral_power_eq_spatialJoint (μ := P.law) (ν := volume)
    (f := fun ω t => ENNReal.ofReal (‖ζ ω (t : ℂ)‖ ^ (2 * s)))
    (measurable_zeta_power_uncurry hz s) m
  unfold zetaSpatialMoment zetaSpatialMass zetaJointMoment
  simp_rw [add_sub_cancel_right, ENNReal.rpow_natCast,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _), volume_pi]
  exact hTonelli

/-- Proposition 2.17 conditional on the sharp bound and its pointwise convergence input (26). -/
theorem proposition2_17_of_pointwiseZetaJointMomentLimit {β δ s : ℝ} {m : ℕ}
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s)
    (h₁ : β < 2 * s * (2 * δ - ((m : ℝ) + 1) * s))
    (h₂ : β < 4 * (m : ℝ) * (δ - (m : ℝ) * s) * s)
    (hP : IsPhaseModel P β δ) (hz : IsZeta P ζ)
    (hpoint : PointwiseZetaJointMomentLimit β δ s m P ζ) :
    zetaSpatialMoment P ((m : ℝ) + 1) s ζ < ⊤ ∧
    Tendsto (fun N : ℕ => ∫ θ, jacobiSpatialMass s θ ^ m ∂jacobiLaw β δ N) atTop
      (𝓝 ((zetaSpatialMoment P ((m : ℝ) + 1) s ζ).toReal)) := by
  have := hP.1
  have hδ := (rsum_and_delta hβ hs h₂).1
  rw [zetaSpatialNatMoment_eq_lintegral_joint hz s]
  simp_rw [jacobiSpatialNatMoment_eq_lintegral_joint hβ.le hδ.le hs.le]
  obtain ⟨hfin, hlim⟩ := tendsto_integrals_multipointMoment_on_spatialBox hsharp hβ hs h₁ h₂ hpoint
  exact ⟨hfin, (ENNReal.tendsto_toReal hfin.ne).comp hlim⟩

/-- The substitution `x = N t` in the finite Jacobi partition function. -/
theorem jacobiPartition_eq_spatialMass_div {N : ℕ} (hN : 0 < N) (s : ℝ) (θ : Angles N) :
    jacobiPartition s θ = jacobiSpatialMass s θ / (2 * Real.pi * (N : ℝ)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : ((N : ℝ)⁻¹) • spatialInterval N = angleInterval := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hN'.ne'), inv_inv]
    simp only [smul_eq_mul, spatialInterval, angleInterval, mem_Ico]
    rw [mul_comm (N : ℝ) t]
    exact and_congr (mul_le_mul_iff_of_pos_right hN') (mul_lt_mul_iff_of_pos_right hN')
  let f (x : ℝ) := ‖q θ (unitPoint x)‖ ^ (2 * s)
  have hf (x : ℝ) : ‖scaledQ θ (x : ℂ)‖ ^ (2 * s) = f ((N : ℝ)⁻¹ • x) := by
    have hunit : unitPoint ((N : ℝ)⁻¹ • x) = Complex.exp (Complex.I * (x : ℂ) / (N : ℂ)) := by
      simp only [unitPoint, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv]
      congr 1
      ring
    simp only [f, scaledQ, hunit]
  unfold jacobiPartition angleVolume jacobiSpatialMass
  simp_rw [hf]
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ (inv_pos.mpr hN'), hset,
    Module.finrank_self, pow_one, inv_inv, smul_eq_mul]
  field_simp [hN'.ne', Real.pi_ne_zero]
  rfl

/-- The exact finite identity after substituting the scaling of Theorem 1.7. -/
theorem normalized_moment_eq_spatialMoment {β k s : ℝ} {N : ℕ}
    (hβ : 0 < β) (hk : 0 < k) (hs : 0 < s) (hN : 0 < N) :
    moment β k s N / (N : ℝ) ^ (2 * k ^ (2 : ℕ) * s ^ (2 : ℕ) / β - k + 1) =
      (2 * Real.pi) ^ (1 - k) *
        (onePointMoment β (k * s) N / (N : ℝ) ^ (2 * (k * s) ^ (2 : ℕ) / β)) *
        (∫ θ, jacobiSpatialMass s θ ^ (k - 1) ∂jacobiLaw β (k * s) N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdenom : 0 ≤ 2 * Real.pi * (N : ℝ) := (mul_pos Real.two_pi_pos hN').le
  have hpow : (N : ℝ) ^ (k - 1) * (N : ℝ) ^ (2 * k ^ (2 : ℕ) * s ^ (2 : ℕ) / β - k + 1) =
        (N : ℝ) ^ (2 * (k * s) ^ (2 : ℕ) / β) := by
    rw [← Real.rpow_add hN']
    congr 1
    ring
  have hconstant : (2 * Real.pi) ^ (1 - k) = ((2 * Real.pi) ^ (k - 1))⁻¹ := by
    rw [show 1 - k = -(k - 1) by ring, Real.rpow_neg Real.two_pi_pos.le]
  rw [prove_proposition2_3 β k s N hβ hk hs]
  simp_rw [jacobiPartition_eq_spatialMass_div hN,
    Real.div_rpow (jacobiSpatialMass_nonneg s _) hdenom, integral_div]
  rw [Real.mul_rpow Real.two_pi_pos.le hN'.le, hconstant, ← hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The final reduction of Theorem 1.7 from the finite identity, the one-point
asymptotic, and the convergent residual moment of Proposition 2.19. -/
theorem supercriticalLimit_of_spatialMomentLimit {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    {β k s : ℝ} (hasym : lemma2_6) (hβ : 0 < β) (hk : 0 < k) (hs : 0 < s)
    (hfin : zetaSpatialMoment P k s ζ < ⊤)
    (hspatial : Tendsto (fun N : ℕ => ∫ θ, jacobiSpatialMass s θ ^ (k - 1)
      ∂jacobiLaw β (k * s) N) atTop (𝓝 (zetaSpatialMoment P k s ζ).toReal)) :
    SupercriticalLimit P ζ β k s := by
  refine ⟨hfin, ?_⟩
  have hone := hasym β (k * s) hβ (mul_nonneg hk.le hs.le)
  have hscaled := (tendsto_const_nhds (x := (2 * Real.pi) ^ (1 - k))).mul hone |>.mul hspatial
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (normalized_moment_eq_spatialMoment hβ hk hs hN).symm

/-- The case `k = 1` of Theorem 1.7 reduces to the one-point asymptotic. -/
theorem supercriticalLimit_one {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} {β s : ℝ}
    (hasym : lemma2_6) (hβ : 0 < β) (hs : 0 < s) (hP : IsProbabilityMeasure P.law) :
    SupercriticalLimit P ζ β 1 s := by
  have hz : zetaSpatialMoment P 1 s ζ = 1 := by simp [zetaSpatialMoment]
  refine supercriticalLimit_of_spatialMomentLimit hasym hβ zero_lt_one hs (by simp [hz]) ?_
  have heval (N : ℕ) : (∫ θ, jacobiSpatialMass s θ ^ ((1 : ℝ) - 1)
      ∂jacobiLaw β (1 * s) N) = 1 := by
    have := jacobiLaw_isProbabilityMeasure hβ.le hs.le N
    simp [Measure.real]
  simp only [hz, ENNReal.toReal_one, heval]
  exact tendsto_const_nhds

/-- The integer part of Theorem 1.7, conditional on 2.6, 2.11 and the pointwise
moment convergence established from the secular-function coupling and uniform integrability. -/
theorem theorem1_7_integer_of_pointwiseZetaJointMomentLimit (hasym : lemma2_6)
    (hsharp : theorem2_11)
    (hpoint : ∀ (β δ s : ℝ) (m : ℕ), 0 < β → 0 < s → (m : ℝ) * s < δ →
      ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ), IsPhaseModel P β δ → IsZeta P ζ →
        PointwiseZetaJointMomentLimit β δ s m P ζ) : theorem1_7_integer := by
  intro β s k hβ hs hcrit P ζ hP hzeta
  cases k with
  | zero => norm_num at hcrit; linarith
  | succ m =>
    by_cases hm : m = 0
    · subst m
      simpa using supercriticalLimit_one (ζ := ζ) hasym hβ hs hP.1
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hcrit' : β < 2 * ((m : ℝ) + 1) * s ^ 2 := by simpa only [Nat.cast_succ] using hcrit
    have h₁ : β < 2 * s * (2 * (((m : ℝ) + 1) * s) - ((m : ℝ) + 1) * s) := by
      convert hcrit' using 1
      ring
    have h₂ : β < 4 * (m : ℝ) * ((((m : ℝ) + 1) * s) - (m : ℝ) * s) * s := by
      refine hcrit'.trans_le ?_
      calc
        _ ≤ (4 * (m : ℝ)) * s ^ 2 := by
          apply mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
        _ = _ := by ring
    have hδ : (m : ℝ) * s < ((m : ℝ) + 1) * s := by linarith
    rw [Nat.cast_succ] at hP ⊢
    obtain ⟨hfin, hlim⟩ := proposition2_17_of_pointwiseZetaJointMomentLimit hsharp hβ hs h₁ h₂ hP
      hzeta (hpoint β (((m : ℝ) + 1) * s) s m hβ hs hδ P ζ hP hzeta)
    apply supercriticalLimit_of_spatialMomentLimit hasym hβ (by positivity) hs hfin
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using hlim

end SineBetaMom

end
