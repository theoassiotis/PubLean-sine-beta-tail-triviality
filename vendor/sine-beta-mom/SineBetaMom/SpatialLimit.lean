module

public import SineBetaMom.RealMomentLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The compact-uniform coupling from Proposition 2.7 with the zeta identification
in Proposition 2.8 and Remark 2.9. The shared probability space may extend the
given phase-model space. Construction of this coupling is a separate input. -/
structure JacobiZetaCoupling (β δ : ℝ) (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  phaseSample : Sample → P.Sample
  phaseLaw : @MeasurePreserving Sample P.Sample space P.space phaseSample law P.law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (jacobiLaw β δ N)
  locallyUniform : ∀ᵐ ω ∂law, TendstoLocallyUniformly
    (fun N : ℕ => centredQ (angles N ω)) (ζ (phaseSample ω)) atTop

attribute [instance] JacobiZetaCoupling.space

private theorem coupling_isProbabilityMeasure {β δ : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    [IsProbabilityMeasure P.law] (C : JacobiZetaCoupling β δ P ζ) : IsProbabilityMeasure C.law where
  measure_univ := by
    simpa only [C.phaseLaw.map_eq, measure_univ, preimage_univ] using
      (Measure.map_apply (μ := C.law) C.phaseLaw.measurable (MeasurableSet.univ (α := P.Sample))).symm

private theorem measurable_coupledAngles {β δ : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β δ P ζ) (N : ℕ) : Measurable (C.angles N) := by
  cases N with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ N => exact (C.finiteLaw (N + 1) (Nat.succ_pos _)).measurable

private theorem integral_comp_measurePreserving {α η : Type*} [MeasurableSpace α] [MeasurableSpace η]
    {μ : Measure α} {ν : Measure η} {f : α → η} (hf : MeasurePreserving f μ ν)
    {g : η → ℝ} (hg : Measurable g) : (∫ ω, g (f ω) ∂μ) = ∫ ω, g ω ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable, hf.map_eq]

private theorem convergenceOfTests_of_coupled_tendstoInMeasure {β δ : ℝ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} [IsProbabilityMeasure P.law] (C : JacobiZetaCoupling β δ P ζ)
    {X : (N : ℕ) → Angles N → ℝ} {Y : P.Sample → ℝ} (hX : ∀ N, Measurable (X N)) (hY : Measurable Y)
    (h : TendstoInMeasure C.law (fun N ω => X N (C.angles N ω)) atTop (fun ω => Y (C.phaseSample ω)))
    (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ => ∫ θ, g (X N θ) ∂jacobiLaw β δ N) atTop (𝓝 (∫ ω, g (Y ω) ∂P.law)) := by
  have := coupling_isProbabilityMeasure C
  have hX' (N : ℕ) := ((hX N).comp (measurable_coupledAngles C N)).aemeasurable (μ := C.law)
  have hY' := (hY.comp C.phaseLaw.measurable).aemeasurable (μ := C.law)
  have hWeak := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX' hY').mp
    (h.tendstoInDistribution hX') g
  simp only [Function.comp_apply] at hWeak
  have hYeq : (∫ ω, g (Y (C.phaseSample ω)) ∂C.law) = ∫ ω, g (Y ω) ∂P.law :=
    integral_comp_measurePreserving (g := fun ω => g (Y ω)) C.phaseLaw (g.continuous.measurable.comp hY)
  rw [hYeq] at hWeak
  apply hWeak.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact integral_comp_measurePreserving (g := fun θ => g (X N θ)) (C.finiteLaw N hN)
    (g.continuous.measurable.comp (hX N))

/-- The centring factor in Proposition 2.7 has modulus one on the real axis. -/
theorem norm_centredQ_eq_norm_scaledQ {N : ℕ} (θ : Angles N) (x : ℝ) :
    ‖centredQ θ (x : ℂ)‖ = ‖scaledQ θ (x : ℂ)‖ := by
  have h : -Complex.I * (x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [centredQ, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem multipointBound_le_one {m : ℕ} {d : ℝ → ℝ → ℝ} (hd : ∀ u v, 0 ≤ d u v)
    (β δ : ℝ) (r x : Fin m → ℝ) : multipointBound d β δ r x ≤ 1 := by
  have hn (u v a : ℝ) : 0 ≤ (1 + d u v ^ a)⁻¹ :=
    inv_nonneg.mpr (le_trans zero_le_one (le_add_of_nonneg_right (Real.rpow_nonneg (hd u v) _)))
  have h₁ (u v a : ℝ) : (1 + d u v ^ a)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.rpow_nonneg (hd u v) _))
  let f (i j : Fin m) := (1 + d (x i) (x j) ^ (r i * r j / β))⁻¹
  have hpair₀ : 0 ≤ pairProduct f := by
    unfold pairProduct
    apply Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => ?_
    split_ifs <;> first | exact hn .. | exact zero_le_one
  have hpair₁ : pairProduct f ≤ 1 := by
    unfold pairProduct
    apply Finset.prod_le_one₀
    · apply fun _ _ => Finset.prod_nonneg fun _ _ => ?_
      split_ifs <;> first | exact hn .. | exact zero_le_one
    · apply fun _ _ => Finset.prod_le_one₀ (fun _ _ => ?_) (fun _ _ => ?_)
      · split_ifs <;> first | exact hn .. | exact zero_le_one
      · split_ifs <;> first | exact h₁ .. | exact le_rfl
  calc
    multipointBound d β δ r x ≤ 1 * pairProduct f :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun _ _ => hn ..) (fun _ _ => h₁ ..)) hpair₀
    _ ≤ 1 := by simpa only [one_mul] using hpair₁

private theorem lintegral_le_of_ae_tendsto_of_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞} {D : ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (h : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)))
    (hb : ∀ᶠ n in atTop, (∫⁻ ω, F n ω ∂μ) ≤ D) : (∫⁻ ω, G ω ∂μ) ≤ D := calc
  _ = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂μ := lintegral_congr_ae (h.mono fun _ hω => hω.liminf_eq.symm)
  _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂μ) atTop := lintegral_liminf_le hF
  _ ≤ _ := liminf_le_of_frequently_le' hb.frequently

private theorem integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω) {D : ℝ} (hD : 0 ≤ D)
    (h : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal D) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) ≤ D := by
  have hint := (lintegral_ofReal_ne_top_iff_integrable hX.aestronglyMeasurable (Eventually.of_forall hn)).mp
    (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hD).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hn)]

/-- Joint real moments along convergent tuples, using the compact-uniform coupling
and a higher power within the total exponent constraint of Theorem 2.11. -/
theorem tendsto_jointMoment_integral_of_coupling {β δ s : ℝ} {m : ℕ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} (C : JacobiZetaCoupling β δ P ζ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s) (hmδ : (m : ℝ) * s < δ)
    (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) {xN : ℕ → Fin m → ℝ} {x : Fin m → ℝ}
    (hmove : ∀ j, Tendsto (fun N => xN N j) atTop (𝓝 (x j))) :
    Integrable (fun ω => ∏ j, ‖ζ ω (x j : ℂ)‖ ^ (2 * s)) P.law ∧
    (∀ N, 0 < N → Integrable (fun θ => ∏ j, ‖scaledQ θ (xN N j : ℂ)‖ ^ (2 * s)) (jacobiLaw β δ N)) ∧
    Tendsto (fun N => ∫ θ, ∏ j, ‖scaledQ θ (xN N j : ℂ)‖ ^ (2 * s) ∂jacobiLaw β δ N)
      atTop (𝓝 (∫ ω, ∏ j, ‖ζ ω (x j : ℂ)‖ ^ (2 * s) ∂P.law)) := by
  have hδ : 0 < δ := (show 0 ≤ (m : ℝ) * s by positivity).trans_lt hmδ
  have hP' := hP.1
  have hJacobi (N : ℕ) := jacobiLaw_isProbabilityMeasure hβ.le hδ.le N
  have hLaw := coupling_isProbabilityMeasure C
  by_cases hm0 : m = 0
  · subst m
    simp [Measure.real]
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let p := 2 * s
  let q := s + δ / (m : ℝ)
  have hp : 0 ≤ p := by positivity
  have hpq : p < q := by
    have h := (lt_div_iff₀ hm).mpr (by simpa only [mul_comm] using hmδ)
    dsimp [p, q]
    linarith
  have hq : 0 ≤ q := hp.trans hpq.le
  have hsum : (∑ _ : Fin m, q) ≤ 2 * δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, q, mul_add]
    rw [mul_comm (m : ℝ) (δ / (m : ℝ)), div_mul_cancel₀ _ hm.ne']
    linarith
  obtain ⟨D, hD, hbound⟩ := hsharp β δ hβ hδ m (fun _ => q) (fun _ => hq) hsum
  let X (N : ℕ) (θ : Angles N) := ∏ j, ‖scaledQ θ (xN N j : ℂ)‖
  let Y (ω : P.Sample) := ∏ j, ‖ζ ω (x j : ℂ)‖
  have hX (N : ℕ) : Measurable (X N) :=
    Finset.measurable_prod _ fun j _ => ((measurable_scaledQ_real_uncurry N).comp
      (measurable_id.prodMk (measurable_const (a := xN N j)))).norm
  have hY : Measurable Y :=
    Finset.measurable_prod _ fun j _ => (hzeta.1.comp
      (measurable_id.prodMk (measurable_const (a := (x j : ℂ))))).norm
  have hX₀ (N : ℕ) (θ : Angles N) : 0 ≤ X N θ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hY₀ (ω : P.Sample) : 0 ≤ Y ω := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hXexp (N : ℕ) (θ : Angles N) (r : ℝ) :
      (∏ j, ‖scaledQ θ (xN N j : ℂ)‖ ^ r) = X N θ ^ r :=
    Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) _
  have hYexp (ω : P.Sample) (r : ℝ) : (∏ j, ‖ζ ω (x j : ℂ)‖ ^ r) = Y ω ^ r :=
    Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) _
  have hfinite (N : ℕ) (hN : 0 < N) :
      (∫⁻ θ, ENNReal.ofReal (X N θ ^ q) ∂jacobiLaw β δ N) ≤ ENNReal.ofReal D := by
    simp_rw [← hXexp]
    exact (hbound N hN (xN N)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hD.le (multipointBound_le_one (scaledChord_nonneg N) β δ _ _)))
  have hcont : ∀ᵐ ω ∂C.law, Continuous (ζ (C.phaseSample ω)) :=
    C.phaseLaw.quasiMeasurePreserving.ae (hzeta.2.mono fun _ h => h.2.1.continuous)
  have hCoupled : ∀ᵐ ω ∂C.law,
      Tendsto (fun N : ℕ => X N (C.angles N ω)) atTop (𝓝 (Y (C.phaseSample ω))) := by
    filter_upwards [C.locallyUniform, hcont] with ω hω hcontω
    refine tendsto_finsetProd Finset.univ fun j _ => ?_
    have hy := (Complex.continuous_ofReal.tendsto (x j)).comp (hmove j)
    have hnear := ((tendstoLocallyUniformly_iff_forall_tendsto.mp hω) ((x j : ℝ) : ℂ)).comp
      (tendsto_id.prodMk hy)
    simpa only [Function.comp_apply, id_eq, norm_centredQ_eq_norm_scaledQ] using
      (((hcontω.tendsto (x j : ℂ)).comp hy).congr_uniformity hnear).norm
  have hF (N : ℕ) : Measurable (fun ω => ENNReal.ofReal (X N (C.angles N ω) ^ q)) :=
    (((hX N).comp (measurable_coupledAngles C N)).pow_const q).ennreal_ofReal
  have hlimit : (∫⁻ ω, ENNReal.ofReal (Y ω ^ q) ∂P.law) ≤ ENNReal.ofReal D := by
    rw [← C.phaseLaw.lintegral_comp (hY.pow_const q).ennreal_ofReal]
    refine lintegral_le_of_ae_tendsto_of_eventually_le hF (hCoupled.mono fun ω hω => ?_) ?_
    · exact ENNReal.tendsto_ofReal (hω.rpow_const (Or.inr hq))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      rw [(C.finiteLaw N hN).lintegral_comp ((hX N).pow_const q).ennreal_ofReal]
      exact hfinite N hN
  obtain ⟨hYqInt, hYqBound⟩ := integrable_and_integral_le_of_lintegral_ofReal_le (hY.pow_const q)
    (fun ω => Real.rpow_nonneg (hY₀ ω) _) hD.le hlimit
  have hXq (N : ℕ) (hN : 0 < N) := integrable_and_integral_le_of_lintegral_ofReal_le ((hX N).pow_const q)
    (fun θ => Real.rpow_nonneg (hX₀ N θ) _) hD.le (hfinite N hN)
  have hDist := tendstoInMeasure_of_tendsto_ae (fun N =>
    ((hX N).comp (measurable_coupledAngles C N)).aestronglyMeasurable) hCoupled
  have htests := convergenceOfTests_of_coupled_tendstoInMeasure C hX hY hDist
  have hfinMeasure : ∀ N, IsFiniteMeasure (jacobiLaw β δ N) := fun _ => inferInstance
  have hlimitReal := tendsto_integral_rpow_of_bounded_higherMoment (fun N => (hX N).aemeasurable)
    hY.aemeasurable hX₀ hY₀ htests hp hpq
    ((eventually_gt_atTop 0).mono fun N hN => (hXq N hN).1) hYqInt
    ((eventually_gt_atTop 0).mono fun N hN => (hXq N hN).2) hYqBound
  have hYpInt := integrable_rpow_of_higherMoment hY.aemeasurable hY₀ hp hpq.le hYqInt
  have hXpInt (N : ℕ) (hN : 0 < N) :=
    integrable_rpow_of_higherMoment (hX N).aemeasurable (hX₀ N) hp hpq.le (hXq N hN).1
  simp_rw [hXexp, hYexp]
  exact ⟨hYpInt, hXpInt, hlimitReal⟩

/-- Equation (26) from the compact-uniform coupling and a higher power within
the total exponent constraint of Theorem 2.11. -/
theorem pointwiseZetaJointMomentLimit_of_coupling {β δ s : ℝ} {m : ℕ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} (C : JacobiZetaCoupling β δ P ζ) (hsharp : theorem2_11)
    (hβ : 0 < β) (hs : 0 < s) (hmδ : (m : ℝ) * s < δ)
    (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) : PointwiseZetaJointMomentLimit β δ s m P ζ := by
  intro x
  obtain ⟨hYInt, hXInt, hlim⟩ := tendsto_jointMoment_integral_of_coupling C hsharp hβ hs hmδ hP hzeta
    (xN := fun _ => x) (x := x) (fun _ => tendsto_const_nhds)
  have hnonneg (v : Fin m → ℂ) : 0 ≤ ∏ j, ‖v j‖ ^ (2 * s) :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hYeq : zetaJointMoment P ζ s x = ENNReal.ofReal (∫ ω, ∏ j, ‖ζ ω (x j : ℂ)‖ ^ (2 * s) ∂P.law) :=
    (ofReal_integral_eq_lintegral_ofReal hYInt (Eventually.of_forall fun ω => hnonneg (fun j => ζ ω (x j : ℂ)))).symm
  rw [hYeq]
  apply (ENNReal.tendsto_ofReal hlim).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact ofReal_integral_eq_lintegral_ofReal (hXInt N hN)
    (Eventually.of_forall fun θ => hnonneg (fun j => scaledQ θ (x j : ℂ)))

private noncomputable def jacobiPointPower {N : ℕ} (s : ℝ) (θ : Angles N) (x : ℝ) : ℝ :=
  ‖scaledQ θ (x : ℂ)‖ ^ (2 * s)

private noncomputable def zetaPointPower {P : PhaseModel} (ζ : P.Sample → ℂ → ℂ)
    (s : ℝ) (ω : P.Sample) (x : ℝ) : ℝ := ‖ζ ω (x : ℂ)‖ ^ (2 * s)

private theorem measurable_jacobiPointPower (s : ℝ) (N : ℕ) :
    Measurable (Function.uncurry (jacobiPointPower (N := N) s)) :=
  (measurable_scaledQ_real_uncurry N).norm.pow_const _

private theorem measurable_zetaPointPower {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (hzeta : IsZeta P ζ) (s : ℝ) : Measurable (Function.uncurry (zetaPointPower ζ s)) := by
  have hm : Measurable (fun y : P.Sample × ℝ => ζ y.1 (y.2 : ℂ)) :=
    hzeta.1.comp (show Measurable (fun y : P.Sample × ℝ => (y.1, (y.2 : ℂ))) by fun_prop)
  exact hm.norm.pow_const _

private theorem integrable_inv_add_abs_rpow {a : ℝ} (ha : 1 < a) :
    Integrable (fun x : ℝ => (1 + |x| ^ a)⁻¹) := by
  have h := lemma2_18 (m := 1) (a := a) (b := 0) (zero_lt_one.trans ha).le le_rfl
    (by simpa only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero] using ha)
    (by simpa only [Nat.cast_one, one_mul] using ha)
  have heq : (fun t : ℝ => (1 + |t| ^ a)⁻¹) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ =
      euclideanEnvelope (m := 1) a 0 := by
    funext x
    change (1 + |x default| ^ a)⁻¹ = _
    simp only [euclideanEnvelope, Fin.prod_univ_one, pairProduct, lt_self_iff_false, ite_false, mul_one]
    rfl
  exact ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp (heq.symm ▸ h)

private theorem onePoint_multipointBound_eq {d : ℝ → ℝ → ℝ} (β δ s x : ℝ) :
    multipointBound d β δ (fun _ : Fin 1 => 2 * s) (fun _ => x) =
      (1 + d x 0 ^ (4 * (δ - s) * s / β))⁻¹ := by
  simp only [multipointBound, Fin.sum_univ_one, Fin.prod_univ_one, pairProduct, lt_self_iff_false,
    ite_false, mul_one, show (2 * δ - 2 * s) * (2 * s) = 4 * (δ - s) * s by ring]

private theorem eventually_mem_spatialInterval (x : ℝ) : ∀ᶠ N : ℕ in atTop, x ∈ spatialInterval N := by
  have hπ : Tendsto (fun N : ℕ => Real.pi * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  filter_upwards [hπ.eventually_gt_atTop |x|] with N hN
  change -Real.pi * (N : ℝ) ≤ x ∧ x < Real.pi * (N : ℝ)
  rw [neg_mul]
  exact ⟨(neg_le_neg hN.le).trans (neg_abs_le x), (le_abs_self x).trans_lt hN⟩

/-- The scalar principal-chart envelope used in the tail step of Proposition 2.16.
It also bounds the limiting one-point moment at every real position. -/
private theorem exists_integrable_onePoint_majorant {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    {β δ s : ℝ} (hsharp : theorem2_11) (hβ : 0 < β) (hs : 0 < s) (hcrit : β < 4 * s * (δ - s))
    (hpoint : PointwiseZetaJointMomentLimit β δ s 1 P ζ) :
    ∃ D : ℝ → ℝ≥0∞, Measurable D ∧ (∫⁻ x, D x) < ⊤ ∧
      (∀ N, 0 < N → ∀ x ∈ spatialInterval N,
        (∫⁻ θ, ENNReal.ofReal (jacobiPointPower s θ x) ∂jacobiLaw β δ N) ≤ D x) ∧
      ∀ x, (∫⁻ ω, ENNReal.ofReal (zetaPointPower ζ s ω x) ∂P.law) ≤ D x := by
  have hδs : 0 < δ - s := (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * s)).mp (hβ.trans hcrit)
  have hδ : 0 < δ := by linarith
  have hsum : (∑ _ : Fin 1, 2 * s) ≤ 2 * δ := by rw [Fin.sum_univ_one]; linarith
  let a := 4 * (δ - s) * s / β
  have ha : 1 < a := (lt_div_iff₀ hβ).mpr (by linarith only [hcrit])
  obtain ⟨C₁, hC₁, h₁⟩ := hsharp β δ hβ hδ 1 (fun _ => 2 * s) (fun _ => by positivity) hsum
  obtain ⟨C₂, hC₂, h₂⟩ := exists_multipointBound_scaledChord_le_radial β δ (fun _ : Fin 1 => 2 * s)
    hβ (fun _ => by positivity) hsum
  let D (x : ℝ) := C₁ * (C₂ * (1 + |x| ^ a)⁻¹)
  have hD₀ (x : ℝ) : 0 ≤ D x := by dsimp [D]; positivity
  have hDi : Integrable D := ((integrable_inv_add_abs_rpow ha).const_mul C₂).const_mul C₁
  have hDmeas : Measurable D := by
    have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
    exact ((((habs.pow_const a).const_add 1).inv).const_mul C₂).const_mul C₁
  have hDfinite : (∫⁻ x, ENNReal.ofReal (D x)) < ⊤ :=
    ((lintegral_ofReal_ne_top_iff_integrable hDi.aestronglyMeasurable (Eventually.of_forall hD₀)).mpr hDi).lt_top
  have hfinite (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : x ∈ spatialInterval N) :
      (∫⁻ θ, ENNReal.ofReal (jacobiPointPower s θ x) ∂jacobiLaw β δ N) ≤ ENNReal.ofReal (D x) := by
    have hbound := h₂ hN (fun _ => x) (fun _ => hx)
    have hradial : multipointBound (fun u v => |u - v|) β δ (fun _ : Fin 1 => 2 * s) (fun _ => |x|) =
        (1 + |x| ^ a)⁻¹ := by rw [onePoint_multipointBound_eq, sub_zero, abs_abs]
    rw [hradial] at hbound
    have hfinite := (h₁ N hN (fun _ => x)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hC₁.le))
    simpa only [multipointMoment, Fin.prod_univ_one, jacobiPointPower] using hfinite
  refine ⟨fun x => ENNReal.ofReal (D x), hDmeas.ennreal_ofReal, hDfinite, hfinite, fun x => ?_⟩
  have hlim : Tendsto (fun N : ℕ => ∫⁻ θ, ENNReal.ofReal (jacobiPointPower s θ x) ∂jacobiLaw β δ N)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (zetaPointPower ζ s ω x) ∂P.law)) := by
    simpa only [multipointMoment, zetaJointMoment, Fin.prod_univ_one, jacobiPointPower, zetaPointPower] using
      hpoint (fun _ => x)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_mem_spatialInterval x] with N hN hx
  exact hfinite N hN x hx

private theorem tendsto_compactSpatialIntegrals {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    {β δ s : ℝ} (C : JacobiZetaCoupling β δ P ζ) (hzeta : IsZeta P ζ) (hs : 0 < s) (R : ℝ) :
    ∀ᵐ ω ∂C.law, Tendsto (fun N => ∫ x in Icc (-R) R, jacobiPointPower s (C.angles N ω) x) atTop
      (𝓝 (∫ x in Icc (-R) R, zetaPointPower ζ s (C.phaseSample ω) x)) := by
  have hcont : ∀ᵐ ω ∂C.law, Continuous (ζ (C.phaseSample ω)) :=
    C.phaseLaw.quasiMeasurePreserving.ae (hzeta.2.mono fun _ h => h.2.1.continuous)
  filter_upwards [C.locallyUniform, hcont] with ω hω hc
  let K := Complex.ofReal '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hω.tendstoLocallyUniformlyOn (s := K))
  let D (x : ℝ) := (‖ζ (C.phaseSample ω) (x : ℂ)‖ + 1) ^ (2 * s)
  have hDi : IntegrableOn D (Icc (-R) R) :=
    (((hc.comp Complex.continuous_ofReal).norm.add continuous_const).rpow_const
      (fun _ => Or.inr (by positivity))).continuousOn.integrableOn_compact isCompact_Icc
  refine tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall fun N => ((measurable_jacobiPointPower s N).comp measurable_prodMk_left).aestronglyMeasurable)
    ?_ hDi (Eventually.of_forall fun x => ?_)
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one] with N hN
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (-R) R))] with x hx
    have hdist := hN (x : ℂ) ⟨x, hx, rfl⟩
    rw [dist_comm, dist_eq_norm] at hdist
    have hnorm : ‖scaledQ (C.angles N ω) (x : ℂ)‖ ≤ ‖ζ (C.phaseSample ω) (x : ℂ)‖ + 1 := by
      rw [← norm_centredQ_eq_norm_scaledQ]
      linarith [norm_sub_norm_le (centredQ (C.angles N ω) (x : ℂ)) (ζ (C.phaseSample ω) (x : ℂ))]
    unfold jacobiPointPower
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by positivity)
  · have hpoint := ((hω.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x : ℂ))).norm
    simp only [norm_centredQ_eq_norm_scaledQ] at hpoint
    exact hpoint.rpow_const (Or.inr (by positivity))

private theorem tendsto_lintegral_compl_Icc_zero {D : ℝ → ℝ≥0∞} (hD : Measurable D)
    (hDfinite : (∫⁻ x, D x) < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ x in (Icc (-R) R)ᶜ, D x) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := (volume : Measure ℝ))]
  simp_rw [← lintegral_indicator measurableSet_Icc.compl]
  refine tendsto_lintegral_filter_of_dominated_convergence D
    (Eventually.of_forall fun _ => hD.indicator measurableSet_Icc.compl)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)
    hDfinite.ne (Eventually.of_forall fun x => ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop |x|] with R hR
  exact (indicator_of_notMem (notMem_compl_iff.mpr (abs_le.mp hR)) _).symm

private theorem lintegral_lintegral_restrict_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {f : Ω → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    {A : Set ℝ} (hA : MeasurableSet A) {D : ℝ → ℝ≥0∞}
    (hD : ∀ x ∈ A, (∫⁻ ω, f ω x ∂μ) ≤ D x) :
    (∫⁻ ω, ∫⁻ x in A, f ω x ∂volume ∂μ) ≤ ∫⁻ x in A, D x := by
  rw [lintegral_lintegral_swap hf.aemeasurable]
  exact setLIntegral_mono' hA hD

private theorem dist_toReal_lintegral_eq_tail {f : ℝ → ℝ≥0∞} {A B : Set ℝ}
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hfinite : (∫⁻ x in A, f x) < ⊤) :
    dist (∫⁻ x in A, f x).toReal (∫⁻ x in B, f x).toReal = (∫⁻ x in A \ B, f x).toReal := by
  have hBfinite := ((lintegral_mono' (Measure.restrict_mono_set volume hBA) le_rfl :
    (∫⁻ x in B, f x) ≤ ∫⁻ x in A, f x).trans_lt hfinite).ne
  have hTfinite := ((lintegral_mono' (Measure.restrict_mono_set volume Set.sdiff_subset) le_rfl :
    (∫⁻ x in A \ B, f x) ≤ ∫⁻ x in A, f x).trans_lt hfinite).ne
  have hsplit := lintegral_inter_add_sdiff f A hB (μ := (volume : Measure ℝ))
  rw [inter_eq_right.mpr hBA] at hsplit
  rw [← hsplit, ENNReal.toReal_add hBfinite hTfinite, Real.dist_eq, add_sub_cancel_left,
    abs_of_nonneg ENNReal.toReal_nonneg]

private theorem measureReal_toReal_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ≥0∞} (hF : Measurable F) {b : ℝ≥0∞} (hb : b < ⊤)
    (hInt : (∫⁻ ω, F ω ∂μ) ≤ b) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ (F ω).toReal} ≤ b.toReal / ε := by
  have hε₀ := (ENNReal.ofReal_pos.mpr hε).ne'
  have hb' : b / ENNReal.ofReal ε ≠ ⊤ := by finiteness
  have hsubset : {ω | ε ≤ (F ω).toReal} ⊆ {ω | ENNReal.ofReal ε ≤ F ω} := fun ω hω =>
    (ENNReal.ofReal_le_ofReal hω).trans ENNReal.ofReal_toReal_le
  have hmarkov := (measure_mono (μ := μ) hsubset).trans
    (meas_ge_le_lintegral_div hF.aemeasurable hε₀ ENNReal.ofReal_ne_top)
  have hle : μ {ω | ε ≤ (F ω).toReal} ≤ b / ENNReal.ofReal ε :=
    hmarkov.trans (by gcongr)
  simpa only [Measure.real, ENNReal.toReal_div, ENNReal.toReal_ofReal hε.le] using
    ENNReal.toReal_mono hb' hle

private theorem eventually_Icc_subset_spatialInterval (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, Icc (-R) R ⊆ spatialInterval N := by
  have hπ : Tendsto (fun N : ℕ => Real.pi * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  filter_upwards [hπ.eventually_gt_atTop R] with N hN x hx
  exact ⟨by rw [neg_mul]; exact (neg_le_neg hN.le).trans hx.1, hx.2.trans_lt hN⟩

private theorem integral_eq_toReal_lintegral_of_nonneg {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (A : Set ℝ) :
    (∫ x in A, f x) = (∫⁻ x in A, ENNReal.ofReal (f x)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₀) hf.aestronglyMeasurable

/-- Convergence in probability in the proof of Proposition 2.16. The finite
tails are integrated only inside the principal chart. -/
theorem tendstoInMeasure_jacobiSpatialMass_of_coupling {β δ s : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β δ P ζ) (hsharp : theorem2_11) (hβ : 0 < β) (hs : 0 < s)
    (hcrit : β < 4 * s * (δ - s)) (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) :
    (∀ᵐ ω ∂P.law, zetaSpatialMass P s ζ ω < ⊤) ∧
    TendstoInMeasure C.law (fun N ω => jacobiSpatialMass s (C.angles N ω)) atTop
      (fun ω => (zetaSpatialMass P s ζ (C.phaseSample ω)).toReal) := by
  have hδs : 0 < δ - s := (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * s)).mp (hβ.trans hcrit)
  have hδ : 0 < δ := by linarith
  have hprobP := hP.1
  have hprobC := coupling_isProbabilityMeasure C
  have hjac (N : ℕ) := jacobiLaw_isProbabilityMeasure hβ.le hδ.le N
  have hpoint : PointwiseZetaJointMomentLimit β δ s 1 P ζ :=
    pointwiseZetaJointMomentLimit_of_coupling C hsharp hβ hs (by simpa using sub_pos.mp hδs) hP hzeta
  obtain ⟨D, hD, hDfinite, hJpoint, hZpoint⟩ := exists_integrable_onePoint_majorant hsharp hβ hs hcrit hpoint
  let J (N : ℕ) (A : Set ℝ) (θ : Angles N) := ∫⁻ x in A, ENNReal.ofReal (jacobiPointPower s θ x)
  let Z (A : Set ℝ) (ω : P.Sample) := ∫⁻ x in A, ENNReal.ofReal (zetaPointPower ζ s ω x)
  have hJmeas (N : ℕ) (A : Set ℝ) : Measurable (J N A) :=
    (measurable_jacobiPointPower s N).ennreal_ofReal.lintegral_prod_right'
  have hZmeas (A : Set ℝ) : Measurable (Z A) :=
    (measurable_zetaPointPower hzeta s).ennreal_ofReal.lintegral_prod_right'
  have hZuniv (ω : P.Sample) : Z univ ω = zetaSpatialMass P s ζ ω := by
    simp only [Z, Measure.restrict_univ, zetaSpatialMass, zetaPointPower]
  have hZbound (A : Set ℝ) (hA : MeasurableSet A) : (∫⁻ ω, Z A ω ∂P.law) ≤ ∫⁻ x in A, D x :=
    lintegral_lintegral_restrict_le (f := fun ω x => ENNReal.ofReal (zetaPointPower ζ s ω x))
      (measurable_zetaPointPower hzeta s).ennreal_ofReal hA fun x _ => hZpoint x
  have hZfinite : ∀ᵐ ω ∂P.law, Z univ ω < ⊤ := by
    apply ae_lt_top (hZmeas univ)
    have h := hZbound univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    exact (h.trans_lt hDfinite).ne
  refine ⟨by simpa only [hZuniv] using hZfinite, ?_⟩
  have hZfiniteC := C.phaseLaw.quasiMeasurePreserving.ae hZfinite
  let X (N : ℕ) (ω : C.Sample) := jacobiSpatialMass s (C.angles N ω)
  let Y (ω : C.Sample) := (zetaSpatialMass P s ζ (C.phaseSample ω)).toReal
  change TendstoInMeasure C.law X atTop Y
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => Metric.tendsto_nhds.mpr fun η hη => ?_
  have hε' : 0 < ε / 3 := by positivity
  have hη' : 0 < η / 3 := by positivity
  let Tail (R : ℝ) := ∫⁻ x in (Icc (-R) R)ᶜ, D x
  have hTail0 : Tendsto (fun R => (Tail R).toReal / (ε / 3)) atTop (𝓝 0) := by
    simpa only [Tail, Function.comp_apply, ENNReal.toReal_zero, zero_div] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lintegral_compl_Icc_zero hD hDfinite)).div_const (ε / 3)
  obtain ⟨R, -, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hTail0.eventually (gt_mem_nhds hη'))).exists
  let K := Icc (-R) R
  have hK : MeasurableSet K := measurableSet_Icc
  have hTailFin : Tail R < ⊤ := (setLIntegral_le_lintegral _ _).trans_lt hDfinite
  let Xc (N : ℕ) (ω : C.Sample) := ∫ x in K, jacobiPointPower s (C.angles N ω) x
  let Yc (ω : C.Sample) := ∫ x in K, zetaPointPower ζ s (C.phaseSample ω) x
  have hXceq (N : ℕ) (ω : C.Sample) : Xc N ω = (J N K (C.angles N ω)).toReal :=
    integral_eq_toReal_lintegral_of_nonneg ((measurable_jacobiPointPower s N).comp measurable_prodMk_left)
      (fun x => Real.rpow_nonneg (norm_nonneg (scaledQ (C.angles N ω) (x : ℂ))) _) K
  have hYceq (ω : C.Sample) : Yc ω = (Z K (C.phaseSample ω)).toReal :=
    integral_eq_toReal_lintegral_of_nonneg ((measurable_zetaPointPower hzeta s).comp measurable_prodMk_left)
      (fun x => Real.rpow_nonneg (norm_nonneg (ζ (C.phaseSample ω) (x : ℂ))) _) K
  have hXcMeas (N : ℕ) : AEStronglyMeasurable (Xc N) C.law := by
    exact (((hJmeas N K).comp (measurable_coupledAngles C N)).ennreal_toReal).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω => (hXceq N ω).symm)
  have hCompact : TendstoInMeasure C.law Xc atTop Yc :=
    tendstoInMeasure_of_tendsto_ae hXcMeas (tendsto_compactSpatialIntegrals C hzeta hs R)
  have hCompactSmall := ((tendstoInMeasure_iff_measureReal_dist.mp hCompact) (ε / 3) hε').eventually
    (gt_mem_nhds hη')
  have hXtail (N : ℕ) (hN : K ⊆ spatialInterval N) (ω : C.Sample) :
      dist (X N ω) (Xc N ω) = (J N (spatialInterval N \ K) (C.angles N ω)).toReal := by
    have hj : ENNReal.ofReal (jacobiSpatialMass s (C.angles N ω)) = J N (spatialInterval N) (C.angles N ω) :=
      ofReal_jacobiSpatialMass hs.le (C.angles N ω)
    have hXeq : X N ω = (J N (spatialInterval N) (C.angles N ω)).toReal := by
      rw [← hj, ENNReal.toReal_ofReal (jacobiSpatialMass_nonneg s _)]
    rw [hXeq, hXceq]
    have hfinite : J N (spatialInterval N) (C.angles N ω) < ⊤ := hj ▸ ENNReal.ofReal_lt_top
    exact dist_toReal_lintegral_eq_tail hK hN hfinite
  have hYtail (ω : C.Sample) (hω : Z univ (C.phaseSample ω) < ⊤) :
      dist (Yc ω) (Y ω) = (Z Kᶜ (C.phaseSample ω)).toReal := by
    rw [dist_comm, hYceq]
    have hsplit : dist (Z univ (C.phaseSample ω)).toReal (Z K (C.phaseSample ω)).toReal =
        (Z (univ \ K) (C.phaseSample ω)).toReal :=
      dist_toReal_lintegral_eq_tail hK (subset_univ K) hω
    have hcompl : (univ : Set ℝ) \ K = Kᶜ := by ext x; simp
    simpa only [hZuniv, hcompl, Y] using hsplit
  have hGlobalYTail : (∫⁻ ω, Z Kᶜ (C.phaseSample ω) ∂C.law) ≤ Tail R := by
    rw [C.phaseLaw.lintegral_comp (hZmeas Kᶜ)]
    exact hZbound Kᶜ hK.compl
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_Icc_subset_spatialInterval R, hCompactSmall] with N hN hNK hCs
  let A := {ω : C.Sample | ε / 3 ≤ (J N (spatialInterval N \ K) (C.angles N ω)).toReal}
  let B := {ω : C.Sample | ε / 3 ≤ dist (Xc N ω) (Yc ω)}
  let E := {ω : C.Sample | ε / 3 ≤ (Z Kᶜ (C.phaseSample ω)).toReal}
  have hGlobalXTail : (∫⁻ ω, J N (spatialInterval N \ K) (C.angles N ω) ∂C.law) ≤ Tail R := by
    rw [(C.finiteLaw N hN).lintegral_comp (hJmeas N (spatialInterval N \ K))]
    have h :=
      lintegral_lintegral_restrict_le (μ := jacobiLaw β δ N) (A := spatialInterval N \ K)
        (f := fun θ x => ENNReal.ofReal (jacobiPointPower s θ x)) (measurable_jacobiPointPower s N).ennreal_ofReal
        (measurableSet_Ico.diff hK) (fun x hx => hJpoint N hN x hx.1)
    have hsubset : spatialInterval N \ K ⊆ Kᶜ := fun _ hx => hx.2
    exact h.trans (lintegral_mono' (Measure.restrict_mono_set _ hsubset) le_rfl)
  have hA : C.law.real A < η / 3 :=
    (measureReal_toReal_tail_le ((hJmeas N (spatialInterval N \ K)).comp (measurable_coupledAngles C N))
      hTailFin hGlobalXTail hε').trans_lt hR
  have hE : C.law.real E < η / 3 :=
    (measureReal_toReal_tail_le ((hZmeas Kᶜ).comp C.phaseLaw.measurable) hTailFin hGlobalYTail hε').trans_lt hR
  have hsub : {ω | ε ≤ dist (X N ω) (Y ω)} ≤ᵐ[C.law] (A ∪ B) ∪ E := by
    filter_upwards [hZfiniteC] with ω hω
    intro he
    by_contra hnot
    have ha : (J N (spatialInterval N \ K) (C.angles N ω)).toReal < ε / 3 :=
      lt_of_not_ge fun h => hnot (Or.inl (Or.inl h))
    have hb : dist (Xc N ω) (Yc ω) < ε / 3 := lt_of_not_ge fun h => hnot (Or.inl (Or.inr h))
    have he' : (Z Kᶜ (C.phaseSample ω)).toReal < ε / 3 := lt_of_not_ge fun h => hnot (Or.inr h)
    have ht := dist_triangle4 (X N ω) (Xc N ω) (Yc ω) (Y ω)
    rw [hXtail N hNK ω, hYtail ω hω] at ht
    exact not_lt_of_ge he (by linarith)
  have hUnionBound : C.law.real ((A ∪ B) ∪ E) ≤ C.law.real A + C.law.real B + C.law.real E := by
    linarith [measureReal_union_le (μ := C.law) (A ∪ B) E, measureReal_union_le (μ := C.law) A B]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle : C.law.real {ω | ε ≤ dist (X N ω) (Y ω)} ≤ C.law.real ((A ∪ B) ∪ E) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hB : C.law.real B < η / 3 := hCs
  exact hle.trans_lt (hUnionBound.trans_lt (by linarith))

/-- Proposition 2.16 from the compact-uniform Jacobi-to-zeta coupling and Theorem 2.11. -/
theorem proposition2_16_of_coupling {β δ s : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β δ P ζ) (hsharp : theorem2_11) (hβ : 0 < β) (hs : 0 < s)
    (hcrit : β < 4 * s * (δ - s)) (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) :
    (∀ᵐ ω ∂P.law, zetaSpatialMass P s ζ ω < ⊤) ∧ SpatialMassConvergenceInDistribution β δ s P ζ := by
  have := hP.1
  obtain ⟨hfin, hprob⟩ := tendstoInMeasure_jacobiSpatialMass_of_coupling C hsharp hβ hs hcrit hP hzeta
  exact ⟨hfin, convergenceOfTests_of_coupled_tendstoInMeasure C (fun _ => measurable_jacobiSpatialMass hs.le)
    (measurable_zetaSpatialMass hzeta s).ennreal_toReal hprob⟩

/-- The remaining coupling input for arbitrary realizations of the phase model and zeta. -/
def jacobiZetaCouplingExistence : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ → ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ),
    IsPhaseModel P β δ → IsZeta P ζ → Nonempty (JacobiZetaCoupling β δ P ζ)

private theorem pointwiseZetaJointMomentLimit_of_couplingExistence
    (hc : jacobiZetaCouplingExistence) (hsharp : theorem2_11)
    (β δ s : ℝ) (m : ℕ) (hβ : 0 < β) (hs : 0 < s) (hmδ : (m : ℝ) * s < δ)
    (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ) (hP : IsPhaseModel P β δ) (hzeta : IsZeta P ζ) :
    PointwiseZetaJointMomentLimit β δ s m P ζ := by
  have hδ : 0 < δ := (show 0 ≤ (m : ℝ) * s by positivity).trans_lt hmδ
  obtain ⟨C⟩ := hc β δ hβ hδ P ζ hP hzeta
  exact pointwiseZetaJointMomentLimit_of_coupling C hsharp hβ hs hmδ hP hzeta

/-- The integer part of Theorem 1.7 from the sharp estimate, one-point
asymptotic and compact-uniform coupling input. -/
theorem theorem1_7_integer_of_couplingExistence (hasym : lemma2_6) (hsharp : theorem2_11)
    (hc : jacobiZetaCouplingExistence) : theorem1_7_integer :=
  theorem1_7_integer_of_pointwiseZetaJointMomentLimit hasym hsharp
    (pointwiseZetaJointMomentLimit_of_couplingExistence hc hsharp)

/-- The real part of Theorem 1.7 from the sharp estimate, one-point
asymptotic and compact-uniform coupling input. -/
theorem theorem1_7_real_of_couplingExistence (hasym : lemma2_6) (hsharp : theorem2_11)
    (hc : jacobiZetaCouplingExistence) : theorem1_7_real := by
  refine theorem1_7_real_of_spatialMassConvergenceInDistribution hasym hsharp
    (pointwiseZetaJointMomentLimit_of_couplingExistence hc hsharp) ?_
  intro β δ s hβ hs hcrit P ζ hP hzeta
  have hδs : 0 < δ - s := (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * s)).mp (hβ.trans hcrit)
  obtain ⟨C⟩ := hc β δ hβ (by linarith) P ζ hP hzeta
  exact (proposition2_16_of_coupling C hsharp hβ hs hcrit hP hzeta).2

end SineBetaMom

end
