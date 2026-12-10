module

public import SineBetaMom.SupercriticalDCT
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The bounded-continuous test form of spatial-mass convergence in distribution in 2.16. -/
def SpatialMassConvergenceInDistribution (β δ s : ℝ) (P : PhaseModel)
    (ζ : P.Sample → ℂ → ℂ) : Prop :=
  ∀ g : BoundedContinuousFunction ℝ ℝ, Tendsto (fun N : ℕ => ∫ θ, g (jacobiSpatialMass s θ) ∂jacobiLaw β δ N)
    atTop (𝓝 (∫ ω, g (zetaSpatialMass P s ζ ω).toReal ∂P.law))

/-- The premise is the usual weak convergence of the two laws in Mathlib. -/
theorem spatialMassConvergenceInDistribution_iff {β δ s : ℝ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} [∀ N, IsProbabilityMeasure (jacobiLaw β δ N)]
    [IsProbabilityMeasure P.law] (hs : 0 ≤ s) (hzeta : IsZeta P ζ) :
    SpatialMassConvergenceInDistribution β δ s P ζ ↔
      TendstoInDistribution (fun _ θ => jacobiSpatialMass s θ) atTop
        (fun ω => (zetaSpatialMass P s ζ ω).toReal) (jacobiLaw β δ) P.law :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto (μ := jacobiLaw β δ) (μ' := P.law) (l := atTop) ℝ
    (fun _ => (measurable_jacobiSpatialMass hs).aemeasurable)
    (measurable_zetaSpatialMass hzeta s).ennreal_toReal.aemeasurable).symm

private theorem clippedRpow_mem_Icc {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R) (x : ℝ) :
    (min (max x 0) R) ^ p ∈ Icc (0 : ℝ) (R ^ p) := by
  have hmin : 0 ≤ min (max x 0) R := le_min (le_max_right ..) hR.le
  exact ⟨Real.rpow_nonneg hmin _, Real.rpow_le_rpow hmin (min_le_right ..) hp⟩

private noncomputable def clippedRpow (p R : ℝ) (hp : 0 ≤ p) (hR : 0 < R) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (min (max x 0) R) ^ p,
      ((continuous_id.max continuous_const).min continuous_const).rpow_const (fun _ => Or.inr hp)⟩
    (R ^ p) (by
      intro x y
      rw [Real.dist_eq, abs_le]
      obtain ⟨hx₀, hx₁⟩ := clippedRpow_mem_Icc hp hR x
      obtain ⟨hy₀, hy₁⟩ := clippedRpow_mem_Icc hp hR y
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩)

private theorem clippedRpow_le {p R x : ℝ} (hp : 0 ≤ p) (hR : 0 < R) (hx : 0 ≤ x) :
    clippedRpow p R hp hR x ≤ x ^ p := by
  change (min (max x 0) R) ^ p ≤ x ^ p
  rw [max_eq_left hx]
  exact Real.rpow_le_rpow (le_min hx hR.le) (min_le_left ..) hp

private theorem rpow_sub_clippedRpow_le {p q R x : ℝ} (hp : 0 ≤ p)
    (hR : 0 < R) (hx : 0 ≤ x) (hpq : p ≤ q) :
    x ^ p - clippedRpow p R hp hR x ≤ R ^ (p - q) * x ^ q := by
  change x ^ p - (min (max x 0) R) ^ p ≤ _
  rw [max_eq_left hx]
  by_cases H : x ≤ R
  · rw [min_eq_left H, sub_self]
    positivity
  · have hxpos := hR.trans (not_le.mp H)
    have hpow := Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge H) (sub_nonpos.mpr hpq)
    calc
      _ ≤ x ^ p := sub_le_self _ (Real.rpow_nonneg (le_min hx hR.le) _)
      _ = x ^ (p - q) * x ^ q := by rw [← Real.rpow_add hxpos, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx _)

private theorem rpow_le_one_add_rpow {p q x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hpq : p ≤ q) : x ^ p ≤ 1 + x ^ q := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h hp).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hpq).trans (le_add_of_nonneg_left zero_le_one)

theorem integrable_rpow_of_higherMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX₀ : ∀ ω, 0 ≤ X ω)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hmoment : Integrable (fun ω => X ω ^ q) μ) : Integrable (fun ω => X ω ^ p) μ :=
  ((integrable_const (1 : ℝ)).add hmoment).mono_nonneg (hX.pow_const p).aestronglyMeasurable
    (Eventually.of_forall fun ω => Real.rpow_nonneg (hX₀ ω) _)
    (Eventually.of_forall fun ω => rpow_le_one_add_rpow hp (hX₀ ω) hpq)

private theorem dist_integral_rpow_clippedRpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hX₀ : ∀ ω, 0 ≤ X ω) {p q R : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hR : 0 < R)
    (hmoment : Integrable (fun ω => X ω ^ q) μ) :
    dist (∫ ω, X ω ^ p ∂μ) (∫ ω, clippedRpow p R hp hR (X ω) ∂μ) ≤
      R ^ (p - q) * (∫ ω, X ω ^ q ∂μ) := by
  have hPowInt := integrable_rpow_of_higherMoment hX hX₀ hp hpq hmoment
  have hClipInt : Integrable (fun ω => clippedRpow p R hp hR (X ω)) μ := by
    refine Integrable.of_bound (μ := μ)
      (((clippedRpow p R hp hR).continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable)
      (R ^ p) (Eventually.of_forall fun ω => ?_)
    have hb := clippedRpow_mem_Icc hp hR (X ω)
    change ‖(min (max (X ω) 0) R) ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hdiff₀ (ω : Ω) : 0 ≤ X ω ^ p - clippedRpow p R hp hR (X ω) :=
    sub_nonneg.mpr (clippedRpow_le hp hR (hX₀ ω))
  rw [Real.dist_eq, ← integral_sub hPowInt hClipInt, abs_of_nonneg (integral_nonneg hdiff₀), ← integral_const_mul]
  exact integral_mono (hPowInt.sub hClipInt) (hmoment.const_mul _)
    (fun ω => rpow_sub_clippedRpow_le hp hR (hX₀ ω) hpq)

/-- A bounded higher moment makes lower powers uniformly integrable under weak convergence. -/
theorem tendsto_integral_rpow_of_bounded_higherMoment {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MeasurableSpace Ω'] {μ : (N : ℕ) → Measure (Ω N)}
    {ν : Measure Ω'} [∀ N, IsFiniteMeasure (μ N)] [IsFiniteMeasure ν]
    {X : (N : ℕ) → Ω N → ℝ} {Y : Ω' → ℝ}
    (hX : ∀ N, AEMeasurable (X N) (μ N)) (hY : AEMeasurable Y ν)
    (hX₀ : ∀ N ω, 0 ≤ X N ω) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hLaw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, g (X N ω) ∂μ N) atTop (𝓝 (∫ ω, g (Y ω) ∂ν)))
    {p q C : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hXMoment : ∀ᶠ N in atTop, Integrable (fun ω => X N ω ^ q) (μ N))
    (hYMoment : Integrable (fun ω => Y ω ^ q) ν)
    (hCX : ∀ᶠ N in atTop, (∫ ω, X N ω ^ q ∂μ N) ≤ C)
    (hCY : (∫ ω, Y ω ^ q ∂ν) ≤ C) :
    Tendsto (fun N => ∫ ω, X N ω ^ p ∂μ N) atTop (𝓝 (∫ ω, Y ω ^ p ∂ν)) := by
  have hdecay : Tendsto (fun R : ℝ => R ^ (p - q) * C) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR, hRε⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hdecay.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  let g := clippedRpow p R hp hR
  have hweak := Metric.tendsto_nhds.mp (hLaw g) (ε / 3) (by positivity)
  have hYtail : dist (∫ ω, Y ω ^ p ∂ν) (∫ ω, g (Y ω) ∂ν) < ε / 3 :=
    ((dist_integral_rpow_clippedRpow_le hY hY₀ hp hpq.le hR hYMoment).trans
      (mul_le_mul_of_nonneg_left hCY (Real.rpow_nonneg hR.le _))).trans_lt hRε
  filter_upwards [hXMoment, hCX, hweak] with N hXMom hNC hNweak
  have hXtail : dist (∫ ω, X N ω ^ p ∂μ N) (∫ ω, g (X N ω) ∂μ N) < ε / 3 :=
    ((dist_integral_rpow_clippedRpow_le (hX N) (hX₀ N) hp hpq.le hR hXMom).trans
      (mul_le_mul_of_nonneg_left hNC (Real.rpow_nonneg hR.le _))).trans_lt hRε
  have htriangle := dist_triangle4 (∫ ω, X N ω ^ p ∂μ N) (∫ ω, g (X N ω) ∂μ N)
    (∫ ω, g (Y ω) ∂ν) (∫ ω, Y ω ^ p ∂ν)
  rw [dist_comm (∫ ω, g (Y ω) ∂ν)] at htriangle
  linarith

private theorem tendsto_integral_rpow_of_natMoment {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MeasurableSpace Ω'] {μ : (N : ℕ) → Measure (Ω N)}
    {ν : Measure Ω'} [∀ N, IsFiniteMeasure (μ N)] [IsFiniteMeasure ν]
    {X : (N : ℕ) → Ω N → ℝ} {Y : Ω' → ℝ}
    (hX : ∀ N, AEMeasurable (X N) (μ N)) (hY : AEMeasurable Y ν)
    (hX₀ : ∀ N ω, 0 ≤ X N ω) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hLaw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, g (X N ω) ∂μ N) atTop (𝓝 (∫ ω, g (Y ω) ∂ν)))
    {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hpq : p < (m : ℝ))
    (hXMoment : ∀ᶠ N in atTop, Integrable (fun ω => X N ω ^ m) (μ N))
    (hYMoment : Integrable (fun ω => Y ω ^ m) ν)
    (hMoments : Tendsto (fun N => ∫ ω, X N ω ^ m ∂μ N) atTop (𝓝 (∫ ω, Y ω ^ m ∂ν))) :
    Tendsto (fun N => ∫ ω, X N ω ^ p ∂μ N) atTop (𝓝 (∫ ω, Y ω ^ p ∂ν)) := by
  let C := (∫ ω, Y ω ^ m ∂ν) + 1
  have hCY : (∫ ω, Y ω ^ m ∂ν) ≤ C := le_add_of_nonneg_right zero_le_one
  have hCX : ∀ᶠ N in atTop, (∫ ω, X N ω ^ m ∂μ N) ≤ C :=
    (hMoments.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  exact tendsto_integral_rpow_of_bounded_higherMoment hX hY hX₀ hY₀ hLaw hp hpq
    (by simpa only [Real.rpow_natCast] using hXMoment) (by simpa only [Real.rpow_natCast] using hYMoment)
    (by simpa only [Real.rpow_natCast] using hCX) (by simpa only [Real.rpow_natCast] using hCY)

private theorem zetaSpatialNatPower {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} {s : ℝ}
    (hzeta : IsZeta P ζ) {m : ℕ} (hm : 0 < m) (hfin : zetaSpatialMoment P ((m : ℝ) + 1) s ζ < ⊤) :
    (∀ᵐ ω ∂P.law, zetaSpatialMass P s ζ ω < ⊤) ∧
    Integrable (fun ω => (zetaSpatialMass P s ζ ω).toReal ^ m) P.law ∧
    (∫ ω, (zetaSpatialMass P s ζ ω).toReal ^ m ∂P.law) =
      (zetaSpatialMoment P ((m : ℝ) + 1) s ζ).toReal := by
  have hfinite : (∫⁻ ω, zetaSpatialMass P s ζ ω ^ m ∂P.law) ≠ ⊤ := by
    simpa only [zetaSpatialMoment, add_sub_cancel_right, ENNReal.rpow_natCast] using hfin.ne
  have hmeas := (measurable_zetaSpatialMass hzeta s).pow_const m
  have hpow := ae_lt_top hmeas hfinite
  have hae : ∀ᵐ ω ∂P.law, zetaSpatialMass P s ζ ω < ⊤ :=
    hpow.mono fun _ h => (ENNReal.pow_lt_top_iff.mp h).resolve_right hm.ne'
  refine ⟨hae, ?_, ?_⟩
  · simpa only [ENNReal.toReal_pow] using
      (integrable_toReal_iff hmeas.aemeasurable (hpow.mono fun _ h => h.ne)).mpr hfinite
  · simpa only [zetaSpatialMoment, add_sub_cancel_right, ENNReal.rpow_natCast, ENNReal.toReal_pow] using
      integral_toReal hmeas.aemeasurable hpow

private theorem zetaSpatialMoment_eq_ofReal_integral {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    {k s : ℝ} (hk : 1 ≤ k) (hfinite : ∀ᵐ ω ∂P.law, zetaSpatialMass P s ζ ω < ⊤)
    (hint : Integrable (fun ω => (zetaSpatialMass P s ζ ω).toReal ^ (k - 1)) P.law) :
    zetaSpatialMoment P k s ζ =
      ENNReal.ofReal (∫ ω, (zetaSpatialMass P s ζ ω).toReal ^ (k - 1) ∂P.law) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact lintegral_congr_ae (hfinite.mono fun ω h => by
    change zetaSpatialMass P s ζ ω ^ (k - 1) =
      ENNReal.ofReal ((zetaSpatialMass P s ζ ω).toReal ^ (k - 1))
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hk), ENNReal.ofReal_toReal h.ne])

/-- The convergence and finiteness of the residual real moment in Proposition 2.19.
The two limit inputs are (26) and the distributional limit in Proposition 2.16. -/
theorem proposition2_19_of_spatialMassConvergenceInDistribution {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} {β k s : ℝ} (hsharp : theorem2_11) (hβ : 0 < β) (hs : 0 < s) (hk : 1 ≤ k)
    (h₁ : β < 2 * s ^ (2 : ℕ) * (2 * k - (⌈k⌉ : ℝ)))
    (h₂ : 1 < k → β < 4 * (⌈k - 1⌉ : ℝ) * (k - (⌈k - 1⌉ : ℝ)) * s ^ (2 : ℕ))
    (hP : IsPhaseModel P β (k * s)) (hzeta : IsZeta P ζ)
    (hpoint : ∀ m : ℕ, (m : ℝ) * s < k * s → PointwiseZetaJointMomentLimit β (k * s) s m P ζ)
    (hmass : β < 4 * s * (k * s - s) → SpatialMassConvergenceInDistribution β (k * s) s P ζ) :
    zetaSpatialMoment P k s ζ < ⊤ ∧
    Tendsto (fun N : ℕ => ∫ θ, jacobiSpatialMass s θ ^ (k - 1) ∂jacobiLaw β (k * s) N) atTop
      (𝓝 (zetaSpatialMoment P k s ζ).toReal) := by
  have := hP.1
  have hδ : 0 < k * s := mul_pos (zero_lt_one.trans_le hk) hs
  have hprob (N : ℕ) := jacobiLaw_isProbabilityMeasure hβ.le hδ.le N
  by_cases hkeq : k = 1
  · subst k
    have hz : zetaSpatialMoment P 1 s ζ = 1 := by simp [zetaSpatialMoment]
    have heval (N : ℕ) : (∫ θ, jacobiSpatialMass s θ ^ ((1 : ℝ) - 1) ∂jacobiLaw β (1 * s) N) = 1 := by
      have := jacobiLaw_isProbabilityMeasure hβ.le hs.le N
      simp [Measure.real]
    simp only [hz, ENNReal.one_lt_top, ENNReal.toReal_one, heval, true_and]
    exact tendsto_const_nhds
  have hk' : 1 < k := hk.lt_of_ne fun h => hkeq h.symm
  have hp : 0 < k - 1 := sub_pos.mpr hk'
  let m : ℕ := ⌈k - 1⌉₊
  have hpm : k - 1 ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 0 < m := Nat.cast_pos.mp (hp.trans_le hpm)
  have hceil₀ : (m : ℝ) = (⌈k - 1⌉ : ℝ) := natCast_ceil_eq_intCast_ceil hp.le
  have hceil : (⌈k⌉ : ℝ) = (m : ℝ) + 1 := by
    rw [hceil₀, Int.ceil_sub_one, Int.cast_sub, Int.cast_one, sub_add_cancel]
  have h₁' : β < 2 * s * (2 * (k * s) - ((m : ℝ) + 1) * s) := by
    rw [hceil] at h₁
    convert h₁ using 1
    ring
  have h₂' : β < 4 * (m : ℝ) * (k * s - (m : ℝ) * s) * s := by
    specialize h₂ hk'
    rw [← hceil₀] at h₂
    convert h₂ using 1
    ring
  have hmδ : (m : ℝ) * s < k * s := by
    have hprod : 0 < (4 * (m : ℝ) * s) * (k * s - (m : ℝ) * s) :=
      hβ.trans (h₂'.trans_eq (by ring))
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 4 * (m : ℝ) * s)).mp hprod)
  obtain ⟨hfin, hlim⟩ := proposition2_17_of_pointwiseZetaJointMomentLimit hsharp hβ hs h₁' h₂' hP hzeta
    (hpoint m hmδ)
  by_cases hpInt : k - 1 = (m : ℝ)
  · have hkm : k = (m : ℝ) + 1 := by linarith
    refine ⟨hkm ▸ hfin, ?_⟩
    simpa only [hpInt, Real.rpow_natCast, ← hkm] using hlim
  have hmassCond : β < 4 * s * (k * s - s) := by
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    apply h₁'.trans_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sq_nonneg s)]
  obtain ⟨hae, hzInt, hzNat⟩ := zetaSpatialNatPower hzeta hm hfin
  have hYmeas := (measurable_zetaSpatialMass hzeta s).ennreal_toReal.aemeasurable (μ := P.law)
  have hfinMeasure : ∀ N, IsFiniteMeasure (jacobiLaw β (k * s) N) := fun _ => inferInstance
  have hXInt : ∀ᶠ N : ℕ in atTop, Integrable (fun θ => jacobiSpatialMass s θ ^ m) (jacobiLaw β (k * s) N) :=
    (eventually_gt_atTop 0).mono fun _ hN => integrable_jacobiSpatialMass_natPower hsharp hβ hs hN h₁' h₂'
  rw [← hzNat] at hlim
  have hreal := tendsto_integral_rpow_of_natMoment (μ := jacobiLaw β (k * s))
    (ν := P.law) (X := fun _ θ => jacobiSpatialMass s θ) (Y := fun ω => (zetaSpatialMass P s ζ ω).toReal)
    (fun _ => (measurable_jacobiSpatialMass hs.le).aemeasurable) hYmeas
    (fun _ => jacobiSpatialMass_nonneg s) (fun _ => ENNReal.toReal_nonneg) (hmass hmassCond)
    hp.le (hpm.lt_of_ne hpInt) hXInt hzInt hlim
  have hzRealInt := integrable_rpow_of_higherMoment hYmeas (fun _ => ENNReal.toReal_nonneg) hp.le hpm
    (by simpa only [Real.rpow_natCast] using hzInt)
  rw [zetaSpatialMoment_eq_ofReal_integral hk hae hzRealInt,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ⟨ENNReal.ofReal_lt_top, hreal⟩

/-- The exact real branch of Theorem 1.7 conditional on the one-point asymptotic,
the sharp multipoint estimate, and the two stochastic limit inputs. -/
theorem theorem1_7_real_of_spatialMassConvergenceInDistribution (hasym : lemma2_6) (hsharp : theorem2_11)
    (hpoint : ∀ (β δ s : ℝ) (m : ℕ), 0 < β → 0 < s → (m : ℝ) * s < δ →
      ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ), IsPhaseModel P β δ → IsZeta P ζ →
        PointwiseZetaJointMomentLimit β δ s m P ζ)
    (hmass : ∀ (β δ s : ℝ), 0 < β → 0 < s → β < 4 * s * (δ - s) →
      ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ), IsPhaseModel P β δ → IsZeta P ζ →
        SpatialMassConvergenceInDistribution β δ s P ζ) : theorem1_7_real := by
  intro β s k hβ hs hk h₁ h₂ P ζ hP hzeta
  obtain ⟨hfin, hlim⟩ := proposition2_19_of_spatialMassConvergenceInDistribution hsharp hβ hs hk h₁ h₂ hP hzeta
    (fun m hm => hpoint β (k * s) s m hβ hs hm P ζ hP hzeta)
    (fun h => hmass β (k * s) s hβ hs h P ζ hP hzeta)
  exact supercriticalLimit_of_spatialMomentLimit hasym hβ (zero_lt_one.trans_le hk) hs hfin hlim

end SineBetaMom

end
