module

public import SineBetaMom.PhaseEntranceFiniteBoundGrid
public import SineBetaMom.PhaseEulerOrderUniqueness
import SineBetaMom.BrownianNoiseExistenceGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem integral_abs_le_sqrt_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    (∫ ω, |Z ω| ∂μ) ≤ Real.sqrt (∫ ω, Z ω^2 ∂μ) := by
  have hAbs : MemLp (fun ω => |Z ω|) 2 μ := by simpa only [Real.norm_eq_abs] using hZ.norm
  have hOne : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const 1
  have hTwo : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hTwo
    (Eventually.of_forall fun ω => abs_nonneg (Z ω)) (Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hAbs) (by simpa using hOne)
  simpa only [mul_one, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul, one_pow, Real.sqrt_one] using h

private theorem phaseEulerGrid_zero_spectral (P : PhaseModel) (β δ : ℝ) (τ : ℕ → ℝ) :
    ∀ i ω, phaseEulerGrid P β δ 0 τ (fun _ => 0) i ω = 0 := by
  intro i
  induction i with
  | zero => intro ω; rfl
  | succ i ih =>
    intro ω
    simp [phaseEulerGrid, ih, phaseEulerStep, phaseEulerSpectral]

private theorem phaseEulerUniformLimit_zero_spectral (P : PhaseModel) (β δ a b t : ℝ) (ω : P.Sample) :
    phaseEulerUniformLimit P β δ 0 a b (fun _ => 0) t ω = 0 := by
  have h (n : ℕ) : phaseEulerUniform P β δ 0 a b n (fun _ => 0) t ω = 0 := by
    simp [phaseEulerUniform, phaseEulerInterpolated, phaseEulerGrid_zero_spectral,
      phaseEulerStep, phaseEulerSpectral]
  unfold phaseEulerUniformLimit
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

theorem ae_phaseEulerUniformLimit_nonneg {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hβ : 0 ≤ β) (hSpectral : 0 ≤ spectral)
    (hab : a ≤ b) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b,
      0 ≤ phaseEulerUniformLimit P β δ spectral a b (fun _ => 0) t ω := by
  have h₀ : @Measurable P.Sample ℝ (noisePast P a) _ (fun _ => (0 : ℝ)) := measurable_const
  exact (ae_phaseEulerUniformLimit_le_of_le hNoise hβ hSpectral hab h₀ h₀
    (Eventually.of_forall fun _ => le_rfl) (δ := δ)).mono fun ω h t ht => by
      simpa only [phaseEulerUniformLimit_zero_spectral] using h t ht

theorem exists_phaseEulerUniformGrid_tendsto {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ j : ℕ → ℕ, (∀ k, j k ≤ 32^k) ∧
      Tendsto (fun k => phaseEulerUniformGrid a b (32^k) (j k)) atTop (𝓝[Icc a b] t) := by
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  let u := ((t-a) / L).toNNReal
  have hu : (u : ℝ) = (t-a)/L := Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr ht.1) hL.le)
  have hu1 : (u : ℝ) ≤ 1 := by
    rw [hu, div_le_one hL]
    exact sub_le_sub_right ht.2 _
  let j (k : ℕ) := brownianGridIndex k u
  have hj (k : ℕ) : j k ≤ 32^k := by
    have hFloor : (j k : ℝ) ≤ (u : ℝ) * (32 : ℝ)^k := Nat.floor_le (by positivity)
    have h := hFloor.trans (mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (32 : ℝ)^k by positivity))
    rw [one_mul] at h
    exact_mod_cast h
  have hGrid (k : ℕ) : phaseEulerUniformGrid a b (32^k) (j k) =
      a + L * (brownianGridApprox k u : ℝ) := by
    simp [phaseEulerUniformGrid, brownianGridApprox, brownianGridPoint, j, L, div_eq_mul_inv]
    ring
  have hT : Tendsto (fun k => (brownianGridApprox k u : ℝ)) atTop (𝓝 (u : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hInv : Tendsto (fun k : ℕ => ((32 : ℝ)^k)⁻¹) atTop (𝓝 0) := by
      simp only [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hInv.eventually_lt_const hε] with k hk
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
      (brownianGridApprox_le k u)))]
    exact (brownianGridApprox_sub_lt k u).trans hk
  refine ⟨j, hj, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · have h : a + L * (u : ℝ) = t := by rw [hu]; field_simp; ring
    simp_rw [hGrid]
    have hTc : Tendsto (fun k => a + L * (brownianGridApprox k u : ℝ)) atTop
        (𝓝 (a + L * (u : ℝ))) := tendsto_const_nhds.add (tendsto_const_nhds.mul hT)
    rwa [h] at hTc
  · apply Eventually.of_forall
    intro k
    let τ := phaseEulerUniformGrid a b (32^k)
    have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab.le _
    exact ⟨(phaseEulerUniformGrid_zero a b _).ge.trans (hτ (Nat.zero_le _)),
      (hτ (hj k)).trans (phaseEulerUniformGrid_last a b (by positivity : 0 < (32 : ℕ)^k)).le⟩

private theorem measure_phaseEulerUniformLimit_openHit_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hSpectral : 0 ≤ spectral) (hab : a < b)
    {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    P.law {ω | ∃ t ∈ Icc a b, e < phaseEulerUniformLimit P β δ spectral a b (fun _ => 0) t ω} ≤
      ENNReal.ofReal ((phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a) / e) := by
  let x₀ : P.Sample → ℝ := fun _ => 0
  have hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀ := measurable_const
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let V (k : ℕ) := phaseEulerUniform P β δ spectral a b (32^k) x₀
  let τ (k : ℕ) := phaseEulerUniformGrid a b (32^k)
  let E (k : ℕ) := phaseEulerGrid P β δ spectral (τ k) x₀
  let H (k : ℕ) := {ω | ∃ i ≤ 32^k, e ≤ E k i ω}
  let M := phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a
  have hτ (k : ℕ) : Monotone (τ k) := monotone_phaseEulerUniformGrid hab.le _
  have hτ₀ (k : ℕ) : τ k 0 = a := phaseEulerUniformGrid_zero _ _ _
  have hτ₁ (k : ℕ) : τ k (32^k) = b := phaseEulerUniformGrid_last _ _ (by positivity)
  have hτmem (k i : ℕ) (hi : i ≤ 32^k) : τ k i ∈ Icc a b :=
    ⟨(hτ₀ k).ge.trans (hτ k (Nat.zero_le _)), (hτ k hi).trans (hτ₁ k).le⟩
  have hGrid (k i : ℕ) (hi : i ≤ 32^k) (ω : P.Sample) : V k (τ k i) ω = E k i ω :=
    phaseEulerInterpolated_at_grid (hτ k) x₀ hi ω
  obtain ⟨C,_,hC⟩ := exists_integral_phaseEulerUniformLimit_error_sq_bound hNoise β δ spectral hab hx₀
  let η (k : ℕ) := Real.sqrt (C * ((32 : ℕ)^k : ℝ)⁻¹)
  have hErr (k i : ℕ) (hi : i ≤ 32^k) :
      Integrable (fun ω => |E k i ω - X (τ k i) ω|) P.law ∧
      (∫ ω, |E k i ω - X (τ k i) ω| ∂P.law) ≤ η k := by
    let Z (ω : P.Sample) := V k (τ k i) ω - X (τ k i) ω
    have hV := phaseEulerUniform_sub_initial_memLp hNoise (β := β) (δ := δ)
      (spectral := spectral) (b := b) hab.le hx₀ (32^k) (τ k i)
    have hX := (phaseEulerUniformLimit_L2_at hNoise β δ spectral hab hx₀ (hτmem k i hi)).1
    have hZ : MemLp Z 2 P.law := MemLp.ae_eq
      (Eventually.of_forall fun ω => by
        change (phaseEulerUniform P β δ spectral a b (32^k) x₀ (τ k i) ω - x₀ ω) -
          (X (τ k i) ω - x₀ ω) = Z ω
        exact sub_sub_sub_cancel_right _ _ _) (hV.sub hX)
    simp_rw [← hGrid k i hi]
    refine ⟨?_, (integral_abs_le_sqrt_square hZ).trans (Real.sqrt_le_sqrt ?_)⟩
    · simpa only [Z, Real.norm_eq_abs] using (hZ.integrable (by norm_num)).norm
    · simpa only [Z, V, X, Nat.cast_pow] using
        hC (n := (32 : ℕ)^k) (by positivity) (hτmem k i hi)
  have hNonneg : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, 0 ≤ X t ω :=
    ae_phaseEulerUniformLimit_nonneg hNoise hβ hSpectral hab.le
  have hBound (k : ℕ) : P.law (H k) ≤ ENNReal.ofReal ((M + (δ*(b-a)+1)*η k)/e) := by
    have hX (k : ℕ) : ∀ᵐ ω ∂P.law, ∀ i ≤ 32^k, 0 ≤ X (τ k i) ω :=
      hNonneg.mono fun _ hω i hi => hω _ (hτmem k i hi)
    have h := measure_phaseEulerGrid_hit_le hNoise hβ hδ hSpectral (hτ k) (32^k)
      (hX k) he hπ (hErr k)
    simpa only [H, M, hτ₀, hτ₁] using h
  let U (k : ℕ) := ⋂ j : Ici k, H j.val
  have hU : Monotone U := by
    intro k l hkl ω hω
    simp only [U, mem_iInter] at hω ⊢
    intro i
    exact hω ⟨i.val,hkl.trans i.property⟩
  have hIncl : {ω | ∃ t ∈ Icc a b, e < X t ω} ≤ᵐ[P.law] ⋃ k, U k := by
    filter_upwards [ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral hab hx₀,
      ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀] with ω hω hC hHit
    obtain ⟨t, ht, heX⟩ := hHit
    obtain ⟨j,hj,hjT⟩ := exists_phaseEulerUniformGrid_tendsto hab ht
    have hjMem (k : ℕ) : τ k (j k) ∈ Icc a b := hτmem k _ (hj k)
    have hCont : Tendsto (fun s => X s ω) (𝓝[Icc a b] t) (𝓝 (X t ω)) := hC t ht
    have hXt : Tendsto (fun k => X (τ k (j k)) ω) atTop (𝓝 (X t ω)) :=
      hCont.comp hjT
    let d := (X t ω-e)/2
    have hd : 0 < d := half_pos (sub_pos.mpr heX)
    have hXevent := (Metric.tendsto_nhds.mp hXt) d hd
    have hVevent := (Metric.tendstoUniformlyOn_iff.mp hω) d hd
    have hEv : ∀ᶠ k in atTop, ω ∈ H k := by
      filter_upwards [hXevent,hVevent] with k h1 h2
      refine ⟨j k, hj k, ?_⟩
      have h3 := h2 (τ k (j k)) (hjMem k)
      rw [Real.dist_eq] at h1 h3
      rw [abs_sub_comm] at h3
      rw [← hGrid k (j k) (hj k)]
      change |V k (τ k (j k)) ω-X (τ k (j k)) ω| < d at h3
      dsimp only [d] at h1 h3
      linarith only [neg_le_abs (X (τ k (j k)) ω-X t ω), h1,
        neg_le_abs (V k (τ k (j k)) ω-X (τ k (j k)) ω), h3]
    obtain ⟨k,hk⟩ := eventually_atTop.mp hEv
    exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun j => hk j.val j.property⟩
  have hRank : Tendsto (fun k : ℕ => (((32 : ℕ)^k : ℝ))⁻¹) atTop (𝓝 0) := by
    have hPow : Tendsto (fun k : ℕ => (32 : ℕ)^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hPow
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hRank.const_mul C).sqrt
  have hT : Tendsto (fun k => ENNReal.ofReal ((M + (δ*(b-a)+1)*η k)/e)) atTop
      (𝓝 (ENNReal.ofReal (M/e))) := by
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp (((hη.const_mul _).const_add M).div_const e)
  refine (measure_mono_ae hIncl).trans ?_
  rw [hU.measure_iUnion]
  apply iSup_le
  intro k
  apply ge_of_tendsto hT
  filter_upwards [eventually_ge_atTop k] with l hkl
  refine (measure_mono (show U k ⊆ H l from ?_)).trans (hBound l)
  intro ω hω
  exact mem_iInter.mp hω (⟨l,hkl⟩ : Ici k)

/-- Uniform over the finite starting time, the probability of hitting a
small positive level is bounded by the integrated spectral forcing. -/
theorem measure_phaseEulerUniformLimit_hit_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hSpectral : 0 ≤ spectral) (hab : a ≤ b)
    {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    P.law {ω | ∃ t ∈ Icc a b, e ≤ phaseEulerUniformLimit P β δ spectral a b (fun _ => 0) t ω} ≤
      ENNReal.ofReal ((phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a) / e) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [Icc_self, not_le_of_gt he]
  let X := phaseEulerUniformLimit P β δ spectral a b (fun _ => 0)
  let M := phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a
  have hT : Tendsto (fun q : ℝ => ENNReal.ofReal (M/q)) (𝓝[<] e)
      (𝓝 (ENNReal.ofReal (M/e))) := by
    apply (ENNReal.continuous_ofReal.continuousAt (x := M/e)).comp_continuousWithinAt
    exact (continuousWithinAt_const.div continuousWithinAt_id he.ne').tendsto
  have : NeBot (𝓝[<] e) := nhdsWithin_Iio_neBot le_rfl
  apply ge_of_tendsto hT
  have hLt : ∀ᶠ q in 𝓝[<] e, q < e := self_mem_nhdsWithin
  have hPos : ∀ᶠ q in 𝓝[<] e, 0 < q :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).eventually_const_lt he
  filter_upwards [hLt,hPos] with q hq hq0
  have hIncl : {ω | ∃ t ∈ Icc a b, e ≤ X t ω} ⊆ {ω | ∃ t ∈ Icc a b, q < X t ω} := by
    rintro ω ⟨t,ht,hω⟩
    exact ⟨t,ht,hq.trans_le hω⟩
  exact (measure_mono hIncl).trans (measure_phaseEulerUniformLimit_openHit_le hNoise hβ hδ
    hSpectral hab hq0 (hq.le.trans hπ))

/-- The finite-window hitting estimate holds for every witness to the
finite-start phase equation with almost-sure zero initial value. -/
theorem measure_localPhase_hit_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hSpectral : 0 ≤ spectral) (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hX₀ : X a =ᵐ[P.law] fun _ => 0) {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    P.law {ω | ∃ t ∈ Icc a b, e ≤ X t ω} ≤
      ENNReal.ofReal ((phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a) / e) := by
  let Z := phaseEulerUniformLimit P β δ spectral a b (fun _ => 0)
  have hZ : SolvesLocalPhaseSDE P β δ spectral Z a b :=
    solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral hab measurable_const
  have hEq : X a =ᵐ[P.law] Z a :=
    hX₀.mono fun ω hω => hω.trans (phaseEulerUniformLimit_start hab (fun _ => 0) ω).symm
  have hAE := ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hX hZ le_rfl le_rfl le_rfl le_rfl hEq
  refine (measure_mono_ae (t := {ω | ∃ t ∈ Icc a b, e ≤ Z t ω}) ?_).trans
    (measure_phaseEulerUniformLimit_hit_le hNoise hβ hδ hSpectral hab he hπ)
  filter_upwards [hAE] with ω hω h
  obtain ⟨t,ht,hxt⟩ := h
  exact ⟨t,ht,(hω t ht) ▸ hxt⟩


/-- A finite phase started at zero with nonnegative forcing is nonnegative
on the whole interval on one almost-sure event. -/
theorem ae_localPhase_nonneg_of_zero_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    (hβ : 0 ≤ β) (hSpectral : 0 ≤ spectral) (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hX₀ : X a =ᵐ[P.law] fun _ => 0) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, 0 ≤ X t ω := by
  let Z := phaseEulerUniformLimit P β δ spectral a b (fun _ => 0)
  have hZ : SolvesLocalPhaseSDE P β δ spectral Z a b :=
    solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral hab measurable_const
  have hEq : X a =ᵐ[P.law] Z a :=
    hX₀.mono fun ω hω => hω.trans (phaseEulerUniformLimit_start hab (fun _ => 0) ω).symm
  filter_upwards [ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hX hZ le_rfl le_rfl le_rfl le_rfl hEq,
    ae_phaseEulerUniformLimit_nonneg hNoise hβ hSpectral hab (δ := δ)] with ω hEqω hω t ht
  rw [hEqω t ht]
  exact hω t ht

/-- A uniform bound independent of the finite starting time. -/
theorem measure_localPhase_hit_le_of_zero_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hSpectral : 0 ≤ spectral) (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hX₀ : X a =ᵐ[P.law] fun _ => 0) {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    P.law {ω | ∃ t ∈ Icc a b, e ≤ X t ω} ≤
      ENNReal.ofReal (spectral * Real.exp (β*b/4) / e) := by
  have hSpec₀ : 0 ≤ phaseEulerSpectral β spectral a :=
    mul_nonneg hSpectral (Real.exp_pos _).le
  exact (measure_localPhase_hit_le hNoise hβ hδ hSpectral hab hX hX₀ he hπ).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (sub_le_self _ hSpec₀) he.le))

end SineBetaMom

end
