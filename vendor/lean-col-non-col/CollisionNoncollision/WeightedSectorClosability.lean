module

public import CollisionNoncollision.SectorLimits
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Weighted coordinate closability for an open labelled sector in Lemma 3.1.
On the open regions where the weight is bounded below, test the limiting
derivative against smooth compactly supported functions. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Function
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

private theorem restrict_le_inv_smul_withDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s U : Set X} {w : X → ℝ≥0} {c : ℝ≥0}
    (hc : c ≠ 0) (hU : U ⊆ s) (hUm : MeasurableSet U) (hbound : ∀ x ∈ U, c ≤ w x) :
    μ.restrict U ≤ (↑c : ℝ≥0∞)⁻¹ • (μ.restrict s).withDensity (fun x => (w x : ℝ≥0∞)) := by
  have hcn : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  simp only [Measure.restrict_apply hA, Measure.restrict_restrict hA, inter_comm A]
  have hsub : U ∩ A ⊆ s ∩ A := fun _ hx => ⟨hU hx.1, hx.2⟩
  have hb : (c : ℝ≥0∞) * μ (U ∩ A) ≤ ∫⁻ x in s ∩ A, (w x : ℝ≥0∞) ∂μ := by
    calc
      _ = ∫⁻ _x in U ∩ A, (c : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x in U ∩ A, (w x : ℝ≥0∞) ∂μ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (hUm.inter hA)
          (fun x hx => by exact_mod_cast hbound x hx.1))
      _ ≤ _ := lintegral_mono_set hsub
  calc
    μ (U ∩ A) = (↑c : ℝ≥0∞)⁻¹ * (↑c * μ (U ∩ A)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcn ENNReal.coe_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right hb _

private theorem tendsto_lintegral_zero_of_measure_le_smul {X : Type*} [MeasurableSpace X]
    {ν ρ : Measure X} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : ρ ≤ c • ν)
    {u : ℕ → X → ℝ≥0∞}
    (hu : Tendsto (fun j => ∫⁻ x, u j x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, u j x ∂ρ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j => c * ∫⁻ x, u j x ∂ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := c) hu (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun j => ?_)
  simpa only [lintegral_smul_measure, smul_eq_mul] using
    (lintegral_mono' hle (le_rfl : u j ≤ u j))

private theorem memLp_two_of_lintegral_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : Measurable u) (hfin : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂μ) < ⊤) :
    MemLp u 2 μ := by
  rw [memLp_iff]
  by_contra! h
  have htop : eLpNorm u 2 μ = ⊤ := top_le_iff.mp h
  rw [← eLpNorm_two_sq hu.aestronglyMeasurable, htop] at hfin
  simp at hfin

private theorem integral_mul_tendsto_zero_of_lintegral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → ℝ} (hφ : MemLp φ 2 μ) {u : ℕ → X → ℝ}
    (hu : ∀ j, Measurable (u j))
    (hzero : Tendsto (fun j => ∫⁻ x, ‖u j x‖ₑ ^ (2 : ℕ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, φ x * u j x ∂μ) atTop (𝓝 0) := by
  let C := (∫⁻ x, ‖φ x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)
  have hC : C ≠ ⊤ := by
    dsimp [C]
    rw [← eLpNorm_two_sq hφ.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.pow_ne_top hφ.eLpNorm_lt_top.ne)
  have hroot : Tendsto (fun j => (∫⁻ x, ‖u j x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := hzero.ennrpow_const (1 / 2 : ℝ)
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h
  have hlim : Tendsto (fun j => C * (∫⁻ x, ‖u j x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) hroot (Or.inr hC)
  apply tendsto_zero_iff_enorm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun j => ?_)
  apply (enorm_integral_le_lintegral_enorm _).trans
  simpa only [Pi.mul_apply, enorm_mul, ENNReal.rpow_two] using
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hφ.aestronglyMeasurable.enorm (hu j).enorm.aemeasurable)

private theorem ae_partial_eq_zero_on_open {n : ℕ} {s U : Set (Tuple n)} (hs : IsOpen s)
    (hU : IsOpen U) (hUs : U ⊆ s) (i : Fin n) {f g : ℕ → Tuple n → ℝ} {d : Tuple n → ℝ}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hd : Measurable d)
    (hsm : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (hder : ∀ j x, x ∈ s → g j x = fderiv ℝ (f j) x (Pi.single i 1))
    (hdLp : MemLp d 2 (volume.restrict U))
    (hf0 : Tendsto (fun j => ∫⁻ x in U, ‖f j x‖ₑ ^ (2 : ℕ)) atTop (𝓝 0))
    (hg0 : Tendsto (fun j => ∫⁻ x in U, ‖g j x - d x‖ₑ ^ (2 : ℕ)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure (Tuple n)), x ∈ U → d x = 0 := by
  let e : Tuple n := Pi.single i 1
  have hdLoc : LocallyIntegrableOn d U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hdLp.locallyIntegrable (by norm_num))
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdLoc
  intro φ hφ hφcomp hφU
  let Dφ := fun x => fderiv ℝ φ x e
  have hsφ : support φ ⊆ U := (subset_tsupport φ).trans hφU
  have hsD : support Dφ ⊆ U :=
    (subset_tsupport Dφ).trans ((tsupport_fderiv_apply_subset ℝ e).trans hφU)
  have hφLp : MemLp φ 2 (volume.restrict U) := hφ.continuous.memLp_of_hasCompactSupport hφcomp
  have hDLp : MemLp Dφ 2 (volume.restrict U) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφcomp.fderiv_apply ℝ e)
  have hfLp : ∀ᶠ j in atTop, MemLp (f j) 2 (volume.restrict U) :=
    ((tendsto_order.mp hf0).2 ⊤ (by simp)).mono fun j hj => memLp_two_of_lintegral_lt_top (hf j) hj
  have heLp : ∀ᶠ j in atTop, MemLp (fun x => g j x - d x) 2 (volume.restrict U) :=
    ((tendsto_order.mp hg0).2 ⊤ (by simp)).mono fun j hj =>
      memLp_two_of_lintegral_lt_top ((hg j).sub hd) hj
  have hgLp : ∀ᶠ j in atTop, MemLp (g j) 2 (volume.restrict U) := by
    filter_upwards [heLp] with j hj
    have hh := hj.add hdLp
    have heq : ((fun x => g j x - d x) + d) = g j := by
      funext x
      change g j x - d x + d x = g j x
      exact sub_add_cancel ..
    rwa [heq] at hh
  have hIBP : ∀ᶠ j in atTop, (∫ x in U, φ x * g j x) = - ∫ x in U, Dφ x * f j x := by
    filter_upwards [hfLp, hgLp] with j hfj hgj
    have hfg : Integrable (fun x => f j x * φ x) volume :=
      (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_right _ _).trans hsφ)).mp
        (hfj.integrable_mul hφLp)
    have hfD : Integrable (fun x => f j x * Dφ x) volume :=
      (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_right _ _).trans hsD)).mp
        (hfj.integrable_mul hDLp)
    have hde : (fun x => fderiv ℝ (f j) x e * φ x) = fun x => g j x * φ x := by
      funext x
      by_cases hx : x ∈ U
      · rw [hder j x (hUs hx)]
      · have hφx : φ x = 0 := notMem_support.mp (fun h => hx (hsφ h))
        simp [hφx]
    have hgD : Integrable (fun x => fderiv ℝ (f j) x e * φ x) volume := by
      rw [hde]
      exact (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_right _ _).trans hsφ)).mp
        (hgj.integrable_mul hφLp)
    have hip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (Tuple n))) (v := e) hgD hfD hfg
      (fun x hx => (hsm j).differentiableOn_one.differentiableAt
        (hs.mem_nhds (hUs (hφU hx))))
      (fun x _ => hφ.differentiable (by simp) x)
    rw [hde] at hip
    have hp : (∫ x in U, f j x * Dφ x) = ∫ x, f j x * Dφ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [notMem_support.mp (fun h => hx (hsD h)), mul_zero]
    have hq : (∫ x in U, g j x * φ x) = ∫ x, g j x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [notMem_support.mp (fun h => hx (hsφ h)), mul_zero]
    simp only [Dφ, mul_comm (φ _) (g j _), mul_comm (fderiv ℝ φ _ e) (f j _)]
    rw [hq, hp]
    linarith
  have hv : Tendsto (fun j => - ∫ x in U, Dφ x * f j x) atTop (𝓝 0) := by
    simpa only [neg_zero] using (integral_mul_tendsto_zero_of_lintegral_sq hDLp hf hf0).neg
  have hv' : Tendsto (fun j => ∫ x in U, φ x * g j x) atTop (𝓝 0) :=
    hv.congr' (hIBP.mono fun _ hj => hj.symm)
  have he := integral_mul_tendsto_zero_of_lintegral_sq hφLp (fun j => (hg j).sub hd) hg0
  have hg' : Tendsto (fun j => ∫ x in U, φ x * g j x) atTop (𝓝 (∫ x in U, φ x * d x)) := by
    have hh := (tendsto_const_nhds (x := ∫ x in U, φ x * d x)).add he
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hgLp] with j hj
    have hiG : Integrable (fun x => φ x * g j x) (volume.restrict U) := hφLp.integrable_mul hj
    have hiD : Integrable (fun x => φ x * d x) (volume.restrict U) := hφLp.integrable_mul hdLp
    change (∫ x in U, φ x * d x) + (∫ x in U, φ x * (g j x - d x)) = _
    simp_rw [mul_sub]
    rw [integral_sub hiG hiD]
    ring
  have ht : (∫ x in U, φ x * d x) = 0 := tendsto_nhds_unique hg' hv'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => φ x • d x)
    (fun x hx => by rw [notMem_support.mp (fun h => hx (hsφ h)), zero_smul])]
  exact ht

/-- A graph limit of one coordinate derivative is zero when the values
converge to zero. No strict positivity or global lower bound on the weight
is required. -/
theorem weightedPartial_eq_zero_of_graphLimit {n : ℕ} {s : Set (Tuple n)}
    (hs : IsOpen s) {w : Tuple n → ℝ≥0} (hw : Measurable w)
    (hlsc : LowerSemicontinuousOn w s) (i : Fin n)
    {f g : ℕ → Tuple n → ℝ} {d : Tuple n → ℝ}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hd : Measurable d)
    (hsm : ∀ j, ContDiffOn ℝ 1 (f j) s)
    (hder : ∀ j x, x ∈ s → g j x = fderiv ℝ (f j) x (Pi.single i 1))
    (hdLp : MemLp d 2 ((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞))))
    (hf0 : Tendsto (fun j => ∫⁻ x, ‖f j x‖ₑ ^ (2 : ℕ)
      ∂((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞)))) atTop (𝓝 0))
    (hg0 : Tendsto (fun j => ∫⁻ x, ‖g j x - d x‖ₑ ^ (2 : ℕ)
      ∂((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞)))) atTop (𝓝 0)) :
    ∀ᵐ x ∂((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞))), d x = 0 := by
  let c (m : ℕ) : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)
  let U (m : ℕ) := s ∩ w ⁻¹' Ioi (c m)
  have hUo (m : ℕ) : IsOpen (U m) := by
    obtain ⟨V, hV, he⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp hlsc (c m)
    change IsOpen (s ∩ w ⁻¹' Ioi (c m))
    rw [he]
    exact hs.inter hV
  have hz (m : ℕ) : ∀ᵐ x ∂(volume : Measure (Tuple n)), x ∈ U m → d x = 0 := by
    have hc : c m ≠ 0 := (by positivity : 0 < c m).ne'
    have hm : (↑(c m) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hc)
    have hdom := restrict_le_inv_smul_withDensity (μ := (volume : Measure (Tuple n))) hc
      (hU := (show U m ⊆ s from inter_subset_left)) (hUo m).measurableSet
      (fun x (hx : x ∈ U m) => le_of_lt hx.2)
    exact ae_partial_eq_zero_on_open hs (hUo m) inter_subset_left i hf hg hd hsm hder
      (hdLp.of_measure_le_smul hm hdom)
      (tendsto_lintegral_zero_of_measure_le_smul hm hdom hf0)
      (tendsto_lintegral_zero_of_measure_le_smul hm hdom hg0)
  apply (ae_withDensity_iff hw.coe_nnreal_ennreal).mpr
  apply (ae_restrict_iff' hs.measurableSet).mpr
  filter_upwards [ae_all_iff.mpr hz] with x hx hxs hpos
  have hwp : 0 < w x := pos_iff_ne_zero.mpr (by exact_mod_cast hpos)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (w x : ℝ) by exact_mod_cast hwp)
  apply hx m
  refine ⟨hxs, ?_⟩
  change c m < w x
  unfold c
  exact_mod_cast hm

end

end CollisionNoncollision

end
