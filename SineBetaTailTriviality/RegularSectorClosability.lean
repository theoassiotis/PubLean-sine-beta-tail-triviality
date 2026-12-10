module

public import SineBetaTailTriviality.LocalGradientClosability
public import SineBetaTailTriviality.ChamberMeasure
public import SineBetaTailTriviality.FormConditionalConvergence
public import SineBetaTailTriviality.SectorGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace SineBetaTailTriviality

open SineBetaDLR

private theorem memLp_two_of_sq_lintegral_lt_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hfin : (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) < ⊤) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => sq_nonneg _)).mp hfin.ne

/-- Squared L² error tending to zero gives convergence of the exact `toLp` classes. -/
theorem tendsto_toLp_of_sq_lintegral_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → X → ℝ} (hu : ∀ k, MemLp (u k) 2 μ)
    {v : X → ℝ} (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((u k x - v x) ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
  have he (k : ℕ) : (∫⁻ x, ENNReal.ofReal ((u k x - v x) ^ 2) ∂μ) =
      edist ((hu k).toLp (u k)) (hv.toLp v) ^ 2 := by
    rw [← lintegral_sq_sub_eq_edist_sq]
    apply lintegral_congr_ae
    filter_upwards [(hu k).coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    simp only [hux, hvx, sq_abs]
  simp_rw [he] at hlim
  apply tendsto_iff_edist_tendsto_0.mpr
  have ht := hlim.ennrpow_const (1 / 2 : ℝ)
  have hroot (z : ℝ≥0∞) : (z ^ 2) ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hroot, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using ht

private theorem memLp_on_compact_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Measurable f) (hc : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)

/-- Positive compact-local lower bounds on a weighted law preserve closability of a
coordinate derivative, even when the density degenerates at the boundary. -/
theorem ae_eq_zero_of_weighted_directional_discrepancy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {O : Set E} (hO : IsOpen O) {ν : Measure E} {u : ℕ → E → ℝ}
    (hu : ∀ k, Measurable (u k)) (hSmooth : ∀ k, ContDiffOn ℝ ∞ (u k) O)
    (b : E) {v : E → ℝ} (hv : Measurable v)
    (hLower : ∀ K : Set E, IsCompact K → K ⊆ O →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ c • volume.restrict K ≤ ν)
    (hConv : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((u k x) ^ 2) +
      ENNReal.ofReal ((fderiv ℝ (u k) x b - v x) ^ 2) ∂ν) atTop (𝓝 0)) :
    ∀ᵐ x, x ∈ O → v x = 0 := by
  apply directional_derivative_closable_local_L2 hO
    (fun k => (hSmooth k).of_le (by simp)) b
  intro K hK hKO
  obtain ⟨c, hc0, hcTop, hcDom⟩ := hLower K hK hKO
  have hLocal := tendsto_lintegral_zero_of_smul_le hc0 hcTop hcDom hConv
  have hUlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((u k x) ^ 2)
      ∂volume.restrict K) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLocal (fun _ => bot_le)
    intro k
    exact lintegral_mono fun _ => le_self_add
  have hDlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((fderiv ℝ (u k) x b - v x) ^ 2)
      ∂volume.restrict K) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLocal (fun _ => bot_le)
    intro k
    exact lintegral_mono fun _ => le_add_self
  have hU (k : ℕ) : MemLp (u k) 2 (volume.restrict K) :=
    memLp_on_compact_of_continuousOn hK (hu k) ((hSmooth k).continuousOn.mono hKO)
  have hDmeas (k : ℕ) : Measurable (fun x => fderiv ℝ (u k) x b) :=
    measurable_fderiv_apply_const ℝ (u k) b
  have hD (k : ℕ) : MemLp (fun x => fderiv ℝ (u k) x b) 2 (volume.restrict K) :=
    memLp_on_compact_of_continuousOn hK (hDmeas k)
      (((hSmooth k).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
        continuous_const.continuousOn |>.mono hKO)
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hDlim 1 (by norm_num)
  have hErr : MemLp (fun x => fderiv ℝ (u N) x b - v x) 2 (volume.restrict K) :=
    memLp_two_of_sq_lintegral_lt_top ((hDmeas N).sub hv)
      ((hN N le_rfl).trans_lt (by norm_num))
  have hV : MemLp v 2 (volume.restrict K) := by
    have he : (fun x => fderiv ℝ (u N) x b - (fderiv ℝ (u N) x b - v x)) = v := by
      funext x
      ring
    rw [← he]
    exact (hD N).sub hErr
  refine ⟨hU, hD, hV, ?_, tendsto_toLp_of_sq_lintegral_error hD hV hDlim⟩
  have hz : MemLp (0 : E → ℝ) 2 (volume.restrict K) := MemLp.zero
  have ht := tendsto_toLp_of_sq_lintegral_error hU hz
    (by simpa only [Pi.zero_apply, sub_zero] using hUlim)
  simpa only [MemLp.toLp_zero] using ht

/-- The collision-free interior cube; it need not be connected. -/
def simpleOpenCube (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i j, i ≠ j → x i ≠ x j) ∧ ∀ i, x i ∈ Ioo (-r) r}

theorem isOpen_simpleOpenCube (n : ℕ) (r : ℝ) : IsOpen (simpleOpenCube n r) := by
  simp only [simpleOpenCube, ofPred_and, ofPred_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
  · apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (continuous_apply i)

theorem injective_of_mem_simpleOpenCube {n : ℕ} {r : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ simpleOpenCube n r) : Function.Injective x := by
  intro i j he
  by_contra hij
  exact hx.1 i j hij he

private theorem ae_labelledInteriorVolume_mem_simpleOpenCube {n : ℕ}
    (W : BoundedRegion) {r : ℝ} (hW : W.carrier = Icc (-r) r) :
    ∀ᵐ x ∂labelledInteriorVolume W n, x ∈ simpleOpenCube n r := by
  have hCoord : ∀ᵐ z ∂(volume : Measure ℝ).restrict W.carrier, z ∈ Ioo (-r) r := by
    filter_upwards [ae_restrict_mem W.measurable, ae_restrict_of_ae (volume.ae_ne (-r)),
      ae_restrict_of_ae (volume.ae_ne r)] with z hz hlo hhi
    rw [hW] at hz
    exact ⟨lt_of_le_of_ne hz.1 hlo.symm, lt_of_le_of_ne hz.2 hhi⟩
  filter_upwards [ae_labelledInteriorVolume_injective W n,
    ae_labelledInteriorVolume_coord W n hCoord] with x hx hcoord
  exact ⟨fun i j hij => hx.ne hij, hcoord⟩

/-- The local weighted closability step on a labelled sector. Compact-local positivity of the
real density suffices, and the marked limit is zero on the entire weighted labelled law. -/
theorem ae_marked_eq_zero_of_regularSector_discrepancy {P : PointProcess}
    (F : ℕ → CoreFunction P) {n : ℕ} (W : BoundedRegion) {r : ℝ}
    (hr : 0 < r) (hW : W.carrier = Icc (-r) r) (η : Configuration)
    (hη : η ∈ Configuration.Inside W.carrierᶜ) (ρ : (Fin n → ℝ) → ℝ)
    (hLower : ∀ K : Set (Fin n → ℝ), IsCompact K →
      (∀ x ∈ K, ∀ i, x i ∈ W.carrier) → (∀ x ∈ K, Function.Injective x) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ρ x)
    (G : Configuration × ℝ → ℝ) (hG : Measurable G)
    (hConv : Tendsto (fun k => ∫⁻ x,
      ENNReal.ofReal (((F k).toFun (η.add (Configuration.ofTuple x))) ^ 2) +
        ∑ i, ENNReal.ofReal ((particleGradient (F k).toFun (η.add (Configuration.ofTuple x)) (x i) -
          G (η.add (Configuration.ofTuple x), x i)) ^ 2)
      ∂(labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y))) atTop (𝓝 0)) :
    ∀ᵐ x ∂(labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y)),
      ∀ i, G (η.add (Configuration.ofTuple x), x i) = 0 := by
  classical
  let glue := fun x : Fin n → ℝ => η.add (Configuration.ofTuple x)
  let u := fun k x => (F k).toFun (glue x)
  let v := fun i x => G (glue x, x i)
  let O := simpleOpenCube n r
  let V := Set.univ.pi (fun _ : Fin n => Ioo (-r) r)
  let ν := (labelledInteriorVolume W n).withDensity (fun y => ENNReal.ofReal (ρ y))
  have hGlue : Measurable glue := measurable_glueTuple η n
  have hu (k : ℕ) : Measurable (u k) := (F k).smoothLocal.measurable.comp hGlue
  have hv (i : Fin n) : Measurable (v i) :=
    hG.comp (hGlue.prodMk (measurable_pi_apply i))
  have hO : IsOpen O := isOpen_simpleOpenCube n r
  have hV : IsOpen V := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hOV : O ⊆ V := fun x hx => mem_univ_pi.mpr hx.2
  have hη' : η ∈ Configuration.Inside (Ioo (-r) r)ᶜ := by
    change η.measure (Ioo (-r) r)ᶜᶜ = 0
    rw [compl_compl]
    have hSub : Ioo (-r) r ⊆ W.carrier := by rw [hW]; exact Ioo_subset_Icc_self
    have hNone : η.measure W.carrier = 0 := by
      simpa only [Configuration.Inside, mem_ofPred_eq, compl_compl] using hη
    exact measure_mono_null hSub hNone
  have hSmoothV (k : ℕ) : ContDiffOn ℝ ∞ (u k) V := by
    have he : {x : Fin n → ℝ | ∀ i, x i ∈ Ioo (-r) r} = V := by ext x; simp [V]
    rw [← he]
    exact (F k).smoothLocal.2.2 r hr η hη' n
  have hSmooth (k : ℕ) : ContDiffOn ℝ ∞ (u k) O := (hSmoothV k).mono hOV
  have hνO : ∀ᵐ x ∂ν, x ∈ O :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_labelledInteriorVolume_mem_simpleOpenCube W hW)
  have hLow : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ O →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ c • volume.restrict K ≤ ν := by
    intro K hK hKO
    have hInside (x : Fin n → ℝ) (hx : x ∈ K) (i : Fin n) : x i ∈ W.carrier := by
      rw [hW]
      exact Ioo_subset_Icc_self ((hKO hx).2 i)
    obtain ⟨c, hc, hcρ⟩ := hLower K hK hInside (fun x hx => injective_of_mem_simpleOpenCube (hKO hx))
    exact ⟨ENNReal.ofReal c, (ENNReal.ofReal_pos.mpr hc).ne', ENNReal.ofReal_ne_top,
      smul_volume_restrict_le_labelled_withDensity W hK.measurableSet hInside
        (fun x hx => ENNReal.ofReal_le_ofReal (hcρ x hx))⟩
  have hZero (i : Fin n) : ∀ᵐ x : Fin n → ℝ, x ∈ O → v i x = 0 := by
    apply ae_eq_zero_of_weighted_directional_discrepancy hO hu hSmooth (Pi.single i 1) (hv i) hLow
    have hSmall : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((u k x) ^ 2) +
        ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x i) - v i x) ^ 2) ∂ν)
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConv (fun _ => bot_le)
      intro k
      apply lintegral_mono
      intro x
      have hterm : ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x i) - v i x) ^ 2) ≤
          ∑ j, ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x j) - v j x) ^ 2) :=
        Finset.single_le_sum
          (f := fun j : Fin n => ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x j) - v j x) ^ 2))
          (fun j _ => zero_le) (Finset.mem_univ i)
      change ENNReal.ofReal ((u k x) ^ 2) +
        ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x i) - v i x) ^ 2) ≤
        ENNReal.ofReal ((u k x) ^ 2) +
          ∑ j, ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x j) - v j x) ^ 2)
      exact add_le_add le_rfl hterm
    have he (k : ℕ) : (∫⁻ x, ENNReal.ofReal ((u k x) ^ 2) +
        ENNReal.ofReal ((fderiv ℝ (u k) x (Pi.single i 1) - v i x) ^ 2) ∂ν) =
        ∫⁻ x, ENNReal.ofReal ((u k x) ^ 2) +
          ENNReal.ofReal ((particleGradient (F k).toFun (glue x) (x i) - v i x) ^ 2) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hνO] with x hx
      have hDiff := ((hSmooth k).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
      have hGrad := particleGradient_eq_sector_fderiv (F k).toFun η x i hDiff
      change _ = ENNReal.ofReal ((u k x) ^ 2) +
        ENNReal.ofReal ((particleGradient (F k).toFun (η.add (Configuration.ofTuple x)) (x i) - v i x) ^ 2)
      rw [hGrad]
    simpa only [he] using hSmall
  have hνac : ν ≪ (volume : Measure (Fin n → ℝ)) := by
    apply (withDensity_absolutelyContinuous _ _).trans
    rw [labelledInteriorVolume_eq_restrict_cube]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hAll : ∀ᵐ x ∂ν, ∀ i, x ∈ O → v i x = 0 :=
    hνac.ae_le (ae_all_iff.mpr hZero)
  filter_upwards [hνO, hAll] with x hx hxi
  exact fun i => hxi i hx

end SineBetaTailTriviality
end
