module

public import CollisionNoncollision.SectorLimits
public import CollisionNoncollision.WeightedSectorClosability
public import CollisionNoncollision.SectorWindowVanishing
public import CollisionNoncollision.SliceConvergence

/-! Exterior superposition for Lemma 3.1. The only analytic input is the
explicit weighted coordinate graph-null theorem below. The sector measures,
factorial normalization, derivative limits and countable passages are the
actual checked objects of the configuration form. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

noncomputable section

/-- The precise fibre theorem used by exterior superposition. -/
def WeightedPartialGraphNull : Prop :=
  ∀ (n : ℕ) (s : Set (Tuple n)), IsOpen s → ∀ (w : Tuple n → ℝ≥0),
    Measurable w → LowerSemicontinuousOn w s → ∀ (i : Fin n)
      (F G : ℕ → Tuple n → ℝ) (d : Tuple n → ℝ),
    (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) → Measurable d →
    (∀ j, ContDiffOn ℝ 1 (F j) s) →
    (∀ j x, x ∈ s → G j x = fderiv ℝ (F j) x (Pi.single i 1)) →
    MemLp d 2 ((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞))) →
    Tendsto (fun j => ∫⁻ x, ‖F j x‖ₑ ^ (2 : ℕ)
      ∂((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞)))) atTop (𝓝 0) →
    Tendsto (fun j => ∫⁻ x, ‖G j x - d x‖ₑ ^ (2 : ℕ)
      ∂((volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞)))) atTop (𝓝 0) →
    d =ᵐ[(volume.restrict s).withDensity (fun x => (w x : ℝ≥0∞))] 0

/-- Density expansion with an explicit pointwise product. -/
theorem lintegral_nnreal_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0} (hw : Measurable w) {H : X → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x ∂μ.withDensity (fun x => (w x : ℝ≥0∞))) =
      ∫⁻ x, (w x : ℝ≥0∞) * H x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal hH]
  rfl

/-- Factor a weighted product integral into the exact weighted fibre integrals. -/
theorem lintegral_weightedProduct_fibres {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {w : A × B → ℝ≥0}
    (hw : Measurable w) {H : A × B → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p, H p ∂((μ.prod ν).withDensity (fun p => (w p : ℝ≥0∞)))) =
      ∫⁻ a, ∫⁻ b, H (a, b) ∂(ν.withDensity (fun b => (w (a, b) : ℝ≥0∞))) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal hH,
    lintegral_prod _ (hw.coe_nnreal_ennreal.mul hH).aemeasurable]
  apply lintegral_congr
  intro a
  have hwa : Measurable (fun b => w (a, b)) := hw.comp measurable_prodMk_left
  have hHa : Measurable (fun b => H (a, b)) := hH.comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul _ hwa.coe_nnreal_ennreal hHa]
  rfl

/-- Exterior superposition of the weighted coordinate graph-null theorem.
The convergent subsequence is used only to identify the joint limit; the
joint graph convergence itself remains a full-sequence hypothesis. -/
theorem weightedProduct_partialLimit_eq_zero (hpartial : WeightedPartialGraphNull)
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {n : ℕ} {s : Set (Tuple n)}
    (hs : IsOpen s) {w : A × Tuple n → ℝ≥0} (hw : Measurable w)
    (hlsc : ∀ᵐ a ∂μ, LowerSemicontinuousOn (fun x => w (a, x)) s)
    (i : Fin n) {F G : ℕ → A × Tuple n → ℝ} {d : A × Tuple n → ℝ}
    (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j)) (hd : Measurable d)
    (hsmooth : ∀ a j, ContDiffOn ℝ 1 (fun x => F j (a, x)) s)
    (hderiv : ∀ a j x, x ∈ s → G j (a, x) =
      fderiv ℝ (fun y => F j (a, y)) x (Pi.single i 1))
    (hdLp : MemLp d 2 (((μ.prod (volume.restrict s))).withDensity (fun p => (w p : ℝ≥0∞))))
    (hFlim : Tendsto (fun j => ∫⁻ p, ‖F j p‖ₑ ^ (2 : ℕ)
      ∂((μ.prod (volume.restrict s)).withDensity (fun p => (w p : ℝ≥0∞)))) atTop (𝓝 0))
    (hGlim : Tendsto (fun j => ∫⁻ p, ‖G j p - d p‖ₑ ^ (2 : ℕ)
      ∂((μ.prod (volume.restrict s)).withDensity (fun p => (w p : ℝ≥0∞)))) atTop (𝓝 0)) :
    d =ᵐ[(μ.prod (volume.restrict s)).withDensity (fun p => (w p : ℝ≥0∞))] 0 := by
  let ν : Measure (Tuple n) := volume.restrict s
  let ξ : Measure (A × Tuple n) := (μ.prod ν).withDensity (fun p => (w p : ℝ≥0∞))
  have hFp (j : ℕ) : Measurable (fun p => (w p : ℝ≥0∞) * ‖F j p‖ₑ ^ (2 : ℕ)) :=
    hw.coe_nnreal_ennreal.mul ((hF j).enorm.pow_const 2)
  have hGDM (j : ℕ) : Measurable (fun p => ‖G j p - d p‖ₑ ^ (2 : ℕ)) := by fun_prop
  have hGp (j : ℕ) : Measurable (fun p => (w p : ℝ≥0∞) * ‖G j p - d p‖ₑ ^ (2 : ℕ)) :=
    hw.coe_nnreal_ennreal.mul (((hG j).sub hd).enorm.pow_const 2)
  have hsum : Tendsto (fun j => ∫⁻ p,
      (w p : ℝ≥0∞) * ‖F j p‖ₑ ^ (2 : ℕ) +
      (w p : ℝ≥0∞) * ‖G j p - d p‖ₑ ^ (2 : ℕ) ∂(μ.prod ν)) atTop (𝓝 0) := by
    have hh := hFlim.add hGlim
    simp only [add_zero] at hh
    convert hh using 1
    funext j
    rw [lintegral_add_left (hFp j), lintegral_nnreal_withDensity hw ((hF j).enorm.pow_const 2),
      lintegral_nnreal_withDensity hw (hGDM j)]
  obtain ⟨ns, hns, herr⟩ := exists_subseq_ae_two_inner_lintegrals_tendsto_zero
    (fun j => (hFp j).aemeasurable) (fun j => (hGp j).aemeasurable) hsum
  have hdInt : (∫⁻ p, ‖d p‖ₑ ^ (2 : ℕ) ∂ξ) < ∞ := by
    rw [← eLpNorm_two_sq hdLp.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hdLp.eLpNorm_lt_top
  have hdBase : (∫⁻ a, ∫⁻ x, (w (a, x) : ℝ≥0∞) * ‖d (a, x)‖ₑ ^ (2 : ℕ) ∂ν ∂μ) < ∞ := by
    have hDM : Measurable (fun p => (w p : ℝ≥0∞) * ‖d p‖ₑ ^ (2 : ℕ)) :=
      hw.coe_nnreal_ennreal.mul (hd.enorm.pow_const 2)
    rw [← lintegral_prod _ hDM.aemeasurable, ← lintegral_nnreal_withDensity hw (hd.enorm.pow_const 2)]
    exact hdInt
  have hdFinite : ∀ᵐ a ∂μ,
      (∫⁻ x, (w (a, x) : ℝ≥0∞) * ‖d (a, x)‖ₑ ^ (2 : ℕ) ∂ν) < ∞ :=
    ae_lt_top' (hw.coe_nnreal_ennreal.mul (hd.enorm.pow_const 2)).aemeasurable.lintegral_prod_right' hdBase.ne
  have hdFibre : ∀ᵐ a ∂μ,
      (fun x => d (a, x)) =ᵐ[ν.withDensity (fun x => (w (a, x) : ℝ≥0∞))] 0 := by
    filter_upwards [hlsc, herr, hdFinite] with a haL haErr haFin
    have hwa : Measurable (fun x => w (a, x)) := hw.comp measurable_prodMk_left
    have hda : Measurable (fun x => d (a, x)) := hd.comp measurable_prodMk_left
    have hFa (j : ℕ) : Measurable (fun x => F (ns j) (a, x)) := (hF (ns j)).comp measurable_prodMk_left
    have hGa (j : ℕ) : Measurable (fun x => G (ns j) (a, x)) := (hG (ns j)).comp measurable_prodMk_left
    have hdFibreLp : MemLp (fun x => d (a, x)) 2
        (ν.withDensity (fun x => (w (a, x) : ℝ≥0∞))) := by
      apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hda.aestronglyMeasurable).2
      norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      rwa [lintegral_withDensity_eq_lintegral_mul _ hwa.coe_nnreal_ennreal (hda.enorm.pow_const 2)]
    apply hpartial n s hs (fun x => w (a, x)) hwa haL i
      (fun j x => F (ns j) (a, x)) (fun j x => G (ns j) (a, x)) (fun x => d (a, x))
      hFa hGa hda (fun j => hsmooth a (ns j)) (fun j => hderiv a (ns j)) hdFibreLp
    · convert haErr.1 using 1
      funext j
      rw [lintegral_nnreal_withDensity hwa ((hFa j).enorm.pow_const 2)]
    · convert haErr.2 using 1
      funext j
      have hGM : Measurable (fun x => ‖G (ns j) (a, x) - d (a, x)‖ₑ ^ (2 : ℕ)) := by fun_prop
      rw [lintegral_nnreal_withDensity hwa hGM]
  have hdZero : (∫⁻ p, ‖d p‖ₑ ^ (2 : ℕ) ∂ξ) = 0 := by
    rw [lintegral_weightedProduct_fibres hw (hd.enorm.pow_const 2)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hdFibre] with a ha
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with x hx
    simp only [Pi.zero_apply] at hx
    simp [hx]
  have hz := (lintegral_eq_zero_iff' (hd.enorm.pow_const 2).aemeasurable).1 hdZero
  filter_upwards [hz] with p hp
  have hp0 : ‖d p‖ₑ = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) hp
  exact enorm_eq_zero.1 hp0

/-- The unnormalized joint weighted measure of one labelled sector. -/
def sectorBaseMeasure (μ : Law) (r : ℝ) {n : ℕ} (p : Density n) :
    Measure (Configuration × Tuple n) :=
  ((exteriorLaw μ r).prod (windowVolume r n)).withDensity (fun x => (p x : ℝ≥0∞))

/-- Remove exactly the `1/n!` in the actual sector measure. -/
theorem factorial_smul_sectorMeasure (μ : Law) (r : ℝ) {n : ℕ} (p : Density n) :
    (↑(n.factorial) : ℝ≥0∞) • sectorMeasure μ r p = sectorBaseMeasure μ r p := by
  have hn0 : (↑(n.factorial) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnTop : (↑(n.factorial) : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [sectorMeasure, smul_smul, ENNReal.mul_inv_cancel hn0 hnTop, one_smul]
  rfl

theorem tendsto_sectorBase_integral_of_sectorMeasure {μ : Law} {r : ℝ} {n : ℕ} {p : Density n}
    {H : ℕ → Configuration × Tuple n → ℝ≥0∞}
    (hlim : Tendsto (fun j => ∫⁻ x, H j x ∂(sectorMeasure μ r p)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, H j x ∂(sectorBaseMeasure μ r p)) atTop (𝓝 0) := by
  have hh := ENNReal.Tendsto.const_mul (a := (↑(n.factorial) : ℝ≥0∞)) hlim (Or.inr (by finiteness))
  simp only [mul_zero] at hh
  convert hh using 1
  funext j
  rw [← factorial_smul_sectorMeasure, lintegral_smul_measure]
  rfl

/-- Outside-supported exteriors give the same chart value whether one
uses the smooth sector representative or the glued configuration. -/
theorem sectorRep_eq_sectorGlue_of_outside {r : ℝ} {η : Configuration}
    (hη : η.measure (window r) = 0) (f : Configuration → ℝ) {n : ℕ} (x : Tuple n) :
    sectorRep r η f x = f (sectorGlue (η, x)) := by
  have hext : exterior r η = η := by
    apply SineBetaDLR.Configuration.ext_measure
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hη))
  simp only [sectorRep, sectorGlue, hext]

theorem sectorBase_ae_outside {μ : Law} {r : ℝ} {n : ℕ} {p : Density n} (hp : Measurable p) :
    ∀ᵐ x ∂(sectorBaseMeasure μ r p), x.1.measure (window r) = 0 := by
  let : SigmaFinite (windowVolume r n) := by unfold windowVolume; infer_instance
  have hs : MeasurableSet {x : Configuration × Tuple n | x.1.measure (window r) = 0} :=
    measurableSet_eq_fun
      ((SineBetaDLR.Configuration.measurable_apply (measurableSet_window r)).comp measurable_fst)
      measurable_const
  have hbase : ∀ᵐ x ∂((exteriorLaw μ r).prod (windowVolume r n)), x.1.measure (window r) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae hs).2
    exact (exteriorLaw_ae_outside μ r).mono fun η hη => Eventually.of_forall fun _ => hη
  unfold sectorBaseMeasure
  apply (ae_withDensity_iff hp.coe_nnreal_ennreal).2
  exact hbase.mono fun _ hx _ => hx

/-- The checked weighted-coordinate theorem supplies the exact fibre input. -/
theorem weightedPartialGraphNull : WeightedPartialGraphNull := by
  intro n s hs w hw hlsc i F G d hF hG hd hsm hder hdLp hF0 hG0
  exact weightedPartial_eq_zero_of_graphLimit hs hw hlsc i hF hG hd hsm hder hdLp hF0 hG0

/-- Identify one actual joint sector derivative limit as zero. Exterior
superposition uses a subsequence, but the derivative limit is the one
already obtained in the full joint `L²` space. -/
theorem sectorPartial_limit_eq_zero_of_weightedPartial (hpartial : WeightedPartialGraphNull)
    {μ : Law} {r : ℝ} {p : SectorDensities} (hr : 0 < r)
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    (u : ℕ → Core μ) {d : Configuration × Tuple n → ℝ}
    (hd : Measurable d) (hdLp : MemLp d 2 (sectorMeasure μ r (p r n)))
    (hF0 : Tendsto (fun j => ∫⁻ x, ‖(u j).val (sectorGlue x)‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0))
    (hD0 : Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d x‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0)) :
    d =ᵐ[sectorMeasure μ r (p r n)] 0 := by
  have hp := (hreg n).1
  have hdBaseLp : MemLp d 2 (sectorBaseMeasure μ r (p r n)) := by
    rw [← factorial_smul_sectorMeasure μ r (p r n)]
    exact hdLp.smul_measure (by finiteness)
  have hFBase := tendsto_sectorBase_integral_of_sectorMeasure hF0
  have hDBase := tendsto_sectorBase_integral_of_sectorMeasure hD0
  have hRep0 : Tendsto (fun j => ∫⁻ x,
      ‖sectorRep r x.1 (u j).val x.2‖ₑ ^ (2 : ℕ)
      ∂(sectorBaseMeasure μ r (p r n))) atTop (𝓝 0) := by
    convert hFBase using 1
    funext j
    apply lintegral_congr_ae
    filter_upwards [sectorBase_ae_outside hp] with x hx
    rw [sectorRep_eq_sectorGlue_of_outside hx]
  have hlsc : ∀ᵐ η ∂(exteriorLaw μ r),
      LowerSemicontinuousOn (fun x => p r n (η, x)) (windowTuples r n) :=
    (hreg n).2.mono fun _ hη => hη.2.2.1
  have hBaseZero : d =ᵐ[sectorBaseMeasure μ r (p r n)] 0 := by
    apply weightedProduct_partialLimit_eq_zero hpartial (isOpen_windowTuples r n) hp hlsc i
      (fun j => measurable_sectorRep_uncurry (measurable_of_isLocal (u j).property.1.1) r n)
      (fun j => measurable_sectorPartial (u j).property.1 hr i) hd
      (fun η j => ((u j).property.1.2.2 r hr η n).of_le (by simp))
      (fun η j x hx => by simp only [sectorPartial, ite_eq_left hx]) hdBaseLp hRep0 hDBase
  change d =ᵐ[(↑(n.factorial) : ℝ≥0∞)⁻¹ • sectorBaseMeasure μ r (p r n)] 0
  exact Measure.ae_smul_measure hBaseZero _

/-- Dominate the actual sector energy by the finite sum of its coordinate
squared norms. The factor `1/2` remains in the definition of the energy. -/
theorem sectorEnergyDensity_le_sum_enorm_sq {r : ℝ} {n : ℕ}
    (f : Configuration → ℝ) (x : Configuration × Tuple n) :
    sectorEnergyDensity r f x ≤ ∑ i : Fin n, ‖sectorPartial r f i x‖ₑ ^ (2 : ℕ) := by
  unfold sectorEnergyDensity
  calc
    ENNReal.ofReal (1 / 2 * ∑ i : Fin n, (sectorPartial r f i x) ^ 2) ≤
        ENNReal.ofReal (∑ i : Fin n, (sectorPartial r f i x) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have hh : 0 ≤ ∑ i : Fin n, (sectorPartial r f i x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem labelledSectorEnergy_le_sum_partial_sq {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (n : ℕ) {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    labelledSectorEnergy μ r p n f ≤
      ∑ i : Fin n, ∫⁻ x, ‖sectorPartial r f i x‖ₑ ^ (2 : ℕ) ∂(sectorMeasure μ r (p r n)) := by
  unfold labelledSectorEnergy
  apply (lintegral_mono (sectorEnergyDensity_le_sum_enorm_sq f)).trans_eq
  exact lintegral_finsetSum Finset.univ
    (fun i _ => (measurable_sectorPartial hf hr i).enorm.pow_const 2)

/-- Each labelled-sector energy vanishes along the full approximating
sequence. Subsequence extraction was used only to identify the common
joint derivative limits as zero. -/
theorem labelledSectorEnergy_tendsto_zero_of_weightedPartial (hpartial : WeightedPartialGraphNull)
    {μ : Law} {r : ℝ} {p : SectorDensities} (hr : 0 < r)
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) (hL2 : ApproximatesL2 μ u 0) (hCauchy : EnergyCauchy μ u) :
    Tendsto (fun j => labelledSectorEnergy μ r p n (u j).val) atTop (𝓝 0) := by
  obtain ⟨d, hF, hd⟩ := exists_sectorGraph_L2_limit hr hreg n u hCauchy
    (f := (0 : Configuration → ℝ)) measurable_const hL2
  have hF0 : Tendsto (fun j => ∫⁻ x, ‖(u j).val (sectorGlue x)‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by simpa only [Pi.zero_apply, sub_zero] using hF
  have hcoord (i : Fin n) : Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
    have hdZero := sectorPartial_limit_eq_zero_of_weightedPartial hpartial hr hreg i u
      (hd i).1 (hd i).2.1 hF0 (hd i).2.2
    apply ((hd i).2.2).congr'
    apply Eventually.of_forall
    intro j
    apply lintegral_congr_ae
    filter_upwards [hdZero] with x hx
    simp only [Pi.zero_apply] at hx
    simp only [hx, sub_zero]
  have hsum : Tendsto (fun j => ∑ i : Fin n,
      ∫⁻ x, ‖sectorPartial r (u j).val i x‖ₑ ^ (2 : ℕ) ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall fun j => labelledSectorEnergy_le_sum_partial_sq hr n (u j).property.1

/-- Lemma 3.1, conditional only on the exact weighted-coordinate theorem. -/
theorem closable_of_sectorRegularity_of_weightedPartial (hpartial : WeightedPartialGraphNull)
    {μ : Law} {p : SectorDensities} (hreg : SectorRegularity μ p) : Closable μ := by
  apply closable_of_labelledSectorVanishing hreg
  intro u hL2 hCauchy m n
  exact labelledSectorEnergy_tendsto_zero_of_weightedPartial hpartial (by positivity)
    (hreg _ (by positivity)) n u hL2 hCauchy

/-- Lemma 3.1 for the paper's actual sector regularity assumption and form. -/
theorem closable_of_sectorRegularity {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p) : Closable μ :=
  closable_of_sectorRegularity_of_weightedPartial weightedPartialGraphNull hreg

end
end CollisionNoncollision
