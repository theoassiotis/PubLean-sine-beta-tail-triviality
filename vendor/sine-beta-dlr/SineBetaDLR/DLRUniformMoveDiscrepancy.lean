module

public import SineBetaDLR.BoundaryDiscrepancy

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The interval on the selected side of a symmetric window of radius A. -/
def dlrFarSide (side : BoundarySide) (A t : ℝ) : Set ℝ :=
  match side with
  | .left => Icc (-A-t) (-A)
  | .right => Icc A (A+t)

@[simp] theorem measurableSet_dlrFarSide (side : BoundarySide) (A t : ℝ) :
    MeasurableSet (dlrFarSide side A t) := by cases side <;> exact measurableSet_Icc

theorem isBounded_dlrFarSide (side : BoundarySide) (A t : ℝ) :
    Bornology.IsBounded (dlrFarSide side A t) := by
  cases side <;> exact Metric.isBounded_Icc _ _

/-- Counting in a one-sided interval based at the auxiliary exterior endpoint. -/
def dlrFarSideCount (side : BoundarySide) (A : ℝ) (γ : Configuration) (t : ℝ) : ℝ :=
  γ.count (dlrFarSide side A t)

theorem measurable_dlrFarSideCount (side : BoundarySide) (A : ℝ) :
    Measurable (fun p : Configuration × ℝ => dlrFarSideCount side A p.1 p.2) := by
  have hc : Measurable (Prod.fst : Configuration × ℝ → Configuration) := measurable_fst
  have ht : Measurable (Prod.snd : Configuration × ℝ → ℝ) := measurable_snd
  cases side
  · let ends : Configuration × ℝ → ℝ × ℝ := fun p => (-A-p.2, -A)
    have hEnds : Measurable ends := (measurable_const.sub ht).prodMk measurable_const
    change Measurable (fun p : Configuration × ℝ => (p.1.count (Icc (-A-p.2) (-A)) : ℝ))
    have hh := Configuration.measurable_real_count_Icc_endpoints.comp (hc.prodMk hEnds)
    convert hh using 1; rfl
  · let ends : Configuration × ℝ → ℝ × ℝ := fun p => (A, A+p.2)
    have hEnds : Measurable ends := measurable_const.prodMk (measurable_const.add ht)
    change Measurable (fun p : Configuration × ℝ => (p.1.count (Icc A (A+p.2)) : ℝ))
    have hh := Configuration.measurable_real_count_Icc_endpoints.comp (hc.prodMk hEnds)
    convert hh using 1; rfl

theorem monotone_dlrFarSideCount (side : BoundarySide) (A : ℝ) (γ : Configuration) :
    Monotone (dlrFarSideCount side A γ) := by
  intro s t hst
  have hs := γ.measure_eq_count (measurableSet_dlrFarSide side A s) (isBounded_dlrFarSide side A s)
  have ht := γ.measure_eq_count (measurableSet_dlrFarSide side A t) (isBounded_dlrFarSide side A t)
  have hsub : dlrFarSide side A s ⊆ dlrFarSide side A t := by
    cases side
    · exact Icc_subset_Icc_left (sub_le_sub_left hst _)
    · exact Icc_subset_Icc_right (add_le_add_right hst _)
  have h := measure_mono (μ := γ.measure) hsub
  rw [hs, ht, Nat.cast_le] at h
  exact Nat.cast_le.mpr h

/-- Center the one-sided count by the length of the side. -/
def dlrFarSideDiscrepancy (side : BoundarySide) (A : ℝ) (p : Configuration × ℝ) : ℝ :=
  dlrFarSideCount side A p.1 p.2 - p.2

theorem measurable_dlrFarSideDiscrepancy (side : BoundarySide) (A : ℝ) :
    Measurable (dlrFarSideDiscrepancy side A) :=
  (measurable_dlrFarSideCount side A).sub measurable_snd

private theorem lintegral_dlrFarSideDiscrepancy_square_le {P : PointProcess} {C : ℝ}
    (hC : ∀ a b : ℝ, a ≤ b → countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * (b-a)))
    (side : BoundarySide) (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ γ, ENNReal.ofReal ((dlrFarSideDiscrepancy side A (γ,t)) ^ 2) ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal (C*t) := by
  cases side
  · simpa only [dlrFarSideDiscrepancy, dlrFarSideCount, dlrFarSide, countDiscrepancySecondMoment,
      sub_sub_cancel] using hC (-A-t) (-A) (by linarith)
  · simpa only [dlrFarSideDiscrepancy, dlrFarSideCount, dlrFarSide, countDiscrepancySecondMoment,
      add_sub_cancel_left] using hC A (A+t) (by linarith)

/-- The one-sided discrepancy divided by the quadratic weight is absolutely
integrable almost surely. The bound only needs the linear count variance. -/
theorem LinearCountDiscrepancy.ae_integrable_dlrFarSideDiscrepancy
    {P : PointProcess} (hP : LinearCountDiscrepancy P) (side : BoundarySide) (A : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) (Ioi 0) := by
  obtain ⟨C, hC, hVar⟩ := hP
  let μ := (P : Measure Configuration)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let D := dlrFarSideDiscrepancy side A
  let W : Configuration × ℝ → ℝ := (fun p => ‖D p‖) / (fun p => (1+p.2)^2)
  have hmD : Measurable D := measurable_dlrFarSideDiscrepancy side A
  have hwDen₀ : Measurable (fun p : Configuration × ℝ => 1+p.2) :=
    (measurable_snd.const_add 1)
  have hWDen : Measurable (fun p : Configuration × ℝ => (1+p.2)^2) := hwDen₀.pow_const 2
  have hmW : Measurable W := hmD.norm.div hWDen
  have hE (t : ℝ) (ht : 0 < t) : (∫⁻ γ, ENNReal.ofReal (W (γ,t)) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt C * exteriorTailKernel 1 t) := by
    have h := lintegral_abs_exteriorDiscrepancyIntegrand_le (μ := μ) (S := fun _ => 1)
      (D := D) (v := fun t => C*t) (A := 1) (s := 1) (t := t)
      measurable_const hmD zero_le_one zero_lt_one ht (mul_nonneg hC ht.le)
      (by simp [μ]) (lintegral_dlrFarSideDiscrepancy_square_le hVar side A ht.le)
    simp only [Real.sqrt_one, one_mul, exteriorVarianceKernel, Real.sqrt_mul hC,
      mul_div_assoc, exteriorTailKernel] at h ⊢
    exact h.trans_eq' (by
      apply lintegral_congr
      intro γ
      simp only [W, Pi.div_apply, Real.norm_eq_abs, exteriorDiscrepancyIntegrand]
      rw [one_mul, abs_div, abs_of_nonneg (sq_nonneg (1+t))])
  let F : Configuration × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (W p)
  have hF : Measurable F := hmW.ennreal_ofReal
  have hOuter : Measurable (fun γ => ∫⁻ t, F (γ,t) ∂ν) := hF.lintegral_prod_right'
  have hI : Integrable (fun t => Real.sqrt C * exteriorTailKernel 1 t) ν :=
    integrableOn_exteriorTailKernel_one.const_mul _
  have hFinite : (∫⁻ γ, ∫⁻ t, F (γ,t) ∂ν ∂μ) ≠ ⊤ := by
    have he := lintegral_prod_symm (μ := μ) (ν := ν) F hF.aemeasurable
    rw [← lintegral_prod F hF.aemeasurable, he]
    have hEF : (fun t => ∫⁻ γ, F (γ,t) ∂μ) ≤ᵐ[ν]
        (fun t => ENNReal.ofReal (Real.sqrt C * exteriorTailKernel 1 t)) := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with t ht
      exact hE t ht
    apply ((lintegral_mono_ae hEF).trans_lt _).ne
    rw [← ofReal_integral_eq_lintegral_ofReal hI]
    · exact ENNReal.ofReal_lt_top
    · exact ae_of_all _ fun _ => mul_nonneg (Real.sqrt_nonneg _) (exteriorTailKernel_nonneg _ _)
  filter_upwards [ae_lt_top hOuter hFinite] with γ hγ
  have hw : Measurable (fun t => W (γ,t)) := hmW.comp (measurable_const.prodMk measurable_id)
  refine ⟨hw.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  convert hγ using 1
  apply lintegral_congr
  intro t
  exact Real.enorm_eq_ofReal (div_nonneg (abs_nonneg _) (sq_nonneg _))

/-- An integrable weighted discrepancy cannot have a relative excursion at
large radius. A positive excursion persists to the right and a negative
excursion persists to the left by monotonicity of the uncentered count. -/
theorem tendsto_relative_discrepancy_of_integrable {N : ℝ → ℝ} (hN : Monotone N)
    (hI : IntegrableOn (fun t => |N t - t| / (1+t)^2) (Ioi 0)) :
    Tendsto (fun t => (N t - t) / (1+t)) atTop (𝓝 0) := by
  let g := fun t : ℝ => |N t - t| / (1+t)^2
  have hTail : Tendsto (fun r : ℝ => ∫ t in Ioi (r / 2), g t) atTop (𝓝 0) := by
    exact tendsto_integral_Ioi_zero (f := g)
      ((tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).atTop_div_const (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := min ε (1/2 : ℝ)
  have hd : 0 < d := lt_min hε (by norm_num)
  have hd₁ : d ≤ 1/2 := min_le_right _ _
  have hdε : d ≤ ε := min_le_left _ _
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hTail.eventually (gt_mem_nhds (show 0 < d ^ 2 / 36 by positivity))]
    with r hr hSmall
  change (∫ t in Ioi (r/2), g t) < d ^ 2 / 36 at hSmall
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (by linarith : 0 ≤ 1+r)]
  by_contra! hBad
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hBad' : d*r ≤ |N r - r| := by
    have hBad'' := (le_div_iff₀ (show 0 < 1+r by linarith)).mp hBad
    calc
      d*r ≤ d*(1+r) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ ε*(1+r) := mul_le_mul_of_nonneg_right hdε (by linarith)
      _ ≤ _ := hBad''
  have hLower {y : ℝ} (hy : y ∈ Icc (r/2) (3*r/2))
      (hny : d*r/2 ≤ |N y-y|) : d/(18*r) ≤ g y := by
    have hyd : 0 < 1+y := by linarith [hy.1]
    have h3 : 1+y ≤ 3*r := by linarith [hy.2]
    have hs : (1+y)^2 ≤ (3*r)^2 :=
      (sq_le_sq₀ hyd.le (by positivity)).mpr h3
    dsimp [g]
    apply (le_div_iff₀ (sq_pos_of_pos hyd)).mpr
    calc
      _ ≤ (d/(18*r)) * (3*r)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = d*r/2 := by field_simp; ring
      _ ≤ _ := hny
  have hContr {u v : ℝ} (hu : r/2 ≤ u) (huv : u ≤ v)
      (hLength : v-u = d*r/2)
      (hLow : ∀ y ∈ Ioc u v, d/(18*r) ≤ g y) : False := by
    have hsub : Ioc u v ⊆ Ioi (r/2) := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hu)
    have h₁ : (∫ _ : ℝ in Ioc u v, d/(18*r)) ≤ ∫ t in Ioc u v, g t :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hI.mono_set (hsub.trans (Ioi_subset_Ioi (by linarith)))) measurableSet_Ioc hLow
    have h₂ : (∫ t in Ioc u v, g t) ≤ ∫ t in Ioi (r/2), g t :=
      setIntegral_mono_set (hI.mono_set (Ioi_subset_Ioi (by linarith)))
        (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _))
        (ae_of_all _ hsub)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv), hLength] at h₁
    have hEq : d*r/2 * (d/(18*r)) = d^2/36 := by field_simp; ring
    rw [hEq] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) hSmall
  by_cases hsign : 0 ≤ N r-r
  · rw [abs_of_nonneg hsign] at hBad'
    apply hContr (u := r) (v := r+d*r/2) (by linarith) (by linarith [mul_nonneg hd.le hr₀.le]) (by ring)
    intro y hy
    have hcount := hN hy.1.le
    have hdr : d*r ≤ r/2 := by linarith [mul_le_mul_of_nonneg_right hd₁ hr₀.le]
    apply hLower ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (show d*r/2 ≤ N y-y by linarith [hy.2]).trans (le_abs_self _)
  · rw [abs_of_nonpos (le_of_not_ge hsign)] at hBad'
    have hdr : d*r ≤ r/2 := by linarith [mul_le_mul_of_nonneg_right hd₁ hr₀.le]
    apply hContr (u := r-d*r/2) (v := r) (by linarith) (by linarith [mul_nonneg hd.le hr₀.le]) (by ring)
    intro y hy
    have hcount := hN hy.2
    apply hLower ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (show d*r/2 ≤ -(N y-y) by linarith [hy.1]).trans (neg_le_abs _)

theorem LinearCountDiscrepancy.ae_dlrFarSideTail
    {P : PointProcess} (hP : LinearCountDiscrepancy P) (side : BoundarySide) (A : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) (Ioi 0) ∧
      Tendsto (fun t => dlrFarSideDiscrepancy side A (γ,t) / (1+t)) atTop (𝓝 0) := by
  filter_upwards [hP.ae_integrable_dlrFarSideDiscrepancy side A] with γ hγ
  exact ⟨hγ, tendsto_relative_discrepancy_of_integrable (monotone_dlrFarSideCount side A γ) hγ⟩

end

end SineBetaDLR

end
