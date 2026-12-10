module

public import SineBetaDLR.DLRUniformMoveDiscrepancy
public import SineBetaDLR.FiniteBoundaryOrientedSide

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- A logarithmic potential anchored at the origin. The constant cancels
between two configurations of the same particle count. -/
def dlrAnchoredExteriorRow (x y : ℝ) : ℝ :=
  logKernel (x-y) - logKernel (-y)

def dlrOutwardCoordinate (side : BoundarySide) (A y : ℝ) : ℝ :=
  match side with
  | .left => -A-y
  | .right => y-A

def dlrInteriorDistance (side : BoundarySide) (A x : ℝ) : ℝ :=
  match side with
  | .left => A+x
  | .right => A-x

private theorem dlrOutwardCoordinate_mem (side : BoundarySide) {A T y : ℝ}
    (hy : y ∈ dlrFarSide side A T) :
    dlrOutwardCoordinate side A y ∈ Icc 0 T := by
  cases side <;> simp only [dlrFarSide, dlrOutwardCoordinate, mem_Icc] at hy ⊢ <;>
    constructor <;> linarith [hy.1, hy.2]

private def anchoredLog (A s t : ℝ) : ℝ :=
  -Real.log (s+t) + Real.log (A+t)

def dlrAnchoredLogDerivative (A s t : ℝ) : ℝ :=
  (A+t)⁻¹ - (s+t)⁻¹

private theorem hasDerivAt_anchoredLog {A s t : ℝ}
    (hA : 0 < A+t) (hs : 0 < s+t) :
    HasDerivAt (anchoredLog A s) (dlrAnchoredLogDerivative A s t) t := by
  have hAt := (Real.hasDerivAt_log hA.ne').comp t ((hasDerivAt_id t).const_add A)
  have hst := (Real.hasDerivAt_log hs.ne').comp t ((hasDerivAt_id t).const_add s)
  convert hst.neg.add hAt using 1
  · funext u
    rfl
  · simp only [dlrAnchoredLogDerivative, mul_one]
    ring

private theorem abs_anchoredLog_le {A s t : ℝ} (hA : 1 ≤ A) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    |anchoredLog A s t| ≤ |s-A| / (1+t) := by
  have ha : 0 < A+t := by linarith
  have hc : 0 < s+t := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div ha.ne' hc.ne', show (A+t)/(s+t)-1 = (A-s)/(s+t) from by
    field_simp; ring] at h₁
  rw [Real.log_div hc.ne' ha.ne', show (s+t)/(A+t)-1 = (s-A)/(A+t) from by
    field_simp; ring] at h₂
  have bound (m : ℝ) (hm : 1 ≤ m) {b : ℝ} (hb : b ≤ |s-A|) :
      b / (m+t) ≤ |s-A| / (1+t) := by
    calc
      _ ≤ |s-A| / (m+t) := div_le_div_of_nonneg_right hb (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)
  apply abs_le.mpr
  constructor
  · have h := h₂.trans (bound A hA (le_abs_self _))
    dsimp [anchoredLog]
    linarith
  · have h := h₁.trans (bound s hs (by rw [← neg_sub]; exact neg_le_abs _))
    dsimp [anchoredLog]
    linarith

private theorem abs_dlrAnchoredLogDerivative_le {A s t : ℝ}
    (hA : 1 ≤ A) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    |dlrAnchoredLogDerivative A s t| ≤ |s-A| / (1+t)^2 := by
  have hAt : 0 < A+t := by linarith
  have hst : 0 < s+t := by linarith
  rw [dlrAnchoredLogDerivative, show (A+t)⁻¹ - (s+t)⁻¹ =
    (s-A)/((A+t)*(s+t)) from by field_simp; ring, abs_div,
    abs_of_pos (mul_pos hAt hst)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (by linarith))
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) hAt.le

private theorem anchoredExteriorRow_eq_coordinate
    (side : BoundarySide) {A T x y : ℝ} (hx : |x| < A) (hy : y ∈ dlrFarSide side A T) :
    dlrAnchoredExteriorRow x y =
      anchoredLog A (dlrInteriorDistance side A x) (dlrOutwardCoordinate side A y) := by
  have habs := abs_lt.mp hx
  cases side
  · simp only [dlrFarSide, mem_Icc] at hy
    have h₁ : |x-y| = x-y := abs_of_nonneg (by linarith [habs.1, hy.2])
    have h₂ : |-y| = -y := abs_of_nonneg (by linarith [habs.1, habs.2, hy.2])
    rw [dlrAnchoredExteriorRow, logKernel, logKernel, h₁, h₂,
      anchoredLog, dlrInteriorDistance, dlrOutwardCoordinate]
    rw [show A + x + (-A - y) = x-y by ring, show A + (-A-y) = -y by ring]
    ring
  · simp only [dlrFarSide, mem_Icc] at hy
    have h₁ : |x-y| = y-x := by rw [abs_of_nonpos (by linarith [habs.2, hy.1])]; ring
    have h₂ : |-y| = y := abs_of_nonpos (by linarith [habs.1, habs.2, hy.1]) |>.trans (neg_neg y)
    rw [dlrAnchoredExteriorRow, logKernel, logKernel, h₁, h₂,
      anchoredLog, dlrInteriorDistance, dlrOutwardCoordinate]
    rw [show A - x + (y - A) = y-x by ring, show A + (y-A) = y by ring]
    ring

private theorem integral_anchoredExteriorRow_dlrFarSide (side : BoundarySide)
    {A T x : ℝ} (hT : 0 ≤ T) (hx : |x| < A) :
    (∫ y in dlrFarSide side A T, dlrAnchoredExteriorRow x y) =
      ∫ t in (0 : ℝ)..T, anchoredLog A (dlrInteriorDistance side A x) t := by
  cases side
  · change (∫ y in Icc (-A-T) (-A), dlrAnchoredExteriorRow x y) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -A-T ≤ -A)]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := T)
      (dlrAnchoredExteriorRow x) (-A)
    rw [sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    change dlrAnchoredExteriorRow x (-A-t) = _
    rw [anchoredExteriorRow_eq_coordinate .left (T := T) hx
      (show -A-t ∈ dlrFarSide .left A T from
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
    rw [dlrOutwardCoordinate, sub_sub_cancel]
  · change (∫ y in Icc A (A+T), dlrAnchoredExteriorRow x y) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : A ≤ A+T)]
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := T)
      (dlrAnchoredExteriorRow x) A
    rw [add_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    change dlrAnchoredExteriorRow x (A+t) = _
    rw [anchoredExteriorRow_eq_coordinate .right (T := T) hx
      (show A+t ∈ dlrFarSide .right A T from ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    rw [dlrOutwardCoordinate, add_sub_cancel_left]

private theorem real_count_dlrFarSide_ofTuple (side : BoundarySide)
    {A T : ℝ} {n : ℕ} (v : Fin n → ℝ) :
    dlrFarSideCount side A (Configuration.ofTuple v) T =
      ∑ i, if v i ∈ dlrFarSide side A T then 1 else 0 := by
  have hB := measurableSet_dlrFarSide side A T
  have hb := isBounded_dlrFarSide side A T
  have h := congrArg ENNReal.toReal ((Configuration.ofTuple v).measure_eq_count hB hb)
  simp only [ENNReal.toReal_natCast] at h
  unfold dlrFarSideCount
  rw [← h]
  change ((∑ i, Measure.dirac (v i)) (dlrFarSide side A T)).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i ∈ dlrFarSide side A T <;> simp [Measure.dirac_apply' _ hB, hi]

private theorem dlrFarSideCount_restrict (side : BoundarySide) (γ : Configuration)
    {A t T : ℝ} (ht : t ≤ T) :
    dlrFarSideCount side A
        (γ.restrict (dlrFarSide side A T) (measurableSet_dlrFarSide side A T)) t =
      dlrFarSideCount side A γ t := by
  have hsub : dlrFarSide side A t ⊆ dlrFarSide side A T := by
    cases side
    · exact Icc_subset_Icc_left (sub_le_sub_left ht _)
    · exact Icc_subset_Icc_right (add_le_add_right ht _)
  unfold dlrFarSideCount Configuration.count
  rw [Configuration.restrict, Measure.restrict_apply (measurableSet_dlrFarSide side A t),
    inter_eq_left.mpr hsub]

theorem dlrFarSideDiscrepancy_eq_tuple_ae (side : BoundarySide) (γ : Configuration)
    {A T : ℝ} {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i ∈ dlrFarSide side A T)
    (hrep : Configuration.ofTuple v =
      γ.restrict (dlrFarSide side A T) (measurableSet_dlrFarSide side A T)) :
    (fun t => dlrFarSideDiscrepancy side A (γ,t)) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => tupleCumulative (fun i => dlrOutwardCoordinate side A (v i)) t-t) := by
  have hAvoid : ∀ᵐ t : ℝ, ∀ i, dlrOutwardCoordinate side A (v i) ≠ t := by
    apply ae_all_iff.mpr
    intro i
    simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hAvoid] with t ht hne
  rw [dlrFarSideDiscrepancy, ← dlrFarSideCount_restrict side γ ht.2, ← hrep,
    real_count_dlrFarSide_ofTuple, tupleCumulative]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hiff : v i ∈ dlrFarSide side A t ↔ dlrOutwardCoordinate side A (v i) < t := by
    have hvi := hv i
    have hni := hne i
    cases side <;> simp only [dlrFarSide, mem_Icc, dlrOutwardCoordinate] at hvi hni ⊢
    · exact ⟨fun h => lt_of_le_of_ne (by linarith [h.1]) hni,
        fun h => ⟨by linarith, hvi.2⟩⟩
    · exact ⟨fun h => lt_of_le_of_ne (by linarith [h.2]) hni,
        fun h => ⟨hvi.1, by linarith⟩⟩
  rw [hiff]
  by_cases h : dlrOutwardCoordinate side A (v i) < t <;> simp [h, Set.indicator]

/-- The finite one-sided logarithmic potential with its actual uniform
exterior background removed and with the test anchored at the origin. -/
def dlrFarCenteredRow (side : BoundarySide) (A : ℝ) (γ : Configuration) (T x : ℝ) : ℝ :=
  (∫ y in dlrFarSide side A T, dlrAnchoredExteriorRow x y ∂γ.measure) -
    ∫ y in dlrFarSide side A T, dlrAnchoredExteriorRow x y

private theorem dlrFarCenteredRow_eq (side : BoundarySide) (γ : Configuration)
    {A T x : ℝ} (hA : 1 ≤ A) (hT : 0 ≤ T) (hx : |x| < A)
    (hs : 1 ≤ dlrInteriorDistance side A x) :
    dlrFarCenteredRow side A γ T x =
      anchoredLog A (dlrInteriorDistance side A x) T * dlrFarSideDiscrepancy side A (γ,T) -
      ∫ t in Ioc 0 T, dlrFarSideDiscrepancy side A (γ,t) *
        dlrAnchoredLogDerivative A (dlrInteriorDistance side A x) t := by
  let E := dlrFarSide side A T
  let n := γ.count E
  let s := dlrInteriorDistance side A x
  obtain ⟨v₀, hv₀⟩ := Configuration.exists_tuple_of_mem_fibre (measurableSet_dlrFarSide side A T)
    (γ.restrict_fibre (measurableSet_dlrFarSide side A T) (isBounded_dlrFarSide side A T))
  let v : Fin n → ℝ := fun i => v₀ i
  have hv : ∀ i, v i ∈ E := fun i => (v₀ i).property
  have hRep : Configuration.ofTuple v = γ.restrict E (measurableSet_dlrFarSide side A T) := hv₀
  let z := fun i => dlrOutwardCoordinate side A (v i)
  have hz : ∀ i, z i ∈ Icc 0 T := fun i => dlrOutwardCoordinate_mem side (hv i)
  have hPosA (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < A+t := by linarith [ht.1]
  have hPoss (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < s+t := by linarith [ht.1]
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (anchoredLog A s) (dlrAnchoredLogDerivative A s t) t :=
    hasDerivAt_anchoredLog (hPosA t ht) (hPoss t ht)
  have hF : ContinuousOn (anchoredLog A s) (Icc 0 T) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hDf : ContinuousOn (dlrAnchoredLogDerivative A s) (Icc 0 T) :=
    ((continuous_const.add continuous_id).continuousOn.inv₀ fun t ht => (hPosA t ht).ne').sub
      ((continuous_const.add continuous_id).continuousOn.inv₀ fun t ht => (hPoss t ht).ne')
  have hSum := sum_sub_background_eq_cumulative (c := 1) z hT hz hF hDf
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have hAtom :
      (∫ y in E, dlrAnchoredExteriorRow x y ∂γ.measure) = ∑ i, anchoredLog A s (z i) := by
    change (∫ y, dlrAnchoredExteriorRow x y ∂(γ.restrict E (measurableSet_dlrFarSide side A T)).measure) = _
    rw [← hRep, Configuration.integral_ofTuple]
    exact Finset.sum_congr rfl fun i _ => anchoredExteriorRow_eq_coordinate side hx (hv i)
  rw [dlrFarCenteredRow, hAtom, integral_anchoredExteriorRow_dlrFarSide side hT hx]
  change (∑ i, anchoredLog A s (z i)) - (∫ t in (0 : ℝ)..T, anchoredLog A s t) = _
  rw [← one_mul (∫ t in (0 : ℝ)..T, anchoredLog A s t), hSum, sub_zero, one_mul,
    intervalIntegral.integral_of_le hT]
  have hd : dlrFarSideDiscrepancy side A (γ,T) = (n : ℝ) - T := rfl
  rw [hd]
  congr 1
  apply integral_congr_ae
  filter_upwards [dlrFarSideDiscrepancy_eq_tuple_ae side γ v hv hRep] with t ht
  rw [ht]
  simp only [sub_zero, one_mul, z, s]

/-- The one-sided infinite centered potential, with the same anchoring as
the finite expression. -/
def dlrFarCenteredRowLimit (side : BoundarySide) (A : ℝ) (γ : Configuration) (x : ℝ) : ℝ :=
  -∫ t in Ioi (0 : ℝ), dlrFarSideDiscrepancy side A (γ,t) *
    dlrAnchoredLogDerivative A (dlrInteriorDistance side A x) t

private theorem dlrFarCenteredRow_error_le
    (side : BoundarySide) (γ : Configuration) {A B T x : ℝ} (hB : 0 ≤ B)
    (hA : B+1 ≤ A) (hT : 0 ≤ T) (hx : |x| ≤ B)
    (hI : IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) (Ioi 0)) :
    |dlrFarCenteredRow side A γ T x - dlrFarCenteredRowLimit side A γ x| ≤
      B * (|dlrFarSideDiscrepancy side A (γ,T)/(1+T)| +
        ∫ t in Ioi T, |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) := by
  let D := fun t => dlrFarSideDiscrepancy side A (γ,t)
  let s := dlrInteriorDistance side A x
  let F := fun t => D t * dlrAnchoredLogDerivative A s t
  let g := fun t => |D t| / (1+t)^2
  have hA₁ : 1 ≤ A := by linarith
  have hxA : |x| < A := by linarith
  have hxabs := abs_le.mp hx
  have hs : 1 ≤ s := by
    cases side <;> dsimp [s, dlrInteriorDistance] <;> linarith [hxabs.1, hxabs.2]
  have hsx : |s-A| ≤ B := by
    have hS : |s-A| = |x| := by
      cases side
      · change |A+x-A| = |x|
        rw [add_sub_cancel_left]
      · change |A-x-A| = |x|
        rw [show A-x-A = -x by ring, abs_neg]
    rwa [hS]
  have hFMeas : Measurable F :=
    ((measurable_dlrFarSideDiscrepancy side A).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_const.add measurable_id).inv.sub
        (measurable_const.add measurable_id).inv)
  have hFW (t : ℝ) (ht : 0 ≤ t) : |F t| ≤ B * g t := by
    change |D t * dlrAnchoredLogDerivative A s t| ≤ B * (|D t| / (1+t)^2)
    rw [abs_mul]
    calc
      _ ≤ |D t| * (|s-A|/(1+t)^2) :=
        mul_le_mul_of_nonneg_left (abs_dlrAnchoredLogDerivative_le hA₁ hs ht) (abs_nonneg _)
      _ ≤ |D t| * (B/(1+t)^2) := by gcongr
      _ = _ := by ring
  have hFI : IntegrableOn F (Ioi 0) := by
    apply (hI.const_mul B).mono' hFMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using hFW t ht.le
  rw [dlrFarCenteredRow_eq side γ hA₁ hT hxA hs, dlrFarCenteredRowLimit]
  change |anchoredLog A s T * D T - (∫ t in Ioc 0 T, F t) - -(∫ t in Ioi 0, F t)| ≤ _
  have hIoi := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := T) hFI
    (hFI.mono_set (Ioi_subset_Ioi hT))
  rw [intervalIntegral.integral_of_le hT] at hIoi
  rw [← hIoi, show anchoredLog A s T * D T - (∫ t in Ioc 0 T, F t) -
    -((∫ t in Ioc 0 T, F t) + ∫ t in Ioi T, F t) =
      anchoredLog A s T * D T + ∫ t in Ioi T, F t by ring]
  calc
    _ ≤ |anchoredLog A s T * D T| + |∫ t in Ioi T, F t| := abs_add_le _ _
    _ ≤ B * |D T/(1+T)| + B * ∫ t in Ioi T, g t := by
      apply add_le_add
      · rw [abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ 1+T)]
        calc
          _ ≤ (|s-A|/(1+T)) * |D T| :=
            mul_le_mul_of_nonneg_right (abs_anchoredLog_le hA₁ hs hT) (abs_nonneg _)
          _ ≤ (B/(1+T)) * |D T| := by gcongr
          _ = _ := by ring
      · rw [← integral_const_mul]
        have hJ := hFI.mono_set (Ioi_subset_Ioi hT)
        have hInt := (hI.mono_set (Ioi_subset_Ioi hT)).const_mul B
        exact abs_integral_le_integral_abs.trans
          (setIntegral_mono_on hJ.abs hInt measurableSet_Ioi
            (fun t ht => hFW t (hT.trans ht.le)))
    _ = _ := by rw [mul_add]

/-- Uniformly in a compact set of test positions, the far-side centered
potential converges using only its absolute discrepancy tail and vanishing
normalized endpoint discrepancy. -/
theorem tendstoUniformlyOn_dlrFarCenteredRow
    (side : BoundarySide) (γ : Configuration) {A B : ℝ} (hB : 0 ≤ B) (hA : B+1 ≤ A)
    (hI : IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) (Ioi 0))
    (hD : Tendsto (fun t => dlrFarSideDiscrepancy side A (γ,t)/(1+t)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun T => dlrFarCenteredRow side A γ T)
      (dlrFarCenteredRowLimit side A γ) atTop (Icc (-B) B) := by
  have hTail := tendsto_integral_Ioi_zero (μ := (volume : Measure ℝ)) (f := fun t =>
    |dlrFarSideDiscrepancy side A (γ,t)| / (1+t)^2) tendsto_id
  have h := ((hD.abs).add hTail).const_mul B
  simp only [abs_zero, zero_add, mul_zero] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually (gt_mem_nhds hε)] with T hT hεT x hx
  rw [dist_comm, Real.dist_eq]
  exact (dlrFarCenteredRow_error_le side γ hB hA hT (abs_le.mpr hx) hI).trans_lt hεT

/-- Absolute one-side discrepancy for two finite cutoffs. Both normalized
endpoints are retained, along with the integral on their exact difference. -/
def dlrFarSideCutoffTailError (side : BoundarySide) (A S T : ℝ) (γ : Configuration) : ℝ :=
  |dlrFarSideDiscrepancy side A (γ,S)/(1+S)| +
    |dlrFarSideDiscrepancy side A (γ,T)/(1+T)| +
    ∫ t in Ioc S T, |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2

theorem dlrFarSideCutoffTailError_nonneg (side : BoundarySide) (A S T : ℝ) (γ : Configuration) :
    0 ≤ dlrFarSideCutoffTailError side A S T γ := by
  unfold dlrFarSideCutoffTailError
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (integral_nonneg fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _))

theorem measurable_dlrFarSideCutoffTailError (side : BoundarySide) (A S T : ℝ) :
    Measurable (dlrFarSideCutoffTailError side A S T) := by
  let D := dlrFarSideDiscrepancy side A
  let Q := Configuration × ℝ
  have hD : Measurable D := measurable_dlrFarSideDiscrepancy side A
  have hDen : Measurable (fun p : Q => (1+p.2)^2) := measurable_snd.const_add (1 : ℝ) |>.pow_const 2
  have hW : Measurable ((fun p : Q => ‖D p‖) / (fun p : Q => (1+p.2)^2)) := hD.norm.div hDen
  have hInt := hW.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc S T))
  have hInt' : Measurable (fun γ => ∫ t in Ioc S T, |D (γ,t)|/(1+t)^2) := by
    have hm := hInt.measurable
    simp only [Pi.div_apply, Real.norm_eq_abs] at hm
    exact hm
  have hPoint (u : ℝ) : Measurable (fun γ => |D (γ,u)/(1+u)|) := by
    have h := ((hD.comp (measurable_id.prodMk (measurable_const (a := u)))).div_const (1+u)).norm
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs] using h
  exact ((hPoint S).add (hPoint T)).add hInt'

/-- The weighted tail over a finite side is integrable for every locally
finite configuration. No assertion about its infinite tail is needed. -/
theorem integrable_dlrWeightedSide_finite (side : BoundarySide) (A : ℝ) (γ : Configuration)
    {S T : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2) (Ioc S T) := by
  let C := dlrFarSideCount side A γ T + T
  have hm : Measurable (fun t => dlrFarSideDiscrepancy side A (γ,t)) :=
    (measurable_dlrFarSideDiscrepancy side A).comp (measurable_const.prodMk measurable_id)
  have hDen := (measurable_id.const_add (1 : ℝ)).pow_const 2
  have hmW := hm.norm.div hDen
  have hMeas : Measurable (fun t => |dlrFarSideDiscrepancy side A (γ,t)|/(1+t)^2) := by
    convert hmW using 1
    funext t
    simp only [Real.norm_eq_abs, Pi.div_apply, id_eq]
  apply (integrableOn_const (C := C) (by simp : volume (Ioc S T) ≠ ⊤)).mono'
    hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ : 0 ≤ t := hS.trans ht.1.le
  have hN : 0 ≤ dlrFarSideCount side A γ t := Nat.cast_nonneg _
  have hD : |dlrFarSideDiscrepancy side A (γ,t)| ≤ C := by
    have he := abs_sub (dlrFarSideCount side A γ t) t
    rw [abs_of_nonneg hN, abs_of_nonneg ht₀] at he
    exact he.trans (add_le_add (monotone_dlrFarSideCount side A γ ht.2) ht.2)
  rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg (sq_nonneg (1+t))]
  apply (div_le_self (abs_nonneg _) ?_).trans hD
  nlinarith only [ht₀, sq_nonneg t]

/-- Direct comparison of two finite one-sided centered logarithmic rows.
This applies to a finite circular configuration without a tail assumption
beyond its fundamental cell. -/
theorem abs_dlrFarCenteredRow_sub_finite_le
    (side : BoundarySide) (γ : Configuration) {A B S T x : ℝ}
    (hB : 0 ≤ B) (hA : B+1 ≤ A) (hS : 0 ≤ S) (hST : S ≤ T) (hx : |x| ≤ B) :
    |dlrFarCenteredRow side A γ T x - dlrFarCenteredRow side A γ S x| ≤
      B * dlrFarSideCutoffTailError side A S T γ := by
  let D := fun t => dlrFarSideDiscrepancy side A (γ,t)
  let s := dlrInteriorDistance side A x
  let F := fun t => D t * dlrAnchoredLogDerivative A s t
  let g := fun t => |D t| / (1+t)^2
  have hA₁ : 1 ≤ A := by linarith
  have hxA : |x| < A := by linarith
  have hxabs := abs_le.mp hx
  have hs : 1 ≤ s := by
    cases side <;> dsimp [s, dlrInteriorDistance] <;> linarith [hxabs.1, hxabs.2]
  have hsx : |s-A| ≤ B := by
    have h : s-A = x ∨ s-A = -x := by
      cases side
      · left; change A+x-A = x; ring
      · right; change A-x-A = -x; ring
    rcases h with h | h
    · rwa [h]
    · rwa [h, abs_neg]
  have hT : 0 ≤ T := hS.trans hST
  have hFMeas : Measurable F :=
    ((measurable_dlrFarSideDiscrepancy side A).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_const.add measurable_id).inv.sub (measurable_const.add measurable_id).inv)
  have hFW (t : ℝ) (ht : 0 ≤ t) : |F t| ≤ B * g t := by
    change |D t * dlrAnchoredLogDerivative A s t| ≤ B * (|D t|/(1+t)^2)
    rw [abs_mul]
    calc
      _ ≤ |D t| * (|s-A|/(1+t)^2) :=
        mul_le_mul_of_nonneg_left (abs_dlrAnchoredLogDerivative_le hA₁ hs ht) (abs_nonneg _)
      _ ≤ |D t| * (B/(1+t)^2) := by gcongr
      _ = _ := by ring
  have hInt {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn F (Ioc a b) := by
    apply ((integrable_dlrWeightedSide_finite side A γ ha).const_mul B).mono'
      hFMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hFW t (ha.trans ht.1.le)
  have hSub :
      (∫ t in Ioc (0 : ℝ) T, F t) =
        (∫ t in Ioc (0 : ℝ) S, F t) + ∫ t in Ioc S T, F t := by
    rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hS,
      ← intervalIntegral.integral_of_le hST]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr (hInt le_rfl))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hST).mpr (hInt hS))).symm
  rw [dlrFarCenteredRow_eq side γ hA₁ hT hxA hs,
    dlrFarCenteredRow_eq side γ hA₁ hS hxA hs]
  change |anchoredLog A s T * D T - (∫ t in Ioc (0 : ℝ) T, F t) -
    (anchoredLog A s S * D S - ∫ t in Ioc (0 : ℝ) S, F t)| ≤ _
  rw [hSub, show anchoredLog A s T * D T -
      ((∫ t in Ioc (0 : ℝ) S, F t) + ∫ t in Ioc S T, F t) -
        (anchoredLog A s S * D S - ∫ t in Ioc (0 : ℝ) S, F t) =
      (anchoredLog A s T * D T - anchoredLog A s S * D S) -
        ∫ t in Ioc S T, F t by ring]
  have hEnd {u : ℝ} (hu : 0 ≤ u) :
      |anchoredLog A s u * D u| ≤ B * |D u/(1+u)| := by
    rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < 1+u)]
    calc
      _ ≤ (|s-A|/(1+u)) * |D u| :=
        mul_le_mul_of_nonneg_right (abs_anchoredLog_le hA₁ hs hu) (abs_nonneg _)
      _ ≤ (B/(1+u)) * |D u| := by gcongr
      _ = _ := by ring
  have hTerm : |∫ t in Ioc S T, F t| ≤ B * ∫ t in Ioc S T, g t := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on (hInt hS).abs
        ((integrable_dlrWeightedSide_finite side A γ hS).const_mul B)
        measurableSet_Ioc (fun t ht => hFW t (hS.trans ht.1.le)))
  calc
    _ ≤ (|anchoredLog A s T * D T| + |anchoredLog A s S * D S|) +
      |∫ t in Ioc S T, F t| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (B*|D T/(1+T)| + B*|D S/(1+S)|) + B * ∫ t in Ioc S T, g t :=
      add_le_add (add_le_add (hEnd hT) (hEnd hS)) hTerm
    _ = _ := by unfold dlrFarSideCutoffTailError; dsimp only [D,g]; ring

end

end SineBetaDLR

end
