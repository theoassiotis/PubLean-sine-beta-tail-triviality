module

public import SineBetaDLR.FiniteExteriorSide
public import SineBetaDLR.FiniteBoundaryTailLimit

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The finite exterior interval on the selected side of the window. -/
def finiteBoundaryExteriorSet (side : BoundarySide) (L T : ℝ) : Set ℝ :=
  match side with
  | .left => Icc (-T) 0
  | .right => Icc L (L + T)

/-- The distance of an interior point from the selected window endpoint. -/
def boundaryInteriorCoordinate (side : BoundarySide) (L u : ℝ) : ℝ :=
  match side with
  | .left => u
  | .right => L - u

/-- The outward distance from the selected endpoint. -/
def boundaryExteriorCoordinate (side : BoundarySide) (L u : ℝ) : ℝ :=
  match side with
  | .left => -u
  | .right => u - L

/-- Counting exterior interaction minus the uniform exterior background. -/
def finiteBoundaryCenteredPotential (side : BoundarySide) (L T : ℝ)
    (γ : Configuration) (u : ℝ) : ℝ :=
  (∫ v in finiteBoundaryExteriorSet side L T, -Real.log |u - v| ∂γ.measure) -
    ∫ v in finiteBoundaryExteriorSet side L T, -Real.log |u - v|

/-- The centered interaction of one finite exterior side with an interior configuration. -/
def finiteBoundaryCenteredInteraction (side : BoundarySide) (L T : ℝ)
    (γ η : Configuration) : ℝ :=
  ∫ u, finiteBoundaryCenteredPotential side L T γ u ∂η.measure

@[simp] theorem measurableSet_finiteBoundaryExteriorSet (side : BoundarySide) (L T : ℝ) :
    MeasurableSet (finiteBoundaryExteriorSet side L T) := by
  cases side <;> exact measurableSet_Icc

@[simp] theorem boundaryInteriorCoordinate_mem (side : BoundarySide) {L u : ℝ}
    (hu : u ∈ Ioo 0 L) : boundaryInteriorCoordinate side L u ∈ Ioo 0 L := by
  cases side <;> simp only [boundaryInteriorCoordinate] <;> constructor <;> linarith [hu.1, hu.2]

@[simp] theorem boundaryExteriorCoordinate_mem (side : BoundarySide) {L T u : ℝ}
    (hu : u ∈ finiteBoundaryExteriorSet side L T) :
    boundaryExteriorCoordinate side L u ∈ Icc 0 T := by
  cases side <;> simp only [finiteBoundaryExteriorSet, boundaryExteriorCoordinate, mem_Icc] at * <;>
    constructor <;> linarith [hu.1, hu.2]

theorem boundary_coordinates_distance (side : BoundarySide) {L u v : ℝ}
    (hu : u ∈ Icc 0 L) (hv : v ∈ finiteBoundaryExteriorSet side L 0 ∨
      (match side with | .left => v ≤ 0 | .right => L ≤ v)) :
    |u - v| = boundaryInteriorCoordinate side L u + boundaryExteriorCoordinate side L v := by
  cases side <;> simp only [finiteBoundaryExteriorSet, boundaryInteriorCoordinate,
    boundaryExteriorCoordinate, mem_Icc, add_zero, neg_zero] at *
  · have hv' : v ≤ 0 := hv.elim (fun h => h.2) id
    rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ u - v)]
    ring
  · have hv' : L ≤ v := hv.elim (fun h => h.1) id
    rw [abs_of_nonpos (by linarith [hu.2] : u - v ≤ 0)]
    ring

private theorem tupleCumulative_zero_of_le' {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (h : ∀ i, t ≤ x i) : tupleCumulative x t = 0 := by
  unfold tupleCumulative
  apply Finset.sum_eq_zero
  intro i _
  exact Set.indicator_of_notMem (not_lt.mpr (h i)) _

/-- Finite interior tuples strictly inside the window have a common positive
lower distance cutoff. This includes the empty tuple. -/
theorem exists_common_interior_cutoff {n : ℕ} {L : ℝ} (hL : 0 < L)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Ioo 0 L) (hy : ∀ i, y i ∈ Ioo 0 L) :
    ∃ a : ℝ, 0 < a ∧ a ≤ L ∧
      (∀ i, x i ∈ Icc a L) ∧ (∀ i, y i ∈ Icc a L) := by
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < L ∧
      (∀ i, a < x i) ∧ (∀ i, a < y i) := by
    filter_upwards [Ioo_mem_nhdsGT hL,
      Filter.eventually_all.mpr (fun i => Ioo_mem_nhdsGT (hx i).1),
      Filter.eventually_all.mpr (fun i => Ioo_mem_nhdsGT (hy i).1)] with a ha hax hay
    exact ⟨ha.2, fun i => (hax i).2, fun i => (hay i).2⟩
  obtain ⟨a, ha0, ha⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨a, ha, ha0.1.le, fun i => ⟨(ha0.2.1 i).le, (hx i).2.le⟩,
    fun i => ⟨(ha0.2.2 i).le, (hy i).2.le⟩⟩


theorem exteriorTailMeasure_restrict_snd_le (L T : ℝ) :
    (exteriorTailMeasure L).restrict {st : ℝ × ℝ | st.2 ≤ T} =
      (volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioc 0 T)) := by
  rw [exteriorTailMeasure, Measure.prod_restrict, Measure.prod_restrict,
    Measure.restrict_restrict (measurableSet_le measurable_snd measurable_const)]
  congr 1
  ext st
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Ioi, mem_Ioc]
  tauto

/-- The one-side finite Stieltjes formula on the whole open interior window.
The common lower cutoff is removed before applying Fubini. -/
theorem finiteCenteredExterior_sum_replacement_full {m n : ℕ}
    (z : Fin m → ℝ) (x y : Fin n → ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hz : ∀ i, z i ∈ Icc 0 T) (hx : ∀ i, x i ∈ Ioo 0 L)
    (hy : ∀ i, y i ∈ Ioo 0 L)
    (hTail : Integrable (fun st : ℝ × ℝ =>
      (tupleCumulative y st.1 - tupleCumulative x st.1) *
        (tupleCumulative z st.2 - st.2) / (st.1 + st.2)^2)
      ((exteriorTailMeasure L).restrict {st : ℝ × ℝ | st.2 ≤ T})) :
    (∑ i, finiteCenteredExteriorPotential z T (y i)) -
      (∑ i, finiteCenteredExteriorPotential z T (x i)) =
      (∫ s in Ioo 0 L, (tupleCumulative y s - tupleCumulative x s) *
        ((m : ℝ) - T) / (s + T)) +
      ∫ st in {st : ℝ × ℝ | st.2 ≤ T},
        (tupleCumulative y st.1 - tupleCumulative x st.1) *
          (tupleCumulative z st.2 - st.2) / (st.1 + st.2)^2 ∂exteriorTailMeasure L := by
  let S := fun s => tupleCumulative y s - tupleCumulative x s
  let F := fun st : ℝ × ℝ => S st.1 * (tupleCumulative z st.2 - st.2) /
    (st.1 + st.2)^2
  let B := fun s => S s * (((m : ℝ) - T) / (s + T))
  let H := fun s => ∫ t in (0 : ℝ)..T, F (s,t)
  have hFt : Integrable F ((volume.restrict (Ioo 0 L)).prod
      (volume.restrict (Ioc 0 T))) := by
    simpa only [exteriorTailMeasure_restrict_snd_le, F, S] using hTail
  have hHi : Integrable H (volume.restrict (Ioo 0 L)) := by
    simpa only [H, intervalIntegral.integral_of_le hT.le] using hFt.integral_prod_left
  have hBc : ContinuousOn (fun s : ℝ => (((m : ℝ) - T) / (s + T))) (Icc 0 L) :=
    continuousOn_const.div (continuous_id.add continuous_const).continuousOn
      (fun s hs => (add_pos_of_nonneg_of_pos hs.1 hT).ne')
  have hBi : IntervalIntegrable B volume 0 L := by
    have hb : IntervalIntegrable (fun s : ℝ => ((m : ℝ) - T) / (s + T)) volume 0 L :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hL.le] using hBc)
    have h := (intervalIntegrable_tupleCumulative_mul y hb).sub
      (intervalIntegrable_tupleCumulative_mul x hb)
    convert h using 1
    funext s
    dsimp [B, S]
    ring
  have hBi' : Integrable B (volume.restrict (Ioo 0 L)) := by
    exact hBi.1.mono_set Ioo_subset_Ioc_self
  have hIH : IntervalIntegrable H volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hHi
  obtain ⟨a, ha, haL, hxa, hya⟩ := exists_common_interior_cutoff hL x y hx hy
  have hZero (s : ℝ) (hs : s ≤ a) : S s = 0 := by
    dsimp [S]
    rw [tupleCumulative_zero_of_le' y (fun i => hs.trans (hya i).1),
      tupleCumulative_zero_of_le' x (fun i => hs.trans (hxa i).1), sub_self]
  have hAz : (∫ s in (0 : ℝ)..a, B s + H s) = 0 := by
    rw [intervalIntegral.integral_of_le ha.le]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [B, H, F, hZero s hs.2]
  have hFull : (∫ s in a..L, B s + H s) = ∫ s in Ioo 0 L, B s + H s := by
    have hi₁ : IntervalIntegrable (fun s => B s + H s) volume 0 a :=
      (hBi.add hIH).mono_set (by
        rw [uIcc_of_le ha.le, uIcc_of_le hL.le]
        exact Icc_subset_Icc_right haL)
    have hi₂ : IntervalIntegrable (fun s => B s + H s) volume a L :=
      (hBi.add hIH).mono_set (by
        rw [uIcc_of_le haL, uIcc_of_le hL.le]
        exact Icc_subset_Icc_left ha.le)
    have h := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    rw [hAz, zero_add, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo] at h
    exact h
  have hBH (s : ℝ) : B s + H s = S s *
      (((m : ℝ) - T) / (s + T) +
      ∫ t in (0 : ℝ)..T, (tupleCumulative z t - t) / (s + t)^2) := by
    dsimp [B, H, F]
    rw [show (fun t => S s * (tupleCumulative z t - t) / (s+t)^2) =
      (fun t => S s * ((tupleCumulative z t - t) / (s+t)^2)) from by funext t; ring,
      intervalIntegral.integral_const_mul]
    ring
  calc
    _ = ∫ s in a..L, B s + H s := by
      simp_rw [hBH]
      exact finiteCenteredExterior_sum_replacement z x y ha haL hT.le hz hxa hya
    _ = ∫ s in Ioo 0 L, B s + H s := hFull
    _ = (∫ s in Ioo 0 L, B s) + ∫ s in Ioo 0 L, H s := integral_add hBi' hHi
    _ = _ := by
      rw [show (∫ s in Ioo 0 L, H s) = ∫ st, F st ∂((exteriorTailMeasure L).restrict
        {st : ℝ × ℝ | st.2 ≤ T}) by
          rw [exteriorTailMeasure_restrict_snd_le, integral_prod _ hFt]
          simp only [H, intervalIntegral.integral_of_le hT.le]]
      congr 1
      apply integral_congr_ae
      filter_upwards with s
      dsimp [B, S]
      ring


private theorem real_count_ofTuple {n : ℕ} (x : Fin n → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ((Configuration.ofTuple x).count B : ℝ) = ∑ i, if x i ∈ B then (1 : ℝ) else 0 := by
  have h := congrArg ENNReal.toReal ((Configuration.ofTuple x).measure_eq_count hB hb)
  simp only [ENNReal.toReal_natCast] at h
  rw [← h]
  change ((∑ i, Measure.dirac (x i)) B).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply' _ hB, hi]

private theorem real_count_restrict {γ : Configuration} {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hb : Bornology.IsBounded B) (hBC : B ⊆ C) :
    ((γ.restrict C hC).count B : ℝ) = (γ.count B : ℝ) := by
  have h₁ := congrArg ENNReal.toReal ((γ.restrict C hC).measure_eq_count hB hb)
  have h₂ := congrArg ENNReal.toReal (γ.measure_eq_count hB hb)
  simp only [ENNReal.toReal_natCast] at h₁ h₂
  rw [← h₁, ← h₂]
  change (γ.measure.restrict C B).toReal = _
  rw [Measure.restrict_apply hB, inter_eq_left.mpr hBC]

private theorem ofTuple_point_ne_of_measure_singleton_zero {n : ℕ}
    (x : Fin n → ℝ) {u : ℝ} (h : (Configuration.ofTuple x).measure {u} = 0) :
    ∀ i, x i ≠ u := by
  intro i hi
  have hle : Measure.dirac (x i) {u} ≤ (Configuration.ofTuple x).measure {u} := by
    change _ ≤ (∑ j, Measure.dirac (x j)) {u}
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum_of_canonicallyOrdered (f := fun j : Fin n => Measure.dirac (x j) {u}) (Finset.mem_univ i)
  rw [hi, h] at hle
  simp at hle

/-- A fixed-count interior configuration with no endpoint atom admits a tuple
strictly inside the window; simplicity is not required. -/
theorem exists_interior_tuple_of_fibre {L : ℝ} (hL : 0 < L) {n : ℕ}
    {η : Configuration} (hη : η ∈ Configuration.fibre (box L) n)
    (h0 : η.measure {0} = 0) (hEnd : η.measure {L} = 0) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ Ioo 0 L) ∧ Configuration.ofTuple x = η := by
  obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre (measurableSet_box L) hη
  let u : Fin n → ℝ := fun i => x i
  have hu : Configuration.ofTuple u = η := hx
  have hn0 := ofTuple_point_ne_of_measure_singleton_zero u (by rw [hu]; exact h0)
  have hnL := ofTuple_point_ne_of_measure_singleton_zero u (by rw [hu]; exact hEnd)
  refine ⟨u, fun i => ?_, hu⟩
  have hmem : u i ∈ Icc 0 L := by simpa only [box_of_pos hL] using (x i).property
  exact ⟨lt_of_le_of_ne hmem.1 (hn0 i).symm, lt_of_le_of_ne hmem.2 (hnL i)⟩

private theorem integral_boundary_background (side : BoundarySide) {L T u : ℝ}
    (hT : 0 ≤ T) (hu : u ∈ Icc 0 L) :
    (∫ v in finiteBoundaryExteriorSet side L T, -Real.log |u-v|) =
      ∫ t in (0 : ℝ)..T, -Real.log (boundaryInteriorCoordinate side L u + t) := by
  cases side
  · change (∫ v in Icc (-T) 0, -Real.log |u-v|) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ 0)]
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun v => -Real.log |u-v|)
    simp only [neg_zero] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [boundaryInteriorCoordinate, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg hu.1 ht.1)]
  · change (∫ v in Icc L (L+T), -Real.log |u-v|) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : L ≤ L+T)]
    have hc := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := T)
      (fun v => -Real.log |u-v|) L
    simp only [add_zero] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have he : |u - (L+t)| = L-u+t := by
      rw [abs_of_nonpos (by linarith [hu.2, ht.1] : u-(L+t) ≤ 0)]
      ring
    simp only [boundaryInteriorCoordinate, he]

/-- The physical exterior potential becomes the finite one-sided tuple potential
in the endpoint distance coordinate, for either orientation. -/
theorem finiteBoundaryCenteredPotential_eq_tuple {m : ℕ}
    (side : BoundarySide) {L T : ℝ} (hT : 0 ≤ T) (γ : Configuration)
    (v : Fin m → ℝ) (hv : ∀ i, v i ∈ finiteBoundaryExteriorSet side L T)
    (hrep : Configuration.ofTuple v = γ.restrict (finiteBoundaryExteriorSet side L T)
      (measurableSet_finiteBoundaryExteriorSet side L T)) {u : ℝ} (hu : u ∈ Icc 0 L) :
    finiteBoundaryCenteredPotential side L T γ u =
      finiteCenteredExteriorPotential (fun i => boundaryExteriorCoordinate side L (v i)) T
        (boundaryInteriorCoordinate side L u) := by
  unfold finiteBoundaryCenteredPotential finiteCenteredExteriorPotential
  rw [integral_boundary_background side hT hu]
  have hμ := congrArg Configuration.measure hrep
  change (Configuration.ofTuple v).measure = γ.measure.restrict (finiteBoundaryExteriorSet side L T) at hμ
  rw [← hμ, Configuration.integral_ofTuple]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  congr 1
  apply boundary_coordinates_distance side hu
  right
  cases side <;> simp only [finiteBoundaryExteriorSet, mem_Icc] at hv ⊢
  · exact (hv i).2
  · exact (hv i).1


private theorem real_count_ofTuple_eq_cumulative {n : ℕ} (u w : Fin n → ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {s : ℝ}
    (h : ∀ i, u i ∈ B ↔ w i < s) :
    ((Configuration.ofTuple u).count B : ℝ) = tupleCumulative w s := by
  rw [real_count_ofTuple u hB hb]
  unfold tupleCumulative
  apply Finset.sum_congr rfl
  intro i _
  simp only [h i, indicator_apply, mem_Ioi]

private theorem ae_avoid_tuple {n : ℕ} (u : Fin n → ℝ) :
    ∀ᵐ s : ℝ, ∀ i, u i ≠ s := by
  apply ae_all_iff.mpr
  intro i
  simp [ae_iff]

/-- Actual boundary interior counts agree almost everywhere with the strict
cumulative counts of any two coordinate-oriented tuple representatives. -/
theorem boundaryInteriorDiscrepancy_eq_tuple_ae {n : ℕ}
    (side : BoundarySide) {L : ℝ} (hL : 0 < L) (γ Y : Configuration)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Ioo 0 L) (hy : ∀ i, y i ∈ Ioo 0 L)
    (hrepX : Configuration.ofTuple x = γ.restrict (box L) (measurableSet_box L))
    (hrepY : Configuration.ofTuple y = Y) :
    (fun s => boundaryInteriorDiscrepancy side L ((γ,Y),s)) =ᵐ[volume.restrict (Ioo 0 L)]
      (fun s => tupleCumulative (fun i => boundaryInteriorCoordinate side L (y i)) s -
        tupleCumulative (fun i => boundaryInteriorCoordinate side L (x i)) s) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (ae_avoid_tuple (fun i => boundaryInteriorCoordinate side L (x i))),
    ae_restrict_of_ae (ae_avoid_tuple (fun i => boundaryInteriorCoordinate side L (y i)))] with s hs hnx hny
  have hCount (u : Fin n → ℝ) (hu : ∀ i, u i ∈ Ioo 0 L)
      (hne : ∀ i, boundaryInteriorCoordinate side L (u i) ≠ s) :
      (match side with
      | .left => ((Configuration.ofTuple u).count (Icc 0 s) : ℝ)
      | .right => ((Configuration.ofTuple u).count (Icc (L-s) L) : ℝ)) =
        tupleCumulative (fun i => boundaryInteriorCoordinate side L (u i)) s := by
    cases side
    · apply real_count_ofTuple_eq_cumulative u _ measurableSet_Icc (Metric.isBounded_Icc _ _)
      intro i
      simp only [mem_Icc, boundaryInteriorCoordinate] at *
      constructor
      · intro hi
        exact lt_of_le_of_ne hi.2 (hne i)
      · intro hi
        exact ⟨(hu i).1.le, hi.le⟩
    · apply real_count_ofTuple_eq_cumulative u _ measurableSet_Icc (Metric.isBounded_Icc _ _)
      intro i
      simp only [mem_Icc, boundaryInteriorCoordinate] at *
      constructor
      · intro hi
        have hle : L-u i ≤ s := by linarith [hi.1]
        exact lt_of_le_of_ne hle (hne i)
      · intro hi
        exact ⟨by linarith, (hu i).2.le⟩
  cases side
  · change (Y.count (Icc 0 s) : ℝ) - (γ.count (Icc 0 s) : ℝ) = _
    rw [← real_count_restrict (γ := γ) measurableSet_Icc (measurableSet_box L) (Metric.isBounded_Icc _ _)
      (by rw [box_of_pos hL]; exact Icc_subset_Icc_right hs.2.le), ← hrepX, ← hrepY]
    simpa only using congrArg₂ (fun a b : ℝ => a-b) (hCount y hy hny) (hCount x hx hnx)
  · change (Y.count (Icc (L-s) L) : ℝ) - (γ.count (Icc (L-s) L) : ℝ) = _
    rw [← real_count_restrict (γ := γ) measurableSet_Icc (measurableSet_box L) (Metric.isBounded_Icc _ _)
      (by rw [box_of_pos hL]; exact Icc_subset_Icc_left (by linarith [hs.2] : 0 ≤ L-s)), ← hrepX, ← hrepY]
    simpa only using congrArg₂ (fun a b : ℝ => a-b) (hCount y hy hny) (hCount x hx hnx)

/-- Finite exterior counts in the outward coordinate, away from its finitely
many jump locations. -/
theorem boundaryExteriorDiscrepancy_eq_tuple_ae {m : ℕ}
    (side : BoundarySide) {L T : ℝ} (γ Y : Configuration)
    (v : Fin m → ℝ) (hv : ∀ i, v i ∈ finiteBoundaryExteriorSet side L T)
    (hrep : Configuration.ofTuple v = γ.restrict (finiteBoundaryExteriorSet side L T)
      (measurableSet_finiteBoundaryExteriorSet side L T)) :
    (fun t => boundaryExteriorDiscrepancy side L ((γ,Y),t)) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => tupleCumulative (fun i => boundaryExteriorCoordinate side L (v i)) t - t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_avoid_tuple (fun i => boundaryExteriorCoordinate side L (v i)))] with t ht hne
  cases side
  · change (γ.count (Icc (-t) 0) : ℝ) - t = _
    rw [← real_count_restrict (γ := γ) measurableSet_Icc (measurableSet_finiteBoundaryExteriorSet .left L T)
      (Metric.isBounded_Icc _ _) (by
        change Icc (-t) 0 ⊆ Icc (-T) 0
        exact Icc_subset_Icc_left (by linarith [ht.2])), ← hrep]
    congr 1
    apply real_count_ofTuple_eq_cumulative v _ measurableSet_Icc (Metric.isBounded_Icc _ _)
    intro i
    simp only [finiteBoundaryExteriorSet, mem_Icc, boundaryExteriorCoordinate] at hv hne ⊢
    constructor
    · intro hi
      exact lt_of_le_of_ne (by linarith [hi.1] : -v i ≤ t) (hne i)
    · intro hi
      exact ⟨by linarith, (hv i).2⟩
  · change (γ.count (Icc L (L+t)) : ℝ) - t = _
    rw [← real_count_restrict (γ := γ) measurableSet_Icc (measurableSet_finiteBoundaryExteriorSet .right L T)
      (Metric.isBounded_Icc _ _) (by
        change Icc L (L+t) ⊆ Icc L (L+T)
        exact Icc_subset_Icc_right (by linarith [ht.2])), ← hrep]
    congr 1
    apply real_count_ofTuple_eq_cumulative v _ measurableSet_Icc (Metric.isBounded_Icc _ _)
    intro i
    simp only [finiteBoundaryExteriorSet, mem_Icc, boundaryExteriorCoordinate] at hv hne ⊢
    constructor
    · intro hi
      exact lt_of_le_of_ne (by linarith [hi.2] : v i-L ≤ t) (hne i)
    · intro hi
      exact ⟨(hv i).1, by linarith⟩

theorem boundaryExteriorDiscrepancy_cutoff_eq {m : ℕ}
    (side : BoundarySide) {L T : ℝ} (γ Y : Configuration)
    (v : Fin m → ℝ) (hv : ∀ i, v i ∈ finiteBoundaryExteriorSet side L T)
    (hrep : Configuration.ofTuple v = γ.restrict (finiteBoundaryExteriorSet side L T)
      (measurableSet_finiteBoundaryExteriorSet side L T)) :
    boundaryExteriorDiscrepancy side L ((γ,Y),T) = (m : ℝ) - T := by
  have hr := real_count_restrict (γ := γ) (measurableSet_finiteBoundaryExteriorSet side L T)
    (measurableSet_finiteBoundaryExteriorSet side L T)
    (show Bornology.IsBounded (finiteBoundaryExteriorSet side L T) by
      cases side <;> exact Metric.isBounded_Icc _ _) (Subset.refl _)
  rw [← hrep, real_count_ofTuple v (measurableSet_finiteBoundaryExteriorSet side L T)
    (show Bornology.IsBounded (finiteBoundaryExteriorSet side L T) by
      cases side <;> exact Metric.isBounded_Icc _ _)] at hr
  simp only [hv, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hr
  have h := congrArg (fun a : ℝ => a-T) hr.symm
  cases side <;> simpa only [boundaryExteriorDiscrepancy, finiteBoundaryExteriorSet] using h


/-- The centered interaction is independent of the tuple labelling. -/
theorem finiteBoundaryCenteredInteraction_eq_tuple {m n : ℕ}
    (side : BoundarySide) {L T : ℝ} (hT : 0 ≤ T) (γ η : Configuration)
    (v : Fin m → ℝ) (u : Fin n → ℝ)
    (hv : ∀ i, v i ∈ finiteBoundaryExteriorSet side L T)
    (hu : ∀ i, u i ∈ Icc 0 L)
    (hrepV : Configuration.ofTuple v = γ.restrict (finiteBoundaryExteriorSet side L T)
      (measurableSet_finiteBoundaryExteriorSet side L T))
    (hrepU : Configuration.ofTuple u = η) :
    finiteBoundaryCenteredInteraction side L T γ η =
      ∑ i, finiteCenteredExteriorPotential
        (fun j => boundaryExteriorCoordinate side L (v j)) T
        (boundaryInteriorCoordinate side L (u i)) := by
  unfold finiteBoundaryCenteredInteraction
  rw [← hrepU, Configuration.integral_ofTuple]
  exact Finset.sum_congr rfl (fun i _ =>
    finiteBoundaryCenteredPotential_eq_tuple side hT γ v hv hrepV (hu i))

/-- The finite-cutoff one-side Stieltjes identity for the actual original and
replacement configurations. The tail integrability hypothesis is exactly the
one obtained almost surely from `boundarySideTail_integrable`. Neither
simplicity nor an atom-free exterior cutoff is needed. -/
theorem finiteBoundaryCenteredInteraction_sub_eq_endpoint_add_tail
    (side : BoundarySide) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (γ Y : Configuration)
    (hY : Y ∈ Configuration.fibre (box L) (γ.count (box L)))
    (hγ0 : γ.measure {0} = 0) (hγL : γ.measure {L} = 0)
    (hY0 : Y.measure {0} = 0) (hYL : Y.measure {L} = 0)
    (hTail : Integrable (fun st : ℝ × ℝ =>
      exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
        (boundaryExteriorDiscrepancy side L) ((γ,Y),st)) (exteriorTailMeasure L)) :
    finiteBoundaryCenteredInteraction side L T γ Y -
      finiteBoundaryCenteredInteraction side L T γ
        (γ.restrict (box L) (measurableSet_box L)) =
      finiteBoundaryEndpoint side L T (γ,Y) + finiteBoundarySideTail side L T (γ,Y) := by
  let X := γ.restrict (box L) (measurableSet_box L)
  have hX : X ∈ Configuration.fibre (box L) (γ.count (box L)) :=
    γ.restrict_fibre (measurableSet_box L) (isCompact_box L).isBounded
  have hX0 : X.measure {0} = 0 := le_antisymm
    ((Measure.restrict_le_self (μ := γ.measure) (s := box L) {0}).trans_eq hγ0) bot_le
  have hXL : X.measure {L} = 0 := le_antisymm
    ((Measure.restrict_le_self (μ := γ.measure) (s := box L) {L}).trans_eq hγL) bot_le
  obtain ⟨x, hx, hrepX⟩ := exists_interior_tuple_of_fibre hL hX hX0 hXL
  obtain ⟨y, hy, hrepY⟩ := exists_interior_tuple_of_fibre hL hY hY0 hYL
  let E := finiteBoundaryExteriorSet side L T
  have hEb : Bornology.IsBounded E := by cases side <;> exact Metric.isBounded_Icc _ _
  obtain ⟨v₀, hrepV₀⟩ := Configuration.exists_tuple_of_mem_fibre
    (measurableSet_finiteBoundaryExteriorSet side L T)
    (γ.restrict_fibre (measurableSet_finiteBoundaryExteriorSet side L T) hEb)
  let v : Fin (γ.count E) → ℝ := fun i => v₀ i
  have hv (i) : v i ∈ E := (v₀ i).property
  have hrepV : Configuration.ofTuple v = γ.restrict E
      (measurableSet_finiteBoundaryExteriorSet side L T) := hrepV₀
  let z := fun i => boundaryExteriorCoordinate side L (v i)
  let xo := fun i => boundaryInteriorCoordinate side L (x i)
  let yo := fun i => boundaryInteriorCoordinate side L (y i)
  have hz : ∀ i, z i ∈ Icc 0 T := fun i => boundaryExteriorCoordinate_mem side (hv i)
  have hxo : ∀ i, xo i ∈ Ioo 0 L := fun i => boundaryInteriorCoordinate_mem side (hx i)
  have hyo : ∀ i, yo i ∈ Ioo 0 L := fun i => boundaryInteriorCoordinate_mem side (hy i)
  have hS := boundaryInteriorDiscrepancy_eq_tuple_ae side hL γ Y x y hx hy hrepX hrepY
  have hD := boundaryExteriorDiscrepancy_eq_tuple_ae side γ Y v hv hrepV
  have hDT := boundaryExteriorDiscrepancy_cutoff_eq side γ Y v hv hrepV
  let F := fun st : ℝ × ℝ => exteriorDiscrepancyIntegrand
    (boundaryInteriorDiscrepancy side L) (boundaryExteriorDiscrepancy side L) ((γ,Y),st)
  let G := fun st : ℝ × ℝ => (tupleCumulative yo st.1 - tupleCumulative xo st.1) *
    (tupleCumulative z st.2 - st.2) / (st.1 + st.2)^2
  have hFG : F =ᵐ[(exteriorTailMeasure L).restrict {st : ℝ × ℝ | st.2 ≤ T}] G := by
    rw [exteriorTailMeasure_restrict_snd_le]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,
      Measure.quasiMeasurePreserving_snd.ae hD] with st hs hd
    dsimp [F, G, exteriorDiscrepancyIntegrand, yo, xo, z]
    rw [hs, hd]
  have hGi : Integrable G ((exteriorTailMeasure L).restrict {st : ℝ × ℝ | st.2 ≤ T}) :=
    hTail.integrableOn.congr hFG
  have hId := finiteCenteredExterior_sum_replacement_full z xo yo hL hT hz hxo hyo hGi
  rw [finiteBoundaryCenteredInteraction_eq_tuple side hT.le γ Y v y hv
      (fun i => Ioo_subset_Icc_self (hy i)) hrepV hrepY,
    finiteBoundaryCenteredInteraction_eq_tuple side hT.le γ X v x hv
      (fun i => Ioo_subset_Icc_self (hx i)) hrepV hrepX]
  calc
    _ = (∫ s in Ioo 0 L, (tupleCumulative yo s - tupleCumulative xo s) *
        ((γ.count E : ℝ) - T) / (s+T)) +
        ∫ st in {st : ℝ × ℝ | st.2 ≤ T}, G st ∂exteriorTailMeasure L := hId
    _ = finiteBoundaryEndpoint side L T (γ,Y) + finiteBoundarySideTail side L T (γ,Y) := by
      congr 1
      · unfold finiteBoundaryEndpoint
        apply integral_congr_ae
        filter_upwards [hS] with s hs
        dsimp [yo, xo] at *
        rw [hs, hDT]
      · exact (integral_congr_ae hFG).symm

end
end SineBetaDLR
end
