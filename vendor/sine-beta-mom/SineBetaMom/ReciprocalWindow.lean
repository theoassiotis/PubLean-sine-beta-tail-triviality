module

public import SineBetaMom.DiracSpectralMeasurableCounts
import SineBetaMom.SecularProductStability
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

open Filter Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- On a reciprocal spectral list, the zero slots are padding and make
no contribution to a test sum. -/
noncomputable def reciprocalSlotTest (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else f x⁻¹

theorem reciprocalSlotTest_eq_zero_of_abs_lt {f : ℝ → ℝ} {R x : ℝ}
    (hR : 0 < R) (hf : Function.support f ⊆ Icc (-R) R) (hx : |x| < R⁻¹) :
    reciprocalSlotTest f x = 0 := by
  by_cases h0 : x = 0
  · simp [reciprocalSlotTest, h0]
  rw [reciprocalSlotTest, ite_eq_right h0]
  have hA : R < |x⁻¹| := by
    rw [abs_inv, ← inv_inv R]
    exact (inv_lt_inv₀ (inv_pos.mpr hR) (abs_pos.mpr h0)).mpr hx
  by_contra hF
  exact hA.not_ge (abs_le.mpr (hf hF))

/-- Compact support makes the padded reciprocal test continuous at zero
as well as on the nonzero slots. -/
theorem continuous_reciprocalSlotTest {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : 0 < R) (hSupp : Function.support f ⊆ Icc (-R) R) :
    Continuous (reciprocalSlotTest f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h0 : x = 0
  · subst x
    apply (continuousAt_const (y := (0 : ℝ))).congr
    have hN : ∀ᶠ y : ℝ in 𝓝 0, |y| < R⁻¹ := by
      filter_upwards [ball_mem_nhds (0 : ℝ) (inv_pos.mpr hR)] with y hy
      simpa only [mem_ball, Real.dist_eq, sub_zero] using hy
    exact hN.mono fun y hy => (reciprocalSlotTest_eq_zero_of_abs_lt hR hSupp hy).symm
  · apply ((hf.continuousAt (x := x⁻¹)).comp (continuousAt_inv₀ h0)).congr
    filter_upwards [eventually_ne_nhds h0] with y hy
    exact (ite_eq_right hy).symm

/-- Square summability leaves only finitely many slots above a fixed
positive absolute-value threshold. -/
theorem finite_abs_reciprocalSlots_ge {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ |r i|}.Finite := by
  have hF : {i | ¬ (r i)^2 < ε^2}.Finite :=
    eventually_cofinite.1 (hr.tendsto_cofinite_zero (gt_mem_nhds (sq_pos_of_pos hε)))
  exact hF.subset fun i hi => fun h => (abs_lt_of_sq_lt_sq h hε.le).not_ge hi

/-- Squared ℓ² convergence implies a uniform bound on coordinate errors. -/
theorem eventually_abs_reciprocalSlots_sub_lt {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ i, |r a i - s i| < ε := by
  filter_upwards [h (Iio_mem_nhds (sq_pos_of_pos hε))] with a ha i
  have hSum := summable_sq_sub_of_summable_sq (hr a) hs
  exact abs_lt_of_sq_lt_sq ((hSum.le_tsum i fun _ _ => sq_nonneg _).trans_lt ha) hε.le

/-- Each reciprocal coordinate converges, including zero-padded slots. -/
theorem tendsto_reciprocalSlot_of_sq_distance {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0)) (i : ι) :
    Tendsto (fun a => r a i) l (𝓝 (s i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (eventually_abs_reciprocalSlots_sub_lt hr hs h hε).mono fun a ha => by
    simpa only [Real.dist_eq] using ha i

/-- A continuous compactly supported test on real spectral points gives a
finitely supported sum on each square-summable reciprocal list. -/
theorem finiteSupport_reciprocalSlotTest {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hSupp : Function.support f ⊆ Icc (-R) R) :
    (Function.support (fun i => reciprocalSlotTest f (r i))).Finite :=
  (finite_abs_reciprocalSlots_ge hr (inv_pos.mpr hR)).subset fun _ hi =>
    le_of_not_gt fun h => hi (reciprocalSlotTest_eq_zero_of_abs_lt hR hSupp h)

/-- For a compactly supported test, squared ℓ² convergence of reciprocal
lists implies convergence of the spectral test sums. The zero padding can
be different in every list. -/
theorem tendsto_reciprocalSlotTest_sum_of_sq_distance {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R)
    (hSupp : Function.support f ⊆ Icc (-R) R) :
    Tendsto (fun a => ∑' i, reciprocalSlotTest f (r a i)) l
      (𝓝 (∑' i, reciprocalSlotTest f (s i))) := by
  classical
  let ε := R⁻¹ / 2
  have hε : 0 < ε := half_pos (inv_pos.mpr hR)
  let S := {i | ε ≤ |s i|}
  let F := (finite_abs_reciprocalSlots_ge hs hε).toFinset
  have hfC := continuous_reciprocalSlotTest hf hR hSupp
  have hFs : (∑' i, reciprocalSlotTest f (s i)) = ∑ i ∈ F, reciprocalSlotTest f (s i) := by
    apply tsum_eq_sum
    intro i hi
    have hi' : i ∉ S := by simpa only [F, Set.Finite.mem_toFinset] using hi
    exact reciprocalSlotTest_eq_zero_of_abs_lt hR hSupp
      ((lt_of_not_ge hi').trans (half_lt_self (inv_pos.mpr hR)))
  rw [hFs]
  have hT := tendsto_finsetSum F (fun i _ =>
    (hfC.tendsto (s i)).comp (tendsto_reciprocalSlot_of_sq_distance hr hs h i))
  refine hT.congr' ?_
  filter_upwards [eventually_abs_reciprocalSlots_sub_lt hr hs h hε] with a ha
  symm
  apply tsum_eq_sum
  intro i hi
  have hi' : i ∉ S := by simpa only [F, Set.Finite.mem_toFinset] using hi
  have hsi : |s i| < ε := lt_of_not_ge hi'
  apply reciprocalSlotTest_eq_zero_of_abs_lt hR hSupp
  calc
    |r a i| = |(r a i - s i) + s i| := by rw [sub_add_cancel]
    _ ≤ |r a i - s i| + |s i| := abs_add_le ..
    _ < R⁻¹ := (add_lt_add (ha i) hsi).trans_eq (by dsimp [ε]; ring)

/-- The ℓ² test-sum convergence in compactly supported continuous form. -/
theorem tendsto_compact_reciprocalSlotTest_sum {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun a => ∑' i, reciprocalSlotTest f (r a i)) l
      (𝓝 (∑' i, reciprocalSlotTest f (s i))) := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hc.isBounded
  let R := max 1 D
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  apply tendsto_reciprocalSlotTest_sum_of_sq_distance hr hs h hf hR
  intro x hx
  have hX := hD (subset_tsupport f hx)
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hX
  exact abs_le.mp (hX.trans (le_max_right _ _))

/-- The nonzero reciprocal slots whose inverse is in the open window. -/
def reciprocalWindowIndices {ι : Type*} (r : ι → ℝ) (R : ℝ) : Set ι :=
  {i | r i ≠ 0 ∧ (r i)⁻¹ ∈ Ioo (-R) R}

theorem mem_reciprocalWindowIndices_iff {ι : Type*} {r : ι → ℝ} {R : ℝ} (hR : 0 < R) {i : ι} :
    i ∈ reciprocalWindowIndices r R ↔ R⁻¹ < |r i| := by
  constructor
  · rintro ⟨hi, h⟩
    have hAbs := abs_lt.mpr h
    rw [abs_inv, ← inv_inv R] at hAbs
    exact (inv_lt_inv₀ (abs_pos.mpr hi) (inv_pos.mpr hR)).mp hAbs
  · intro hi
    have hi0 : r i ≠ 0 := abs_pos.mp ((inv_pos.mpr hR).trans hi)
    refine ⟨hi0, abs_lt.mp ?_⟩
    rw [abs_inv, ← inv_inv R]
    exact (inv_lt_inv₀ (abs_pos.mpr hi0) (inv_pos.mpr hR)).mpr hi

theorem finite_reciprocalWindowIndices {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) {R : ℝ} (hR : 0 < R) :
    (reciprocalWindowIndices r R).Finite :=
  (finite_abs_reciprocalSlots_ge hr (inv_pos.mpr hR)).subset fun _ h =>
    ((mem_reciprocalWindowIndices_iff hR).mp h).le

theorem image_reciprocalWindowIndices {ι : Type*} (r : ι → ℝ) (R : ℝ) :
    (fun i => (r i)⁻¹) '' reciprocalWindowIndices r R =
      reciprocalSpectralPoints r ∩ Ioo (-R) R := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
  · rintro ⟨⟨i, hi, rfl⟩, hw⟩
    exact ⟨i, ⟨hi, hw⟩, rfl⟩

private theorem abs_reciprocalSlot_ne_windowThreshold {ι : Type*} {s : ι → ℝ} {R : ℝ}
    (hR : 0 < R) (hL : -R ∉ reciprocalSpectralPoints s) (hU : R ∉ reciprocalSpectralPoints s) (i : ι) :
    |s i| ≠ R⁻¹ := by
  intro hi
  have hP : 0 < |s i| := hi.symm ▸ inv_pos.mpr hR
  have hi0 : s i ≠ 0 := abs_pos.mp hP
  have hAbs : |(s i)⁻¹| = R := by rw [abs_inv, hi, inv_inv]
  rcases (abs_eq hR.le).mp hAbs with h | h
  · exact hU ⟨i, hi0, h⟩
  · exact hL ⟨i, hi0, h⟩

/-- The same finite slot set indexes all sufficiently late reciprocal spectra
inside an open window whose endpoints miss the limit spectrum. -/
theorem eventually_reciprocalWindowIndices_eq {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hL : -R ∉ reciprocalSpectralPoints s) (hU : R ∉ reciprocalSpectralPoints s) :
    ∀ᶠ a in l, reciprocalWindowIndices (r a) R = reciprocalWindowIndices s R := by
  let ε := R⁻¹ / 2
  have hε : 0 < ε := half_pos (inv_pos.mpr hR)
  let F := {i | ε ≤ |s i|}
  have hF : F.Finite := finite_abs_reciprocalSlots_ge hs hε
  have hHead : ∀ᶠ a in l, ∀ i ∈ F, (R⁻¹ < |r a i| ↔ R⁻¹ < |s i|) :=
    (eventually_all_finite hF).mpr fun i _ => by
      have hCoord := (tendsto_reciprocalSlot_of_sq_distance hr hs h i).abs
      by_cases hi : R⁻¹ < |s i|
      · exact (hCoord.eventually (Ioi_mem_nhds hi)).mono fun _ ha => iff_of_true ha hi
      · have hi' : |s i| < R⁻¹ :=
          lt_of_le_of_ne (le_of_not_gt hi) (abs_reciprocalSlot_ne_windowThreshold hR hL hU i)
        exact (hCoord.eventually (Iio_mem_nhds hi')).mono fun _ ha => iff_of_false ha.not_gt hi
  filter_upwards [hHead, eventually_abs_reciprocalSlots_sub_lt hr hs h hε] with a hA hBound
  ext i
  rw [mem_reciprocalWindowIndices_iff hR, mem_reciprocalWindowIndices_iff hR]
  by_cases hi : i ∈ F
  · exact hA i hi
  have hi' : |s i| < ε := lt_of_not_ge hi
  have ha : |r a i| < R⁻¹ := by
    calc
      _ = |(r a i - s i) + s i| := by rw [sub_add_cancel]
      _ ≤ |r a i - s i| + |s i| := abs_add_le ..
      _ < R⁻¹ := (add_lt_add (hBound i) hi').trans_eq (by dsimp [ε]; ring)
  exact iff_of_false ha.not_gt ((hi'.trans (half_lt_self (inv_pos.mpr hR))).not_gt)

/-- A simple nonzero reciprocal list indexes its real spectral point set
without multiplicity. -/
noncomputable def reciprocalNonzeroSlotEquiv {ι : Type*} (r : ι → ℝ)
    (hSimple : Set.InjOn r {i | r i ≠ 0}) :
    {i // r i ≠ 0} ≃ reciprocalSpectralPoints r :=
  Equiv.ofBijective (fun i => ⟨(r i)⁻¹, ⟨i, i.2, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (hSimple i.2 j.2 (inv_injective (congrArg Subtype.val h)))
    · rintro ⟨x, ⟨i, hi, rfl⟩⟩
      exact ⟨⟨i, hi⟩, rfl⟩)

theorem tsum_reciprocalSlotTest_eq_tsum_points {ι : Type*} (r : ι → ℝ) (f : ℝ → ℝ)
    (hSimple : Set.InjOn r {i | r i ≠ 0}) :
    (∑' i, reciprocalSlotTest f (r i)) = ∑' x : reciprocalSpectralPoints r, f (x : ℝ) := by
  calc
    _ = ∑' i, ({i | r i ≠ 0} : Set ι).indicator (fun i => f (r i)⁻¹) i := by
      apply tsum_congr
      intro i
      by_cases h : r i = 0 <;> simp [reciprocalSlotTest, h]
    _ = ∑' i : ({i | r i ≠ 0} : Set ι), f (r i)⁻¹ := (tsum_subtype _ _).symm
    _ = _ := (reciprocalNonzeroSlotEquiv r hSimple).tsum_eq (fun x : reciprocalSpectralPoints r => f x)

/-- Convergence of test sums over actual simple spectral point sets. -/
theorem tendsto_compact_reciprocalSpectralPointTest_sum {α ι : Type*} {l : Filter α}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    (hrSimple : ∀ᶠ a in l, Set.InjOn (r a) {i | r a i ≠ 0})
    (hsSimple : Set.InjOn s {i | s i ≠ 0})
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun a => ∑' x : reciprocalSpectralPoints (r a), f (x : ℝ)) l
      (𝓝 (∑' x : reciprocalSpectralPoints s, f (x : ℝ))) := by
  rw [← tsum_reciprocalSlotTest_eq_tsum_points s f hsSimple]
  exact (tendsto_compact_reciprocalSlotTest_sum hr hs h hf hc).congr'
    (hrSimple.mono fun a ha => tsum_reciprocalSlotTest_eq_tsum_points (r a) f ha)

end SineBetaMom

end
