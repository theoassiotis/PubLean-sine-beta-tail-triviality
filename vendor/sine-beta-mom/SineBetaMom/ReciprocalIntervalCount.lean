module

public import SineBetaMom.ReciprocalWindowMatching

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Fixed half-open interval membership stabilizes slot by slot, and
square summability makes the relevant slot set uniformly finite. -/
theorem eventually_reciprocalIntervalIndices_eq {ι : Type*}
    {r : ℕ → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ N, Summable (fun i => (r N i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun N => ∑' i, (r N i-s i)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : a ∉ reciprocalSpectralPoints s) (hb : b ∉ reciprocalSpectralPoints s) :
    ∀ᶠ N : ℕ in atTop,
      {i | r N i ≠ 0 ∧ (r N i)⁻¹ ∈ Ioc a b}={i | s i ≠ 0 ∧ (s i)⁻¹ ∈ Ioc a b} := by
  let R := max |a| |b|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hInterval : Ioc a b ⊆ Icc (-R) R := by
    intro x hx
    have hA : |a| ≤ R := (le_max_left _ _).trans (by dsimp [R]; linarith)
    have hB : |b| ≤ R := (le_max_right _ _).trans (by dsimp [R]; linarith)
    exact ⟨(neg_le_of_abs_le hA).trans hx.1.le,hx.2.trans (le_of_abs_le hB)⟩
  let ε := R⁻¹/2
  have hε : 0 < ε := half_pos (inv_pos.mpr hR)
  let F := {i | ε ≤ |s i|}
  have hF : F.Finite := finite_abs_reciprocalSlots_ge hs hε
  have hNoMem (x : ℝ) (hx : |x| < R⁻¹) : ¬ (x ≠ 0 ∧ x⁻¹ ∈ Ioc a b) := by
    rintro ⟨hx0,hxi⟩
    have hInv : R < |x⁻¹| := by
      rw [abs_inv,← inv_inv R]
      exact (inv_lt_inv₀ (inv_pos.mpr hR) (abs_pos.mpr hx0)).mpr hx
    exact hInv.not_ge (abs_le.mpr (hInterval hxi))
  have hHead : ∀ᶠ N : ℕ in atTop, ∀ i ∈ F,
      (r N i ≠ 0 ∧ (r N i)⁻¹ ∈ Ioc a b) ↔ (s i ≠ 0 ∧ (s i)⁻¹ ∈ Ioc a b) := by
    apply (eventually_all_finite hF).mpr
    intro i hi
    have hsi : s i ≠ 0 := abs_pos.mp (hε.trans_le hi)
    have hInv := (tendsto_reciprocalSlot_of_sq_distance hr hs h i).inv₀ hsi
    have ha' : (s i)⁻¹ ≠ a := fun he => ha ⟨i,hsi,he⟩
    have hb' : (s i)⁻¹ ≠ b := fun he => hb ⟨i,hsi,he⟩
    have hNZ : ∀ᶠ N : ℕ in atTop, r N i ≠ 0 :=
      (tendsto_reciprocalSlot_of_sq_distance hr hs h i).eventually_ne hsi
    have hLower : ∀ᶠ N : ℕ in atTop, a < (r N i)⁻¹ ↔ a < (s i)⁻¹ := by
      rcases lt_or_gt_of_ne ha' with hi | hi
      · exact (hInv.eventually_lt_const hi).mono fun _ hN => iff_of_false hN.not_gt hi.not_gt
      · exact (hInv.eventually_const_lt hi).mono fun _ hN => iff_of_true hN hi
    have hUpper : ∀ᶠ N : ℕ in atTop, (r N i)⁻¹ ≤ b ↔ (s i)⁻¹ ≤ b := by
      rcases lt_or_gt_of_ne hb' with hi | hi
      · exact (hInv.eventually_lt_const hi).mono fun _ hN => iff_of_true hN.le hi.le
      · exact (hInv.eventually_const_lt hi).mono fun _ hN => iff_of_false hN.not_ge hi.not_ge
    filter_upwards [hNZ,hLower,hUpper] with N hN hL hU
    exact ⟨fun hx => ⟨hsi,hL.mp hx.2.1,hU.mp hx.2.2⟩,
      fun hx => ⟨hN,hL.mpr hx.2.1,hU.mpr hx.2.2⟩⟩
  filter_upwards [hHead,eventually_abs_reciprocalSlots_sub_lt hr hs h hε] with N hN hBound
  ext i
  by_cases hi : i ∈ F
  · exact hN i hi
  have hsi : |s i| < ε := lt_of_not_ge hi
  have hri : |r N i| < R⁻¹ := by
    calc
      _ = |(r N i-s i)+s i| := by rw [sub_add_cancel]
      _ ≤ |r N i-s i|+|s i| := abs_add_le _ _
      _ < R⁻¹ := (add_lt_add (hBound i) hsi).trans_eq (by dsimp [ε]; ring)
  exact iff_of_false (hNoMem _ hri) (hNoMem _ (hsi.trans (half_lt_self (inv_pos.mpr hR))))

private theorem image_reciprocalIntervalIndices {ι : Type*} (r : ι → ℝ) (a b : ℝ) :
    (fun i => (r i)⁻¹) '' {i | r i ≠ 0 ∧ (r i)⁻¹ ∈ Ioc a b}=
      reciprocalSpectralPoints r ∩ Ioc a b := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi.1,rfl⟩,hi.2⟩
  · rintro ⟨⟨i,hi,rfl⟩,hx⟩
    exact ⟨i,⟨hi,hx⟩,rfl⟩

/-- In the raw chart x=N theta, every fixed half-open interval whose
endpoints miss the limiting reciprocal spectrum has eventually equal
finite and limiting point counts. Empty intervals require no exception. -/
theorem eventually_reciprocalSpectra_intervalCount_eq {ι : Type*}
    {r : ℕ → ι → ℝ} {s : ι → ℝ} {angles : (N : ℕ) → Angles N}
    (hr : ∀ N, Summable (fun i => (r N i)^2)) (hs : Summable (fun i => (s i)^2))
    (squareComparison : Tendsto (fun N => ∑' i, (r N i-s i)^2) atTop (𝓝 0))
    (hSimple : Set.InjOn s {i | s i ≠ 0})
    (hFiniteSimple : ∀ N, 0 < N → Set.InjOn (r N) {i | r N i ≠ 0})
    (hChart : ∀ N : ℕ, 0 < N → Set.range (fun i => (N : ℝ)*angles N i)=
      reciprocalSpectralPoints (r N) ∩ spatialInterval N)
    {a b : ℝ} (ha : a ∉ reciprocalSpectralPoints s) (hb : b ∉ reciprocalSpectralPoints s) :
    ∀ᶠ N : ℕ in atTop,
      (Set.range (fun i : Fin N => (N : ℝ)*angles N i) ∩ Ioc a b).encard.toENNReal=
        (reciprocalSpectralPoints s ∩ Ioc a b).encard.toENNReal := by
  let R := max |a| |b|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hLarge : ∀ᶠ N : ℕ in atTop, R < Real.pi*(N : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (R/Real.pi)] with N hN
    simpa only [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp hN
  filter_upwards [eventually_reciprocalIntervalIndices_eq hr hs squareComparison ha hb,
    hLarge,eventually_gt_atTop (0 : ℕ)] with N hIndices hRN hN
  have hSub : Ioc a b ⊆ spatialInterval N := by
    intro x hx
    have hA : |a| < R := (le_max_left _ _).trans_lt (by dsimp [R]; linarith)
    have hB : |b| < R := (le_max_right _ _).trans_lt (by dsimp [R]; linarith)
    have hLeft : -R < x := (neg_lt_of_abs_lt hA).trans hx.1
    have hRight : x < R := hx.2.trans_lt (lt_of_abs_lt hB)
    exact ⟨by simpa only [neg_mul] using (neg_le_neg hRN.le).trans hLeft.le,hRight.trans hRN⟩
  have hSet : Set.range (fun i : Fin N => (N : ℝ)*angles N i) ∩ Ioc a b=
      reciprocalSpectralPoints (r N) ∩ Ioc a b := by
    rw [hChart N hN]
    ext x
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hSub hx.2⟩,hx.2⟩⟩
  have hRI : Set.InjOn (fun i => (r N i)⁻¹) {i | r N i ≠ 0 ∧ (r N i)⁻¹ ∈ Ioc a b} :=
    fun i hi j hj hij => hFiniteSimple N hN hi.1 hj.1 (inv_injective hij)
  have hSI : Set.InjOn (fun i => (s i)⁻¹) {i | s i ≠ 0 ∧ (s i)⁻¹ ∈ Ioc a b} :=
    fun i hi j hj hij => hSimple hi.1 hj.1 (inv_injective hij)
  rw [hSet,← image_reciprocalIntervalIndices (r N) a b,hRI.encard_image,
    hIndices,← hSI.encard_image,image_reciprocalIntervalIndices s a b]

end SineBetaMom

end
