module

public import SineBetaMom.ReciprocalWindow
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

namespace SineBetaMom

/-- The ordered distinct-slot factorial sum in a fixed real window.
Zero-padded slots are outside this window by definition. -/
noncomputable def reciprocalWindowFactorialSum {ι : Type*} {m : ℕ}
    (r : ι → ℝ) (R : ℝ) (f : (Fin m → ℝ) → ℝ) : ℝ := by
  classical
  exact ∑' e : Fin m ↪ ι, if ∀ i, e i ∈ reciprocalWindowIndices r R then
    f (fun i => (r (e i))⁻¹) else 0

private def restrictEmbeddingToWindow {ι : Type*} {m : ℕ} (W : Set ι) :
    (Fin m ↪ W) ↪ (Fin m ↪ ι) :=
  ⟨fun e => e.trans (Function.Embedding.subtype _), by
    intro e e' h
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrArg (fun q : Fin m ↪ ι => q i) h)⟩

private theorem sum_of_window_indicator {ι : Type*} {m : ℕ} {W : Set ι} [Fintype W]
    (g : (Fin m ↪ ι) → ℝ) :
    (∑' e : Fin m ↪ ι, if ∀ i, e i ∈ W then g e else 0) =
      ∑ e : Fin m ↪ W, g (restrictEmbeddingToWindow W e) := by
  classical
  let S : Finset (Fin m ↪ ι) := Finset.univ.map (restrictEmbeddingToWindow W)
  have hMem (e : Fin m ↪ ι) : e ∈ S ↔ ∀ i, e i ∈ W := by
    constructor
    · rintro he
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp he
      exact fun i => (q i).2
    · intro h
      let q : Fin m ↪ W := ⟨fun i => ⟨e i, h i⟩, fun i j hij =>
        e.injective (congrArg Subtype.val hij)⟩
      refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
      ext i
      rfl
  calc
    _ = ∑ e ∈ S, if ∀ i, e i ∈ W then g e else 0 := tsum_eq_sum (fun e he =>
      ite_eq_right (not_congr (hMem e) |>.mp he))
    _ = ∑ e ∈ S, g e := Finset.sum_congr rfl fun e he => ite_eq_left ((hMem e).mp he)
    _ = _ := Finset.sum_map _ _ _

/-- If the window has finitely many slots, its factorial sum is a finite
sum over their ordered injections. -/
theorem reciprocalWindowFactorialSum_eq_sum {ι : Type*} {m : ℕ}
    (r : ι → ℝ) (R : ℝ) (f : (Fin m → ℝ) → ℝ)
    (W : Set ι) [Fintype W] (hW : W = reciprocalWindowIndices r R) :
    reciprocalWindowFactorialSum r R f = ∑ e : Fin m ↪ W, f (fun i => (r (e i))⁻¹) := by
  classical
  unfold reciprocalWindowFactorialSum
  rw [← hW]
  exact sum_of_window_indicator (W := W) (fun e => f (fun i => (r (e i))⁻¹))

/-- Deterministic factorial-test convergence on a fixed open window whose
endpoints are outside the limiting reciprocal spectrum. -/
theorem tendsto_reciprocalWindowFactorialSum {α ι : Type*} {l : Filter α} {m : ℕ}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hL : -R ∉ reciprocalSpectralPoints s) (hU : R ∉ reciprocalSpectralPoints s)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun a => reciprocalWindowFactorialSum (r a) R f) l
      (𝓝 (reciprocalWindowFactorialSum s R f)) := by
  let W := reciprocalWindowIndices s R
  let _ : Fintype W := (finite_reciprocalWindowIndices hs hR).fintype
  rw [reciprocalWindowFactorialSum_eq_sum s R f W rfl]
  have hTerms (e : Fin m ↪ W) :
      Tendsto (fun a => f (fun i => (r a (e i))⁻¹)) l
        (𝓝 (f (fun i => (s (e i))⁻¹))) := by
    have hPi : Tendsto (fun a i => (r a (e i))⁻¹) l (𝓝 (fun i => (s (e i))⁻¹)) :=
      tendsto_pi_nhds.mpr fun i =>
        (tendsto_reciprocalSlot_of_sq_distance hr hs h (e i)).inv₀ (e i).2.1
    exact (hf.tendsto _).comp hPi
  refine (tendsto_finsetSum Finset.univ fun e _ => hTerms e).congr' ?_
  exact (eventually_reciprocalWindowIndices_eq hr hs h hR hL hU).mono fun a ha =>
    (reciprocalWindowFactorialSum_eq_sum (r a) R f W ha.symm).symm

private noncomputable def reciprocalWindowEquivPointWindow {ι : Type*}
    (r : ι → ℝ) (R : ℝ) (hSimple : Set.InjOn r {i | r i ≠ 0}) :
    reciprocalWindowIndices r R ≃ {x : reciprocalSpectralPoints r | (x : ℝ) ∈ Ioo (-R) R} :=
  Equiv.ofBijective
    (fun i => ⟨⟨(r i)⁻¹, ⟨i, i.2.1, rfl⟩⟩, i.2.2⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (hSimple i.2.1 j.2.1
          (inv_injective (congrArg (fun x => (x.1 : ℝ)) h)))
      · rintro ⟨⟨x, ⟨i, hi, rfl⟩⟩, hx⟩
        exact ⟨⟨i, hi, hx⟩, rfl⟩)

/-- For a simple spectrum and a test supported in the product window, the
slot statistic is the factorial sum on the actual real spectral points. -/
theorem reciprocalWindowFactorialSum_eq_tsum_points {ι : Type*} {m : ℕ}
    {r : ι → ℝ} (hr : Summable (fun i => (r i)^2))
    (hSimple : Set.InjOn r {i | r i ≠ 0}) {R : ℝ} (hR : 0 < R)
    {f : (Fin m → ℝ) → ℝ}
    (hf : Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => Ioo (-R) R)) :
    reciprocalWindowFactorialSum r R f =
       ∑' e : Fin m ↪ reciprocalSpectralPoints r, f (fun i => (e i : ℝ)) := by
  classical
  let W := reciprocalWindowIndices r R
  let V : Set (reciprocalSpectralPoints r) := {x | (x : ℝ) ∈ Ioo (-R) R}
  let _ : Fintype W := (finite_reciprocalWindowIndices hr hR).fintype
  let a : W ≃ V := reciprocalWindowEquivPointWindow r R hSimple
  let _ : Fintype V := Fintype.ofEquiv _ a
  rw [reciprocalWindowFactorialSum_eq_sum r R f W rfl]
  let b := Equiv.embeddingCongr (Equiv.refl (Fin m)) a
  have hReindex : (∑ e : Fin m ↪ W, f (fun i => (r (e i))⁻¹)) =
      ∑ e : Fin m ↪ V, f (fun i => ((e i : reciprocalSpectralPoints r) : ℝ)) := by
    apply Fintype.sum_equiv b
    intro e
    rfl
  have hInd := sum_of_window_indicator (W := V)
    (fun e : Fin m ↪ reciprocalSpectralPoints r => f (fun i => (e i : ℝ)))
  rw [hReindex]
  refine Eq.trans (Finset.sum_congr rfl (fun _ _ => rfl)) (hInd.symm.trans ?_)
  apply tsum_congr
  intro e
  by_cases h : ∀ i, e i ∈ V
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    by_contra hn
    apply h
    exact Set.mem_univ_pi.mp (hf (by simpa only [Function.mem_support, ne_comm] using hn))

/-- Deterministic factorial-test convergence for actual simple spectra.
The compactly supported test can have either sign. -/
theorem tendsto_reciprocalFactorialPointTest_sum {α ι : Type*} {l : Filter α} {m : ℕ}
    {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    (hrSimple : ∀ᶠ a in l, Set.InjOn (r a) {i | r a i ≠ 0}) (hsSimple : Set.InjOn s {i | s i ≠ 0})
    {R : ℝ} (hR : 0 < R) (hL : -R ∉ reciprocalSpectralPoints s) (hU : R ∉ reciprocalSpectralPoints s)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hSupp : Function.support f ⊆ Set.pi Set.univ (fun _ : Fin m => Ioo (-R) R)) :
    Tendsto (fun a => ∑' e : Fin m ↪ reciprocalSpectralPoints (r a), f (fun i => (e i : ℝ))) l
      (𝓝 (∑' e : Fin m ↪ reciprocalSpectralPoints s, f (fun i => (e i : ℝ)))) := by
  rw [← reciprocalWindowFactorialSum_eq_tsum_points hs hsSimple hR hSupp]
  exact (tendsto_reciprocalWindowFactorialSum hr hs h hR hL hU hf).congr'
    (hrSimple.mono fun a ha => reciprocalWindowFactorialSum_eq_tsum_points (hr a) ha hR hSupp)

/-- A compactly supported continuous factorial test converges on simple
reciprocal spectra. A window avoiding the limiting endpoints is chosen
outside the compact support. -/
theorem tendsto_compact_reciprocalFactorialPointTest_sum {α ι : Type*} [Countable ι]
    {l : Filter α} {m : ℕ} {r : α → ι → ℝ} {s : ι → ℝ}
    (hr : ∀ a, Summable (fun i => (r a i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun a => ∑' i, (r a i - s i)^2) l (𝓝 0))
    (hrSimple : ∀ᶠ a in l, Set.InjOn (r a) {i | r a i ≠ 0}) (hsSimple : Set.InjOn s {i | s i ≠ 0})
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun a => ∑' e : Fin m ↪ reciprocalSpectralPoints (r a), f (fun i => (e i : ℝ))) l
      (𝓝 (∑' e : Fin m ↪ reciprocalSpectralPoints s, f (fun i => (e i : ℝ)))) := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)).mp hc.isBounded
  let M := max 1 D
  let bad := abs '' reciprocalSpectralPoints s
  have hPts : (reciprocalSpectralPoints s).Countable :=
    (Set.countable_range (fun i => (s i)⁻¹)).mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)
  have hBad : bad.Countable := hPts.image _
  have hExist : ∃ R ∈ Ioo M (M + 1), R ∉ bad := by
    by_contra! hNone
    have hNull : volume (Ioo M (M + 1)) = 0 := measure_mono_null hNone (hBad.measure_zero volume)
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one] at hNull
    exact one_ne_zero hNull
  obtain ⟨R, hMR, hRBad⟩ := hExist
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 D) |>.trans hMR.1
  have hL : -R ∉ reciprocalSpectralPoints s := fun hz =>
    hRBad ⟨-R, hz, by rw [abs_neg, abs_of_pos hR]⟩
  have hU : R ∉ reciprocalSpectralPoints s := fun hz =>
    hRBad ⟨R, hz, abs_of_pos hR⟩
  apply tendsto_reciprocalFactorialPointTest_sum hr hs h hrSimple hsSimple hR hL hU hf
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro i
  have hNorm : ‖x‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hD (subset_tsupport f hx)
  exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm x i).trans_lt (hNorm.trans_lt ((le_max_right 1 D).trans_lt hMR.1)))

end SineBetaMom

end
