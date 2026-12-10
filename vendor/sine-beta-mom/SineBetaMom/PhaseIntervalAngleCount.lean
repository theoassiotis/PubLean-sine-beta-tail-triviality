module

public import SineBetaMom.PhaseSpectralRegularization
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem monotone_of_rational_order {f : ℝ → ℝ} (hf : Continuous f)
    (hQ : Monotone (fun q : ℚ => f (q : ℝ))) : Monotone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · exact (congrArg f h).le
  by_contra! hbad
  let a := (x+y)/2
  let b := (f x+f y)/2
  have hX : x ∈ Iio a ∩ f ⁻¹' Ioi b :=
    ⟨by change x < a; dsimp [a]; linarith, by change b < f x; dsimp [b]; linarith⟩
  have hY : y ∈ Ioi a ∩ f ⁻¹' Iio b :=
    ⟨by change a < y; dsimp [a]; linarith, by change f y < b; dsimp [b]; linarith⟩
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Iio.inter (isOpen_Ioi.preimage hf)) ⟨x,hX⟩
  obtain ⟨s, hs⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioi.inter (isOpen_Iio.preimage hf)) ⟨y,hY⟩
  have hrs : r ≤ s := by
    exact_mod_cast (show (r : ℝ) ≤ (s : ℝ) from hr.1.le.trans hs.1.le)
  exact ((hs.2.trans hr.2).not_ge) (hQ hrs)

/-- For a phase model with the real nonnegative tilt, the terminal phase is
monotone in the spectral parameter on one common full event. -/
theorem ae_terminalPhase_monotone {P : PhaseModel} {β δ : ℝ}
    (hP : IsPhaseModel P β δ) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∀ᵐ ω ∂P.law, Monotone (fun x => P.phase x 0 ω) := by
  let : IsProbabilityMeasure P.law := hP.1
  have hQ : ∀ᵐ ω ∂P.law, ∀ r s : ℚ, r ≤ s →
      P.phase (r : ℝ) 0 ω ≤ P.phase (s : ℝ) 0 ω := by
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro s
    by_cases hrs : r ≤ s
    · have h : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
      exact (ae_phase_order_of_solvesPhaseSDE hP.2.1 hβ hδ hP.2.2.1 h).mono
        fun _ hω _ => hω 0
    · exact Eventually.of_forall fun _ h => (hrs h).elim
  obtain ⟨_,_,_,_,_,_,_,hReg⟩ := hP
  filter_upwards [hQ,hReg] with ω hω hc
  exact monotone_of_rational_order hc.1 hω

private theorem pointCount_Ioc_eq_crossings_of_monotone {P : PhaseModel} {ω : P.Sample} {u v : ℝ}
    (huv : u < v) (hC : Continuous (fun x => P.phase x 0 ω))
    (hM : Monotone (fun x => P.phase x 0 ω))
    (hFin : (phasePoints P ω ∩ Icc u v).Finite) :
    pointCount P (Ioc u v) ω =
      ∑' j : ℤ, (Ioc (P.phase u 0 ω) (P.phase v 0 ω)).indicator (fun _ => (1 : ℝ≥0∞))
        (P.terminal ω + (j : ℝ)*(2*Real.pi)) := by
  classical
  let f (x : ℝ) := P.phase x 0 ω
  let g (j : ℤ) := P.terminal ω + (2*Real.pi)*(j : ℝ)
  let S := phasePoints P ω ∩ Ioc u v
  let T := g ⁻¹' Ioc (f u) (f v)
  have hNoFlat {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
      (hxy : x < y) (hP : y ∈ phasePoints P ω) (he : f x = f y) : False := by
    have hSub : Icc x y ⊆ phasePoints P ω ∩ Icc u v := by
      intro t ht
      have hLevel : f t = f y := le_antisymm (hM ht.2) (he ▸ hM ht.1)
      obtain ⟨j,hj⟩ := hP
      exact ⟨⟨j,hLevel.trans hj⟩, hx.1.trans ht.1, ht.2.trans hy.2⟩
    exact (Icc_infinite hxy) (hFin.subset hSub)
  have hfInj : InjOn f S := by
    intro x hx y hy hE
    have hx' : x ∈ Icc u v := Ioc_subset_Icc_self hx.2
    have hy' : y ∈ Icc u v := Ioc_subset_Icc_self hy.2
    rcases lt_trichotomy x y with h | h | h
    · exact (hNoFlat hx' hy' h hy.1 hE).elim
    · exact h
    · exact (hNoFlat hy' hx' h hx.1 hE.symm).elim
  have hgInj : Function.Injective g := by
    intro j k h
    have hp : (2*Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
    have h' : (2*Real.pi)*(j : ℝ) = (2*Real.pi)*(k : ℝ) := add_left_cancel h
    exact_mod_cast mul_left_cancel₀ hp h'
  have hImage : f '' S = g '' T := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j,hj⟩ := hx.1
      have hLower : f u < f x := by
        refine lt_of_le_of_ne (hM hx.2.1.le) ?_
        exact fun he => hNoFlat ⟨le_rfl,huv.le⟩ (Ioc_subset_Icc_self hx.2) hx.2.1 hx.1 he
      have hMem : f x ∈ Ioc (f u) (f v) := ⟨hLower,hM hx.2.2⟩
      have hj' : f x = g j := hj
      have hjT : j ∈ T := by
        change g j ∈ Ioc (f u) (f v)
        rwa [← hj']
      exact ⟨j,hjT,hj'.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' : g j ∈ Ioc (f u) (f v) := hj
      obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc huv.le hC.continuousOn
        (Ioc_subset_Icc_self hj')
      have hux : u < x := by
        by_contra! h
        exact hj'.1.not_ge (hfx ▸ hM h)
      exact ⟨x, ⟨⟨j,hfx⟩,hux,hx.2⟩, hfx⟩
  change S.encard.toENNReal = _
  rw [← hfInj.encard_image,hImage,hgInj.injOn.encard_image,← ENNReal.tsum_set_one T]
  calc
    (∑' _ : T, (1 : ℝ≥0∞)) = ∑' j : ℤ, T.indicator (fun _ => (1 : ℝ≥0∞)) j :=
      tsum_subtype T (fun _ : ℤ => (1 : ℝ≥0∞))
    _ = _ := by
      apply tsum_congr
      intro j
      have hj : (P.terminal ω + (j : ℝ)*(2*Real.pi)) = g j := by simp [g,mul_comm]
      rw [hj]
      by_cases h : g j ∈ Ioc (f u) (f v)
      · have h' : j ∈ T := h
        rw [indicator_of_mem h', indicator_of_mem h]
      · have h' : j ∉ T := h
        rw [indicator_of_notMem h', indicator_of_notMem h]

/-- The count on a spectral half-open interval is exactly the number of
integer translates of the terminal angle crossed by the endpoint phases. -/
theorem ae_pointCount_Ioc_eq_terminalAngleCount {P : PhaseModel} {β δ : ℝ}
    (hP : IsPhaseModel P β δ) (hβ : 0 < β) (hδ : 0 ≤ δ) {u v : ℝ} (huv : u < v) :
    ∀ᵐ ω ∂P.law, pointCount P (Ioc u v) ω =
      ∑' j : ℤ, (Ioc (P.phase u 0 ω) (P.phase v 0 ω)).indicator (fun _ => (1 : ℝ≥0∞))
        (P.terminal ω + (j : ℝ)*(2*Real.pi)) := by
  have hMon := ae_terminalPhase_monotone hP hβ hδ
  obtain ⟨_,_,_,_,_,_,_,hReg⟩ := hP
  filter_upwards [hMon,hReg] with ω hω h
  let R := |u|+|v|
  have hSub : Icc u v ⊆ Icc (-R) R :=
    Icc_subset_Icc (by dsimp [R]; linarith [neg_abs_le u, abs_nonneg v])
      (by dsimp [R]; linarith [le_abs_self v, abs_nonneg u])
  exact pointCount_Ioc_eq_crossings_of_monotone huv h.1 hω ((h.2 R).subset
    (inter_subset_inter_right _ hSub))

end SineBetaMom

end
