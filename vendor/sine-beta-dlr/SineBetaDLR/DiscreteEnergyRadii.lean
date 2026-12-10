module

public import SineBetaDLR.ElectricEnergy
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Sampling a monotone nonnegative cumulative mass at integer radii preserves
its upper asymptotic density. Infinite masses and infinite limsups are included. -/
theorem limsup_normalized_monotone_natCast (F : ℝ → ℝ≥0∞) (hF : Monotone F) :
    (Filter.limsup (fun R : ℝ => (ENNReal.ofReal R)⁻¹ * F R) atTop) =
      Filter.limsup (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ * F (n : ℝ)) atTop := by
  let A : ℝ → ℝ≥0∞ := fun R => (ENNReal.ofReal R)⁻¹ * F R
  let q : ℝ → ℝ≥0∞ := fun R => ENNReal.ofReal ((⌈R⌉₊ : ℝ) / R)
  have hq : Tendsto q atTop (𝓝 1) := by
    have ht := ENNReal.continuous_ofReal.tendsto (1 : ℝ)
    have he := ht.comp (tendsto_nat_ceil_div_atTop (R := ℝ))
    change Tendsto q atTop (𝓝 (ENNReal.ofReal (1 : ℝ))) at he
    simpa only [ENNReal.ofReal_one] using he
  apply le_antisymm
  · have hcomp : ∀ᶠ R : ℝ in atTop, A R ≤ q R * A (⌈R⌉₊ : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hn : 0 < (⌈R⌉₊ : ℝ) := hRp.trans_le (Nat.le_ceil R)
      have hc : q R * (ENNReal.ofReal (⌈R⌉₊ : ℝ))⁻¹ = (ENNReal.ofReal R)⁻¹ := by
        dsimp [q]
        rw [ENNReal.ofReal_div_of_pos hRp, div_eq_mul_inv]
        calc
          _ = (ENNReal.ofReal (⌈R⌉₊ : ℝ) * (ENNReal.ofReal (⌈R⌉₊ : ℝ))⁻¹) * (ENNReal.ofReal R)⁻¹ := by rw [mul_right_comm]
          _ = _ := by rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top, one_mul]
      dsimp [A]
      rw [← mul_assoc, hc]
      exact mul_le_mul' le_rfl (hF (Nat.le_ceil R))
    have hmul : Filter.limsup (fun R : ℝ => q R * A (⌈R⌉₊ : ℝ)) atTop ≤
        Filter.limsup (fun R : ℝ => A (⌈R⌉₊ : ℝ)) atTop := by
      have he := ENNReal.limsup_mul_le' (u := q) (v := fun R : ℝ => A (⌈R⌉₊ : ℝ))
        (by rw [hq.limsup_eq]; exact Or.inl one_ne_zero)
        (by rw [hq.limsup_eq]; exact Or.inl ENNReal.one_ne_top)
      change Filter.limsup (fun R : ℝ => q R * A (⌈R⌉₊ : ℝ)) atTop ≤
        Filter.limsup q atTop * Filter.limsup (fun R : ℝ => A (⌈R⌉₊ : ℝ)) atTop at he
      rwa [hq.limsup_eq, one_mul] at he
    exact (limsup_le_limsup hcomp).trans (hmul.trans (tendsto_nat_ceil_atTop.limsup_comp_le_limsup (u := fun n : ℕ => A (n : ℝ))))
  · exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).limsup_comp_le_limsup (u := A)

private theorem continuous_coe_ennreal_add_real (c : ℝ) :
    Continuous (fun x : ℝ≥0∞ => (x : EReal) + (c : EReal)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : ContinuousAt (fun y : ℝ≥0∞ => ((y : EReal), (c : EReal))) x :=
    continuous_coe_ennreal_ereal.continuousAt.prodMk continuousAt_const
  have ha : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) ((x : EReal), (c : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c))
  exact ContinuousAt.comp (f := fun y : ℝ≥0∞ => ((y : EReal), (c : EReal))) (x := x) ha hp

/-- The same discretization remains exact after embedding the normalized mass
in EReal and adding a finite real constant. -/
theorem limsup_normalized_monotone_natCast_ereal (F : ℝ → ℝ≥0∞) (hF : Monotone F) (c : ℝ) :
    (Filter.limsup (fun R : ℝ => (((ENNReal.ofReal R)⁻¹ * F R : ℝ≥0∞) : EReal) + (c : EReal)) atTop) =
      Filter.limsup (fun n : ℕ => (((ENNReal.ofReal (n : ℝ))⁻¹ * F (n : ℝ) : ℝ≥0∞) : EReal) + (c : EReal)) atTop := by
  let H : ℝ≥0∞ → EReal := fun x => (x : EReal) + (c : EReal)
  have hm : Monotone H := fun a b hab => add_le_add (EReal.coe_ennreal_strictMono.monotone hab) le_rfl
  have hc : Continuous H := continuous_coe_ennreal_add_real c
  have hreal := hm.map_limsup_of_continuousAt (F := (atTop : Filter ℝ))
    (fun R : ℝ => (ENNReal.ofReal R)⁻¹ * F R) hc.continuousAt
  have hnat := hm.map_limsup_of_continuousAt (F := (atTop : Filter ℕ))
    (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ * F (n : ℝ)) hc.continuousAt
  change Filter.limsup (H ∘ (fun R : ℝ => (ENNReal.ofReal R)⁻¹ * F R)) atTop =
    Filter.limsup (H ∘ (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ * F (n : ℝ))) atTop
  rw [← hreal, ← hnat, limsup_normalized_monotone_natCast F hF]

def cumulativeStripEnergy (γ : Configuration) (E : Plane → Plane) (ε R : ℝ) : ℝ≥0∞ :=
  ∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)

theorem monotone_cumulativeStripEnergy (γ : Configuration) (E : Plane → Plane) (ε : ℝ) :
    Monotone (cumulativeStripEnergy γ E ε) := by
  intro R S hRS
  apply lintegral_mono_set
  intro X hX
  exact ⟨(neg_le_neg hRS).trans hX.1, hX.2.trans hRS⟩

private theorem stripEnergy_normalized {γ : Configuration} {E : Plane → Plane} {ε R : ℝ}
    (hR : 0 < R) :
    stripEnergy γ E ε R =
      (((ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹) *
        cumulativeStripEnergy γ E ε R) : ℝ≥0∞) : EReal) + (Real.log ε : EReal) := by
  have he : (2 * R)⁻¹ * (2 * Real.pi)⁻¹ = R⁻¹ * ((2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹) := by
    field_simp
  unfold stripEnergy cumulativeStripEnergy
  rw [he, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_inv_of_pos hR, mul_assoc]

/-- The literal real-radii limsup in Definition 2.6 is exactly the limsup over
natural integer radii. No finiteness or field-regularity assumption is needed. -/
theorem cutoffEnergy_eq_limsup_nat (γ : Configuration) (E : Plane → Plane) (ε : ℝ) :
    cutoffEnergy γ E ε = Filter.limsup (fun n : ℕ => stripEnergy γ E ε (n : ℝ)) atTop := by
  let F : ℝ → ℝ≥0∞ := fun R => ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹) *
    cumulativeStripEnergy γ E ε R
  have hF : Monotone F := fun R S hRS => mul_le_mul' le_rfl
    (monotone_cumulativeStripEnergy γ E ε hRS)
  have he := limsup_normalized_monotone_natCast_ereal F hF (Real.log ε)
  have hreal : (fun R : ℝ => stripEnergy γ E ε R) =ᶠ[atTop]
      (fun R => (((ENNReal.ofReal R)⁻¹ * F R : ℝ≥0∞) : EReal) + (Real.log ε : EReal)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact stripEnergy_normalized (lt_of_lt_of_le zero_lt_one hR)
  have hnat : (fun n : ℕ => stripEnergy γ E ε (n : ℝ)) =ᶠ[atTop]
      (fun n => (((ENNReal.ofReal (n : ℝ))⁻¹ * F (n : ℝ) : ℝ≥0∞) : EReal) + (Real.log ε : EReal)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact stripEnergy_normalized (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn))
  rw [cutoffEnergy, limsup_congr hreal, limsup_congr hnat]
  exact he

end
end SineBetaDLR
end
