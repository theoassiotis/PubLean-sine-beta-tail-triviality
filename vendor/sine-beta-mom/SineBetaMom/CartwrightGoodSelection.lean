module

public import SineBetaMom.CartwrightGoodRadii
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private noncomputable def tailUpperEnvelope (A : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ⨆ R : Ici r, A R

private theorem le_tailUpperEnvelope {A : ℝ → ℝ≥0∞} {r R : ℝ} (h : r ≤ R) :
    A R ≤ tailUpperEnvelope A r := le_iSup (fun S : Ici r => A S) ⟨R, h⟩

private theorem tendsto_tailUpperEnvelope {A : ℝ → ℝ≥0∞} (hA : Tendsto A atTop (𝓝 0)) :
    Tendsto (tailUpperEnvelope A) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hA ⊢
  intro ε hε
  obtain ⟨a, ha, hlt⟩ := exists_between hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hA a ha)
  filter_upwards [eventually_ge_atTop M] with r hr
  refine (iSup_le ?_).trans hlt.le
  intro R
  exact hM R (hr.trans R.2)

/-- A scale-averaged vanishing error has arbitrarily nearby good radii
where the error itself vanishes. Any countable set of forbidden radii can
be removed. The average is over the lower half of each radial scale. -/
theorem exists_nearbyGoodRadii_of_radial_average {e : ℝ → ℝ≥0∞} {bad : Set ℝ}
    (hbad : bad.Countable)
    (hAvg : Tendsto (fun R : ℝ => ∫⁻ t in Icc (1 / 2 : ℝ) 1, e (R * t)) atTop (𝓝 0)) :
    ∃ good : Set ℝ, good ⊆ Ioi 0 \ bad ∧ hasNearbyGoodZeroRadii good ∧
      Tendsto e (atTop ⊓ 𝓟 good) (𝓝 0) := by
  let A (R : ℝ) := ∫⁻ t in Icc (1 / 2 : ℝ) 1, e (R * t)
  let B := tailUpperEnvelope A
  let G (r : ℝ) := ENNReal.ofReal (Real.sqrt (B r).toReal + r⁻¹)
  let good := (Ioi 0 \ bad) ∩ {r | e r ≤ G r}
  have hB : Tendsto B atTop (𝓝 0) := tendsto_tailUpperEnvelope hAvg
  have hTfin : ∀ᶠ r : ℝ in atTop, B r ≠ ∞ :=
    (ENNReal.tendsto_nhds_zero.mp hB 1 zero_lt_one).mono fun _ h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hG : Tendsto G atTop (𝓝 0) := by
    have hReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hB
    rw [ENNReal.toReal_zero] at hReal
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hReal
    rw [Real.sqrt_zero] at hS
    have hR := hS.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at hR
    have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
    rwa [ENNReal.ofReal_zero] at hE
  refine ⟨good, inter_subset_left, ?_, ?_⟩
  · intro η hη
    let k := 1 + min η 1
    have hk₁ : 1 < k := by dsimp [k]; linarith [lt_min hη zero_lt_one]
    have hk : 0 < k := zero_lt_one.trans hk₁
    have hk₂ : k ≤ 2 := by dsimp [k]; linarith [min_le_right η 1]
    have hkη : k ≤ 1 + η := by dsimp [k]; linarith [min_le_left η 1]
    let c := 1 - k⁻¹
    have hc : 0 < c := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk₁)
    have hHalf : (1 / 2 : ℝ) ≤ k⁻¹ := by
      simpa only [one_div] using (inv_le_inv₀ (by norm_num : 0 < (2 : ℝ)) hk).mpr hk₂
    obtain ⟨M, hM⟩ := eventually_atTop.mp hTfin
    let m := max 1 M
    have hm : 0 < m := zero_lt_one.trans_le (le_max_left ..)
    have hSmall : ∀ᶠ R : ℝ in atTop, A R ≤ ENNReal.ofReal (c ^ 2) :=
      ENNReal.tendsto_nhds_zero.mp hAvg _ (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc))
    filter_upwards [eventually_ge_atTop (k * m), hSmall] with R hR hS
    have hR₀ : 0 < R := (mul_pos hk hm).trans_le hR
    have hRfin : A R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
    have hAr : (A R).toReal ≤ c ^ 2 := by
      exact (ENNReal.toReal_le_toReal hRfin ENNReal.ofReal_ne_top).mpr hS |>.trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg c))
    by_contra! hNone
    let J := Icc k⁻¹ 1
    have hJ : MeasurableSet J := measurableSet_Icc
    have hAE : ∀ᵐ t : ℝ ∂volume.restrict J, R * t ∉ bad := by
      have hCount : ((fun t : ℝ => R * t) ⁻¹' bad).Countable :=
        hbad.preimage (mul_right_injective₀ hR₀.ne')
      have hNull : volume ((fun t : ℝ => R * t) ⁻¹' bad) = 0 := hCount.measure_zero _
      apply ae_mono Measure.restrict_le_self
      exact ae_iff.mpr (by
        simp only [not_not]
        exact hNull)
    let E := ENNReal.ofReal (Real.sqrt (A R).toReal + R⁻¹)
    have hEL : E * ENNReal.ofReal c ≤ A R := by
      calc
        _ = ∫⁻ _t : ℝ in J, E := by
          rw [lintegral_const, Measure.restrict_apply_univ, show J = _ from rfl, Real.volume_Icc]
        _ ≤ ∫⁻ t : ℝ in J, e (R * t) := by
          apply lintegral_mono_ae
          filter_upwards [hAE, ae_restrict_mem (μ := volume) hJ] with t hNot ht
          let r := R * t
          have hL : R / k ≤ r := by simpa only [div_eq_mul_inv, r] using
            mul_le_mul_of_nonneg_left ht.1 hR₀.le
          have hU : r ≤ R := mul_le_of_le_one_right hR₀.le ht.2
          have hmr : m ≤ r := ((le_div_iff₀ hk).mpr (by simpa [mul_comm] using hR)).trans hL
          have hr : 0 < r := hm.trans_le hmr
          have hBfin : B r ≠ ∞ := hM r ((le_max_right ..).trans hmr)
          have hBω : (A R).toReal ≤ (B r).toReal :=
            (ENNReal.toReal_le_toReal hRfin hBfin).mpr (le_tailUpperEnvelope hU)
          have hRa : R / (1 + η) ≤ r :=
            (div_le_div_of_nonneg_left hR₀.le hk hkη).trans hL
          have hGle : E ≤ G r := ENNReal.ofReal_le_ofReal
            (add_le_add (Real.sqrt_le_sqrt hBω) (inv_anti₀ hr hU))
          have hn : ¬ e r ≤ G r := fun he => (not_lt_of_ge hU) (hNone r ⟨⟨hr, hNot⟩, he⟩ hRa)
          exact hGle.trans (lt_of_not_ge hn).le
        _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc_left hHalf) le_rfl) le_rfl
    have hE0 : 0 ≤ Real.sqrt (A R).toReal + R⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hR₀.le)
    have hEL' : (Real.sqrt (A R).toReal + R⁻¹) * c ≤ (A R).toReal := by
      change ENNReal.ofReal (Real.sqrt (A R).toReal + R⁻¹) * ENNReal.ofReal c ≤ A R at hEL
      rw [← ENNReal.ofReal_mul hE0] at hEL
      have := ENNReal.toReal_mono hRfin hEL
      rwa [ENNReal.toReal_ofReal (mul_nonneg hE0 hc.le)] at this
    have hSqrt : Real.sqrt (A R).toReal ≤ c := by
      have h := Real.sqrt_le_sqrt hAr
      rwa [Real.sqrt_sq_eq_abs, abs_of_pos hc] at h
    have hsq := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (A R).toReal)
    have hmul := mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg (A R).toReal)
    have hInv := mul_pos (inv_pos.mpr hR₀) hc
    nlinarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hG.mono_left inf_le_left)
      (Eventually.of_forall fun _ => zero_le)
    exact eventually_inf_principal.mpr (Eventually.of_forall fun r (hr : r ∈ good) => hr.2)

end SineBetaMom

end
