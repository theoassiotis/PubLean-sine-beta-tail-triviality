module

public import CollisionNoncollision.CoreEnergyAlgebra

/-! The final increasing-window passage in arXiv:2607.22333v1, Lemma 3.1.
Weighted Sobolev closability and exterior superposition are explicit inputs
through the fixed-window vanishing premise; they are not proved here. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Actual smooth-core energy in one window, with the source factor `1/2`. -/
def coreWindowEnergy (μ : Law) (r : ℝ) (f : Configuration → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, windowSquare r f θ ∂(μ : Measure Configuration)

/-- Monotone convergence identifies the global energy with increasing
positive integer windows. -/
theorem preEnergy_eq_iSup_coreWindowEnergy {μ : Law} {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) :
    preEnergy μ f = ⨆ m : ℕ, coreWindowEnergy μ ((m : ℝ) + 1) f := by
  apply lintegral_iSup (fun m => measurable_windowSquare hf (by positivity))
  intro m n hmn θ
  exact windowSquare_mono hf (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) θ

theorem coreWindowEnergy_le_preEnergy {μ : Law} {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) (m : ℕ) :
    coreWindowEnergy μ ((m : ℝ) + 1) f ≤ preEnergy μ f := by
  rw [preEnergy_eq_iSup_coreWindowEnergy hf]
  exact le_iSup (fun j : ℕ => coreWindowEnergy μ ((j : ℝ) + 1) f) m

/-- Finite-window Young bound, applied with one function as an anchor. -/
theorem coreWindowEnergy_le_sub_add {μ : Law} {r : ℝ} (hr : 0 < r)
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    coreWindowEnergy μ r f ≤ 2 * coreWindowEnergy μ r (f - g) + 2 * coreWindowEnergy μ r g := by
  have hp (θ : Configuration) : windowSquare r f θ ≤
      2 * windowSquare r (f - g) θ + 2 * windowSquare r g θ := by
    have hh := windowSquare_parallelogram (hf.sub hg) hg hr θ
    rw [sub_add_cancel] at hh
    exact (le_self_add : windowSquare r f θ ≤ _).trans_eq hh
  unfold coreWindowEnergy
  apply (lintegral_mono hp).trans_eq
  rw [lintegral_add_left (show Measurable (fun θ => (2 : ℝ≥0∞) * windowSquare r (f - g) θ) from
      measurable_const.mul (measurable_windowSquare (hf.sub hg) hr)),
    lintegral_const_mul _ (measurable_windowSquare (hf.sub hg) hr),
    lintegral_const_mul _ (measurable_windowSquare hg hr)]

/-- Exact external premise left by weighted Sobolev closability and the
exterior/sector superposition argument. -/
def FixedWindowVanishing (μ : Law) : Prop :=
  ∀ u : ℕ → Core μ, ApproximatesL2 μ u 0 → EnergyCauchy μ u → ∀ m : ℕ,
    Tendsto (fun n => coreWindowEnergy μ ((m : ℝ) + 1) (u n).val) atTop (𝓝 0)

/-- Uniform global energy-Cauchy control upgrades pointwise-window
vanishing to global vanishing, proving the final step of Lemma 3.1. -/
theorem closable_of_fixedWindowVanishing {μ : Law} (hwindow : FixedWindowVanishing μ) : Closable μ := by
  intro u hL2 hCauchy
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have hδ : 0 < ε / 4 := ENNReal.div_pos_iff.2 ⟨hε.ne', by norm_num⟩
  obtain ⟨N, hN⟩ := hCauchy (ε / 4) hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [preEnergy_eq_iSup_coreWindowEnergy (u n).property.1]
  apply iSup_le
  intro m
  have hsmall : coreWindowEnergy μ ((m : ℝ) + 1) (u n).val ≤ 2 * (ε / 4) := by
    have hm := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
      (hwindow u hL2 hCauchy m) (Or.inr (by norm_num))
    have hlim : Tendsto (fun k => 2 * (ε / 4) +
        2 * coreWindowEnergy μ ((m : ℝ) + 1) (u k).val) atTop (𝓝 (2 * (ε / 4))) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := (2 : ℝ≥0∞) * (ε / 4))).add hm
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop N] with k hk
    have hdiff := hN n k hn hk
    have hwb := coreWindowEnergy_le_preEnergy (μ := μ) ((u n).property.1.sub (u k).property.1) m
    have hyoung := coreWindowEnergy_le_sub_add (μ := μ) (by positivity : 0 < (m : ℝ) + 1)
      (u n).property.1 (u k).property.1
    exact hyoung.trans (add_le_add (mul_le_mul_right (hwb.trans hdiff.le) 2) le_rfl)
  apply hsmall.trans
  calc
    2 * (ε / 4) ≤ 4 * (ε / 4) := mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end
end CollisionNoncollision
