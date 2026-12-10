module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

@[expose] public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal Topology

namespace SineBetaTailTriviality

/-- A density above the cutoff is bounded by the KL integrand divided by the
logarithmic cutoff parameter. This is the large-density estimate in v1 (24). -/
private theorem density_le_inv_mul_klFun {r : ℝ≥0∞} (hr : r ≠ ⊤)
    {L : ℝ} (hL : 0 < L) (h : ENNReal.ofReal (Real.exp (L + 1)) ≤ r) :
    r ≤ (ENNReal.ofReal L)⁻¹ * ENNReal.ofReal (klFun r.toReal) := by
  have hexp : Real.exp (L + 1) ≤ r.toReal := by
    have h' := ENNReal.toReal_mono hr h
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h'
  have hrpos : 0 < r.toReal := (Real.exp_pos _).trans_le hexp
  have hlog : L + 1 ≤ Real.log r.toReal := (Real.le_log_iff_exp_le hrpos).2 hexp
  have hreal : L * r.toReal ≤ klFun r.toReal := by
    rw [klFun]
    nlinarith [mul_le_mul_of_nonneg_left hlog hrpos.le]
  have hmult : ENNReal.ofReal L * r ≤ ENNReal.ofReal (klFun r.toReal) := by
    simpa only [ENNReal.ofReal_mul hL.le, ENNReal.ofReal_toReal hr] using
      ENNReal.ofReal_le_ofReal hreal
  calc
    r = (ENNReal.ofReal L)⁻¹ * (ENNReal.ofReal L * r) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-- Bounded tests split into a small-density term and a uniform entropy term,
as in the proof of Proposition 3.2. -/
theorem lintegral_le_of_klDiv {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hC : C < ⊤) (hEnt : klDiv ν μ ≤ C) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hgb : ∀ x, g x ≤ 1) {L : ℝ} (hL : 0 < L) :
    (∫⁻ x, g x ∂ν) ≤ ENNReal.ofReal (Real.exp (L + 1)) * (∫⁻ x, g x ∂μ) +
      (ENNReal.ofReal L)⁻¹ * C := by
  have hac : ν ≪ μ := (klDiv_ne_top_iff.mp (hEnt.trans_lt hC).ne).1
  let r := ν.rnDeriv μ
  let M := ENNReal.ofReal (Real.exp (L + 1))
  let k := fun x => ENNReal.ofReal (klFun (r x).toReal)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hk : Measurable k := continuous_klFun.measurable.ennreal_ofReal.comp hr.ennreal_toReal
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac, lintegral_withDensity_eq_lintegral_mul _ hr hg]
  have hkInt : (∫⁻ x, k x ∂μ) ≤ C := (klDiv_eq_lintegral_klFun_of_ac hac).symm ▸ hEnt
  calc
    (∫⁻ x, r x * g x ∂μ) ≤ ∫⁻ x, M * g x + (ENNReal.ofReal L)⁻¹ * k x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.rnDeriv_ne_top ν μ] with x hx
      by_cases hMx : r x ≤ M
      · have h : r x * g x ≤ M * g x := by gcongr
        exact h.trans le_self_add
      · calc
          r x * g x ≤ r x := mul_le_of_le_one_right' (hgb x)
          _ ≤ (ENNReal.ofReal L)⁻¹ * k x := density_le_inv_mul_klFun hx hL (le_of_not_ge hMx)
          _ ≤ _ := le_add_self
    _ = M * (∫⁻ x, g x ∂μ) + (ENNReal.ofReal L)⁻¹ * (∫⁻ x, k x ∂μ) := by
      have hm : Measurable (fun x => M * g x) := measurable_const.mul hg
      rw [lintegral_add_left hm, lintegral_const_mul _ hg,
        lintegral_const_mul _ hk]
    _ ≤ _ := by gcongr

/-- The uniform-integrability passage in v1 (24), for tests in ([0,1]). -/
theorem tendsto_lintegral_of_uniform_klDiv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : ℕ → Measure X} [∀ n, IsFiniteMeasure (ν n)]
    {C : ℝ≥0∞} (hC : C < ⊤) (hEnt : ∀ n, klDiv (ν n) μ ≤ C)
    {g : ℕ → X → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (hgb : ∀ n x, g n x ≤ 1)
    (h0 : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, g n x ∂ν n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun ε hε => ?_⟩
  have hε' : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hLarge : Tendsto (fun L : ℝ => (ENNReal.ofReal L)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top, zero_mul] using
      ENNReal.Tendsto.mul_const (tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop) (Or.inr hC.ne)
  have hev : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (ENNReal.ofReal L)⁻¹ * C < ε / 2 :=
    (eventually_gt_atTop (0 : ℝ)).and ((tendsto_order.1 hLarge).2 (ε / 2) hε')
  obtain ⟨L, hL, hsmall⟩ := hev.exists
  let M := ENNReal.ofReal (Real.exp (L + 1))
  have hSmallDensity : Tendsto (fun n => M * ∫⁻ x, g n x ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) h0 (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [(tendsto_order.1 hSmallDensity).2 (ε / 2) hε'] with n hn
  exact (lintegral_le_of_klDiv hC (hEnt n) (hg n) (hgb n) hL).trans_lt
    (by simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hn hsmall)

end SineBetaTailTriviality

end
