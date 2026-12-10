module

public import SineBetaTailTriviality.MarkedGradient
public import SineBetaTailTriviality.Extremality
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

                                                                               
def CoreFormClosable (P : PointProcess) : Prop :=
  ∀ F : ℕ → CoreFunction P,
    Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 0) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
      preEnergy P ((F m).toFun - (F n).toFun) < ε) →
    Tendsto (fun n => preEnergy P (F n).toFun) atTop (𝓝 0)

/-- A form-Cauchy sequence converging to zero in L² is closable once every
possible marked-gradient limit vanishes. -/
theorem coreFormClosable_of_zero_marked_gradient_limits {P : PointProcess}
    (hZero : ∀ (F : ℕ → CoreFunction P) (v : Lp ℝ 2 (markedCountingMeasure P)),
      Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 0) →
      Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v) → v = 0) :
    CoreFormClosable P := by
  intro F hL2 hCauchy
  obtain ⟨v, hv⟩ := exists_markedGradient_tendsto_of_energy_cauchy F hCauchy
  have hz := hZero F v hL2 hv
  let Z := CoreFunction.const P 0
  have hZ : Z.markedGradient = 0 := by
    apply Lp.ext
    filter_upwards [Z.memLp_markedGradient.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (markedCountingMeasure P)] with p hp h0
    change Z.markedGradient p = particleGradient Z.toFun p.1 p.2 at hp
    rw [hp, h0]
    simp [Z, CoreFunction.const, particleGradient]
  have hFZ : Tendsto (fun n => edist (F n).markedGradient Z.markedGradient) atTop (𝓝 0) := by
    rw [hz, ← hZ] at hv
    simpa only [edist_self] using hv.edist (tendsto_const_nhds (x := Z.markedGradient))
  have hSq := ENNReal.Tendsto.pow (n := 2) hFZ
  have hEnergy (n : ℕ) : edist (F n).markedGradient Z.markedGradient ^ 2 =
      2 * preEnergy P (F n).toFun := by
    rw [CoreFunction.edist_markedGradient_sq]
    simp [Z, CoreFunction.const]
  simp only [hEnergy, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSq (fun _ => bot_le)
  intro n
  exact le_mul_of_one_le_left' (by norm_num)

/-- Local discrepancy used to pass marked-gradient convergence through DLR disintegration. -/
noncomputable def markedCoreDiscrepancy {P : PointProcess} (F : CoreFunction P)
    (v : Lp ℝ 2 (markedCountingMeasure P)) (γ : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (F.toFun γ ^ 2) +
    ∫⁻ x, ENNReal.ofReal ((particleGradient F.toFun γ x - v (γ, x)) ^ 2) ∂γ.measure

theorem measurable_markedCoreDiscrepancy {P : PointProcess} (F : CoreFunction P)
    (v : Lp ℝ 2 (markedCountingMeasure P)) : Measurable (markedCoreDiscrepancy F v) := by
  have h : Measurable (fun p : Configuration × ℝ =>
      ENNReal.ofReal ((particleGradient F.toFun p.1 p.2 - v p) ^ 2)) :=
    ((F.smoothLocal.measurable_particleGradient.sub (Lp.stronglyMeasurable v).measurable).pow_const 2).ennreal_ofReal
  exact (F.smoothLocal.measurable.pow_const 2).ennreal_ofReal.add
    (h.lintegral_kernel_prod_right' (κ := countingKernel))

theorem tendsto_lintegral_markedCoreDiscrepancy_zero {P : PointProcess}
    (F : ℕ → CoreFunction P) {v : Lp ℝ 2 (markedCountingMeasure P)}
    (hL2 : Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 0))
    (hG : Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v)) :
    Tendsto (fun n => ∫⁻ γ, markedCoreDiscrepancy (F n) v γ ∂(P : Measure Configuration)) atTop (𝓝 0) := by
  have hA := tendsto_lintegral_sq_sub_of_toLp_tendsto (fun n => (F n).memL2) hL2
  have ha (n : ℕ) : (∫⁻ γ, ENNReal.ofReal (|(F n).toFun γ - (0 : L2 P) γ| ^ 2)
      ∂(P : Measure Configuration)) = ∫⁻ γ, ENNReal.ofReal ((F n).toFun γ ^ 2) ∂(P : Measure Configuration) := by
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (P : Measure Configuration)] with γ hγ
    rw [show (0 : L2 P) γ = 0 from hγ, sub_zero, sq_abs]
  simp_rw [ha] at hA
  have hB := tendsto_lintegral_sq_sub_of_toLp_tendsto (fun n => (F n).memLp_markedGradient) hG
  have hb (n : ℕ) : (∫⁻ z, ENNReal.ofReal (|particleGradient (F n).toFun z.1 z.2 - v z| ^ 2)
      ∂markedCountingMeasure P) = ∫⁻ γ, ∫⁻ t,
        ENNReal.ofReal ((particleGradient (F n).toFun γ t - v (γ, t)) ^ 2) ∂γ.measure
          ∂(P : Measure Configuration) := by
    simp only [sq_abs, markedCountingMeasure]
    have hm : Measurable (fun z : Configuration × ℝ =>
        ENNReal.ofReal ((particleGradient (F n).toFun z.1 z.2 - v z) ^ 2)) :=
      (((F n).smoothLocal.measurable_particleGradient.sub (Lp.stronglyMeasurable v).measurable).pow_const 2).ennreal_ofReal
    exact Measure.lintegral_compProd hm
  simp_rw [hb] at hB
  have hsum (n : ℕ) : (∫⁻ γ, markedCoreDiscrepancy (F n) v γ ∂(P : Measure Configuration)) =
      (∫⁻ γ, ENNReal.ofReal ((F n).toFun γ ^ 2) ∂(P : Measure Configuration)) +
        ∫⁻ γ, ∫⁻ t, ENNReal.ofReal ((particleGradient (F n).toFun γ t - v (γ, t)) ^ 2) ∂γ.measure
          ∂(P : Measure Configuration) := by
    unfold markedCoreDiscrepancy
    exact lintegral_add_left ((F n).smoothLocal.measurable.pow_const 2).ennreal_ofReal _
  simp_rw [hsum]
  simpa only [add_zero] using hA.add hB

/-- The vanishing condition can be checked window by window on the marked process. -/
theorem markedGradient_eq_zero_of_windows {P : PointProcess}
    (v : Lp ℝ 2 (markedCountingMeasure P))
    (hZero : ∀ n : ℕ, ∀ᵐ γ ∂(P : Measure Configuration),
      ∀ᵐ x ∂γ.measure.restrict (extremalityBox (n + 1)).carrier, v (γ, x) = 0) :
    v = 0 := by
  have hCover : (⋃ n : ℕ, (extremalityBox (n + 1)).carrier) = (univ : Set ℝ) := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hN : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact ⟨n, abs_le.mp (hn.trans hN)⟩
  have hm : MeasurableSet {p : Configuration × ℝ | v p = 0} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable measurable_const
  have hMarked : ∀ᵐ p ∂markedCountingMeasure P, v p = 0 := by
    apply Measure.ae_compProd_of_ae_ae hm
    filter_upwards [ae_all_iff.mpr hZero] with γ hγ
    change ∀ᵐ x ∂γ.measure, v (γ, x) = 0
    have h := (ae_restrict_iUnion_iff (μ := γ.measure) (fun n : ℕ =>
      (extremalityBox (n + 1)).carrier) (fun x => v (γ, x) = 0)).2 hγ
    rwa [hCover, Measure.restrict_univ] at h
  apply Lp.ext
  filter_upwards [hMarked, Lp.coeFn_zero ℝ 2 (markedCountingMeasure P)] with p hp h0
  exact hp.trans h0.symm

end SineBetaTailTriviality

end
