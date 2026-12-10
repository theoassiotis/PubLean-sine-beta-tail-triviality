module

public import CollisionNoncollision.Statements
public import CollisionNoncollision.TwoPointEstimate
public import CollisionNoncollision.ThreePointEstimate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Correlation-integral bridges for Assiotis–Suzuki, arXiv:2607.22333v1,
(2.12)–(2.13). Spatial supports are separated from the scalar gap profiles. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- The supported nonnegative energy profile `Aε` in the source, without its
fixed derivative constants. It acts on particle positions, including repetitions. -/
def correlationEnergyProfile (r ε x y : ℝ) : ℝ≥0∞ :=
  if x ∈ window r ∧ y ∈ window r ∧ |x - y| < Real.sqrt ε then
    ENNReal.ofReal (twoPointProfile ε |x - y|) else 0

@[simp] theorem correlationEnergyProfile_symm (r ε x y : ℝ) :
    correlationEnergyProfile r ε x y = correlationEnergyProfile r ε y x := by
  simp only [correlationEnergyProfile, abs_sub_comm y x]
  congr 1
  exact propext (and_left_comm)

@[simp] theorem correlationEnergyProfile_lt_top (r ε x y : ℝ) :
    correlationEnergyProfile r ε x y < ⊤ := by
  unfold correlationEnergyProfile
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact bot_lt_top

theorem correlationEnergyProfile_eq_zero_of_gap {r ε x y : ℝ}
    (hgap : Real.sqrt ε ≤ |x - y|) : correlationEnergyProfile r ε x y = 0 := by
  simp [correlationEnergyProfile, not_lt.mpr hgap]

/-- Tuple-space two-point density integral in (2.12). -/
def twoPointCorrelationEnergy (r ε : ℝ) (ρ : Tuple 2 → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ q, (correlationEnergyProfile r ε (q 0) (q 1)) ^ 2 * (ρ q : ℝ≥0∞)

/-- Tuple-space three-point density integral in (2.13). -/
def threePointCorrelationEnergy (r ε : ℝ) (ρ : Tuple 3 → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ q, correlationEnergyProfile r ε (q 0) (q 1) *
    correlationEnergyProfile r ε (q 0) (q 2) * (ρ q : ℝ≥0∞)

private theorem measurable_twoPointProfile (ε : ℝ) : Measurable (twoPointProfile ε) := by
  unfold twoPointProfile
  fun_prop

theorem measurable_correlationEnergyProfile (r ε : ℝ) :
    Measurable (fun p : ℝ × ℝ => correlationEnergyProfile r ε p.1 p.2) := by
  unfold correlationEnergyProfile
  have hg : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs.measurable
  exact Measurable.ite
    ((measurableSet_window r).preimage measurable_fst |>.inter
      (((measurableSet_window r).preimage measurable_snd).inter
        (measurableSet_lt hg measurable_const)))
    (((measurable_twoPointProfile ε).comp hg).ennreal_ofReal) measurable_const

theorem measurable_twoPointCorrelationTest (r ε : ℝ) {ρ : Tuple 2 → ℝ≥0}
    (hρ : Measurable ρ) :
    Measurable (fun q : Tuple 2 => (correlationEnergyProfile r ε (q 0) (q 1)) ^ 2 * (ρ q : ℝ≥0∞)) :=
  (((measurable_correlationEnergyProfile r ε).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).pow_const 2).mul hρ.coe_nnreal_ennreal

theorem measurable_threePointCorrelationTest (r ε : ℝ) {ρ : Tuple 3 → ℝ≥0}
    (hρ : Measurable ρ) :
    Measurable (fun q : Tuple 3 => correlationEnergyProfile r ε (q 0) (q 1) *
      correlationEnergyProfile r ε (q 0) (q 2) * (ρ q : ℝ≥0∞)) := by
  have hc1 : Measurable (fun q : Tuple 3 => (q 0, q 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hc2 : Measurable (fun q : Tuple 3 => (q 0, q 2)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
  exact (((measurable_correlationEnergyProfile r ε).comp hc1).mul
    ((measurable_correlationEnergyProfile r ε).comp hc2)).mul hρ.coe_nnreal_ennreal

private theorem continuous_profile {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (twoPointProfile ε) := by
  unfold twoPointProfile
  apply continuous_const.add
  apply continuous_const.div (continuous_const.mul (continuous_id.max continuous_const))
  intro t
  exact mul_ne_zero (abs_ne_zero.mpr (Real.log_neg hε hε1).ne)
    (ne_of_gt (lt_of_lt_of_le hε (le_max_right t ε)))

private theorem profile_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ twoPointProfile ε t := by
  unfold twoPointProfile
  have hm : 0 < max t ε := lt_of_lt_of_le hε (le_max_right _ _)
  positivity

/-- Integrate an arbitrary measurable pair test by its two Cartesian coordinates. -/
theorem lintegral_tuple_two (F : Tuple 2 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, F (pairTuple x y) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hm := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm.lintegral_comp hF
  rw [← hm, Measure.volume_eq_prod]
  change (∫⁻ p, F (e.symm p) ∂volume.prod volume) = _
  rw [lintegral_prod _ (show Measurable (fun p => F (e.symm p)) from hF.comp e.symm.measurable).aemeasurable]
  rfl

/-- Integrate an arbitrary measurable triple test by its three Cartesian coordinates. -/
theorem lintegral_tuple_three (F : Tuple 3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, F (tripleTuple x y z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.lintegral_comp hF
  rw [← hm, Measure.volume_eq_prod]
  change (∫⁻ p, F (e.symm p) ∂volume.prod volume) = _
  rw [lintegral_prod _ (show Measurable (fun p => F (e.symm p)) from hF.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_tuple_two (fun q : Tuple 2 => F (e.symm (x, q)))
    (show Measurable (fun q : Tuple 2 => F (e.symm (x, q))) from
      hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro z
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Translate a supported pair gap integral, keeping the fixed spatial window. -/
theorem lintegral_pair_gap_shift (r : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : ℝ × ℝ, (window r).indicator (fun x => g (x - p.2)) p.1) =
      volume (window r) * ∫⁻ u, g u := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      (window r).indicator (fun x => g (x - p.2)) p.1) := by
    exact Measurable.ite ((measurableSet_window r).preimage measurable_fst)
      (hg.comp (measurable_fst.sub measurable_snd)) measurable_const
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have heq (x : ℝ) : (∫⁻ y : ℝ, (window r).indicator (fun x => g (x - y)) x) =
      (window r).indicator (fun _ => ∫⁻ u, g u) x := by
    by_cases hx : x ∈ window r
    · simp only [indicator_of_mem hx]
      exact lintegral_sub_left_eq_self g x
    · simp [indicator_of_notMem hx]
  simp_rw [heq]
  rw [lintegral_indicator (measurableSet_window r), lintegral_const, Measure.restrict_apply_univ, mul_comm]

private theorem lintegral_Ioo_ofReal {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x ∈ Ioo (-s) s, 0 ≤ f x) :
    (∫⁻ x in Ioo (-s) s, ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x in -s..s, f x) := by
  rw [intervalIntegral.integral_of_le (by linarith : -s ≤ s), integral_Ioc_eq_integral_Ioo]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hn)

/-- The supported scalar two-gap integrand. -/
def twoGapEnergyKernel (ε u : ℝ) : ℝ≥0∞ :=
  (Ioo (-Real.sqrt ε) (Real.sqrt ε)).indicator
    (fun u => ENNReal.ofReal ((twoPointProfile ε |u|) ^ 2 * |u|)) u

private theorem measurable_twoGapEnergyKernel (ε : ℝ) : Measurable (twoGapEnergyKernel ε) := by
  unfold twoGapEnergyKernel
  exact ((((measurable_twoPointProfile ε).comp continuous_abs.measurable).pow_const 2).mul
    continuous_abs.measurable).ennreal_ofReal.indicator measurableSet_Ioo

                                                                             
                                 
theorem lintegral_twoGapEnergyKernel {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∫⁻ u, twoGapEnergyKernel ε u) = ENNReal.ofReal (2 * twoPointProfileEnergy ε) := by
  have hc := continuous_profile hε hε1
  change (∫⁻ u, (Ioo (-Real.sqrt ε) (Real.sqrt ε)).indicator
    (fun u => ENNReal.ofReal ((twoPointProfile ε |u|) ^ 2 * |u|)) u) = _
  rw [lintegral_indicator measurableSet_Ioo,
    lintegral_Ioo_ofReal (f := fun u => (twoPointProfile ε |u|) ^ 2 * |u|) (Real.sqrt_nonneg ε)
      (((hc.comp continuous_abs).pow 2).mul continuous_abs) (fun u _ => by positivity),
    integral_abs_symmetric (f := fun u => (twoPointProfile ε u) ^ 2 * u)
      (Real.sqrt_nonneg ε) ((hc.pow 2).mul continuous_id)]
  rfl

/-- Pointwise use of the local linear two-point repulsion bound. -/
theorem twoPointCorrelationTest_le {r ε C : ℝ} {ρ : Tuple 2 → ℝ≥0}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 ≤ C)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) (x y : ℝ) :
    (correlationEnergyProfile r ε x y) ^ 2 * (ρ (pairTuple x y) : ℝ≥0∞) ≤
      ENNReal.ofReal C * (window r).indicator (fun x => twoGapEnergyKernel ε (x - y)) x := by
  by_cases hx : x ∈ window r
  · by_cases hy : y ∈ window r
    · by_cases hg : |x - y| < Real.sqrt ε
      · have hs : Real.sqrt ε < 1 := by nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
        have hmem : x - y ∈ Ioo (-Real.sqrt ε) (Real.sqrt ε) := abs_lt.mp hg
        rw [correlationEnergyProfile, ite_eq_left ⟨hx, hy, hg⟩,
          indicator_of_mem hx, twoGapEnergyKernel, indicator_of_mem hmem,
          ← ENNReal.ofReal_pow (profile_nonneg hε _) 2,
          ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC]
        apply ENNReal.ofReal_le_ofReal
        have hb := mul_le_mul_of_nonneg_left (hρ x hx y hy (hg.trans hs).le)
          (sq_nonneg (twoPointProfile ε |x - y|))
        simpa only [mul_left_comm, mul_assoc] using hb
      · simp [correlationEnergyProfile, hg]
    · simp [correlationEnergyProfile, hy]
  · simp [correlationEnergyProfile, hx]

/-- Source (2.12), after the exact tuple-coordinate and gap translations. -/
theorem twoPointCorrelationEnergy_le {r ε C : ℝ} {ρ : Tuple 2 → ℝ≥0}
    (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 ≤ C) (hρm : Measurable ρ)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) :
    twoPointCorrelationEnergy r ε ρ ≤
      (ENNReal.ofReal C * volume (window r)) * ENNReal.ofReal (2 * twoPointProfileEnergy ε) := by
  rw [twoPointCorrelationEnergy, lintegral_tuple_two _ (measurable_twoPointCorrelationTest r ε hρm)]
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal C *
        (window r).indicator (fun x => twoGapEnergyKernel ε (x - y)) x := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      exact twoPointCorrelationTest_le hε hε1 hC hρ x y
    _ = _ := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          (window r).indicator (fun x => twoGapEnergyKernel ε (x - p.2)) p.1) :=
        Measurable.ite ((measurableSet_window r).preimage measurable_fst)
          ((measurable_twoGapEnergyKernel ε).comp (measurable_fst.sub measurable_snd)) measurable_const
      rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal C *
        (window r).indicator (fun x => twoGapEnergyKernel ε (x - p.2)) p.1)
        (show AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal C *
          (window r).indicator (fun x => twoGapEnergyKernel ε (x - p.2)) p.1) (volume.prod volume) from
            (measurable_const.mul hm).aemeasurable),
        ← Measure.volume_eq_prod, lintegral_const_mul _ hm,
        lintegral_pair_gap_shift r _ (measurable_twoGapEnergyKernel ε),
        lintegral_twoGapEnergyKernel hε hε1, mul_assoc]

/-- The actual tuple-space density integral in (2.12) vanishes. -/
theorem twoPointCorrelationEnergy_tendsto_zero {r C : ℝ} {ρ : Tuple 2 → ℝ≥0}
    (hC : 0 ≤ C) (hρm : Measurable ρ)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) :
    Tendsto (fun ε => twoPointCorrelationEnergy r ε ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun ε => ENNReal.ofReal (2 * twoPointProfileEnergy ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (twoPointCutoffEnergy_tendsto_zero.const_mul 2)
  have hc : ENNReal.ofReal C * volume (window r) ≠ ⊤ := by
    apply (ENNReal.mul_lt_top ENNReal.ofReal_lt_top _).ne
    rw [window, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hu := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * volume (window r)) ht (Or.inr hc)
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact twoPointCorrelationEnergy_le hε hε1 hC hρm hρ

/-- Scalar two-gap integrand from (2.13), with its support box included. -/
def threeGapEnergyKernel (α ε : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ((Ioo (-Real.sqrt ε) (Real.sqrt ε)) ×ˢ (Ioo (-Real.sqrt ε) (Real.sqrt ε))).indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal
      (twoPointProfile ε |p.1| * twoPointProfile ε |p.2| * (max |p.1| |p.2|) ^ α)) p

private theorem continuous_threeScalarIntegrand {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (fun p : ℝ × ℝ =>
      twoPointProfile ε |p.1| * twoPointProfile ε |p.2| * (max |p.1| |p.2|) ^ α) :=
  (((continuous_profile hε hε1).comp continuous_fst.abs).mul
    ((continuous_profile hε hε1).comp continuous_snd.abs)).mul
    ((continuous_fst.abs.max continuous_snd.abs).rpow_const (fun _ => Or.inr hα.le))

private theorem measurable_threeGapEnergyKernel {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) : Measurable (threeGapEnergyKernel α ε) :=
  (continuous_threeScalarIntegrand hα hε hε1).measurable.ennreal_ofReal.indicator
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- The scalar supported Lebesgue integral is exactly the checked signed-box
energy profile, with no Jacobian or symmetry factor lost. -/
theorem lintegral_threeGapEnergyKernel {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (∫⁻ p : ℝ × ℝ, threeGapEnergyKernel α ε p) =
      ENNReal.ofReal (threePointCutoffEnergy α ε) := by
  let S := Ioo (-Real.sqrt ε) (Real.sqrt ε)
  let F := fun p : ℝ × ℝ =>
    twoPointProfile ε |p.1| * twoPointProfile ε |p.2| * (max |p.1| |p.2|) ^ α
  have hc : Continuous F := continuous_threeScalarIntegrand hα hε hε1
  have hi : IntegrableOn F (S ×ˢ S) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hn : ∀ p : ℝ × ℝ, 0 ≤ F p := by
    intro p
    exact mul_nonneg (mul_nonneg (profile_nonneg hε _) (profile_nonneg hε _))
      (Real.rpow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
  change (∫⁻ p : ℝ × ℝ, (S ×ˢ S).indicator (fun p => ENNReal.ofReal (F p)) p) = _
  rw [Measure.volume_eq_prod, lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), setIntegral_prod F hi]
  congr 1
  dsimp only [S, F]
  simp_rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -Real.sqrt ε ≤ Real.sqrt ε by have := Real.sqrt_nonneg ε; linarith)]
  rfl

/-- The source's shifts to the two gaps preserve Lebesgue measure in both
noncentral coordinates. -/
theorem lintegral_triple_gap_shift (r : ℝ) (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ,
      (window r).indicator (fun x => g (x - y, x - z)) x) =
      volume (window r) * ∫⁻ p : ℝ × ℝ, g p := by
  have hslice (x : ℝ) : (∫⁻ y : ℝ, ∫⁻ z : ℝ,
      (window r).indicator (fun x => g (x - y, x - z)) x) =
      (window r).indicator (fun _ => ∫⁻ u : ℝ, ∫⁻ v : ℝ, g (u, v)) x := by
    by_cases hx : x ∈ window r
    · simp only [indicator_of_mem hx]
      have hz (y : ℝ) : (∫⁻ z : ℝ, g (x - y, x - z)) = ∫⁻ v : ℝ, g (x - y, v) :=
        lintegral_sub_left_eq_self (fun v => g (x - y, v)) x
      simp_rw [hz]
      exact lintegral_sub_left_eq_self (fun u => ∫⁻ v : ℝ, g (u, v)) x
    · simp [indicator_of_notMem hx]
  simp_rw [hslice]
  rw [lintegral_indicator (measurableSet_window r), lintegral_const, Measure.restrict_apply_univ,
    ← lintegral_prod g hg.aemeasurable, ← Measure.volume_eq_prod, mul_comm]

/-- On the support of the two edge profiles, the diameter is at most twice
the largest gap from the first particle. -/
theorem diameter3_le_two_max_gap (x y z : ℝ) :
    diameter3 x y z ≤ 2 * max |x - y| |x - z| := by
  have hm : 0 ≤ max |x - y| |x - z| := (abs_nonneg _).trans (le_max_left _ _)
  have hyz : |y - z| ≤ |x - y| + |x - z| := by
    simpa only [abs_sub_comm y x] using abs_sub_le y x z
  unfold diameter3
  apply max_le
  · nlinarith [le_max_left |x-y| |x-z|]
  · apply max_le
    · nlinarith [le_max_right |x-y| |x-z|]
    · nlinarith [le_max_left |x-y| |x-z|, le_max_right |x-y| |x-z|]

/-- The source's scale condition makes all three pair distances less than one. -/
theorem diameter3_lt_one_of_gaps {ε x y z : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hxy : |x - y| < Real.sqrt ε) (hxz : |x - z| < Real.sqrt ε) :
    diameter3 x y z < 1 := by
  have hs : 2 * Real.sqrt ε < 1 := by
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have hm : max |x - y| |x - z| < Real.sqrt ε := max_lt hxy hxz
  exact (diameter3_le_two_max_gap x y z).trans_lt (by linarith)

/-- Local three-point repulsion transfers to the scalar maximum-gap weight,
with the exact factor `2^α` arising from the diameter comparison. -/
theorem threePointCorrelationTest_le {r ε C α : ℝ} {ρ : Tuple 3 → ℝ≥0}
    (hε : 0 < ε) (hε4 : ε < 1 / 4) (hC : 0 ≤ C) (hα : 0 < α)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, ∀ z ∈ window r, diameter3 x y z ≤ 1 →
      (ρ (tripleTuple x y z) : ℝ) ≤ C * (diameter3 x y z) ^ α) (x y z : ℝ) :
    correlationEnergyProfile r ε x y * correlationEnergyProfile r ε x z *
      (ρ (tripleTuple x y z) : ℝ≥0∞) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ α) * (window r).indicator
        (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x := by
  by_cases hxy : x ∈ window r ∧ y ∈ window r ∧ |x - y| < Real.sqrt ε
  · by_cases hxz : x ∈ window r ∧ z ∈ window r ∧ |x - z| < Real.sqrt ε
    · have hm : 0 ≤ max |x - y| |x - z| := (abs_nonneg _).trans (le_max_left _ _)
      have hd : 0 ≤ diameter3 x y z := (abs_nonneg _).trans (le_max_left _ _)
      have hdiam := diameter3_lt_one_of_gaps hε hε4 hxy.2.2 hxz.2.2
      have hpow := Real.rpow_le_rpow hd (diameter3_le_two_max_gap x y z) hα.le
      have hb : (ρ (tripleTuple x y z) : ℝ) ≤
          (C * (2 : ℝ) ^ α) * (max |x - y| |x - z|) ^ α := by
        calc
          _ ≤ C * (diameter3 x y z) ^ α := hρ x hxy.1 y hxy.2.1 z hxz.2.1 hdiam.le
          _ ≤ C * (2 * max |x - y| |x - z|) ^ α := mul_le_mul_of_nonneg_left hpow hC
          _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm]; ring
      have hK : 0 ≤ C * (2 : ℝ) ^ α := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
      have hp1 := profile_nonneg hε |x - y|
      have hp2 := profile_nonneg hε |x - z|
      rw [correlationEnergyProfile, ite_eq_left hxy,
        correlationEnergyProfile, ite_eq_left hxz, indicator_of_mem hxy.1,
        threeGapEnergyKernel, indicator_of_mem
          (show (x - y, x - z) ∈ (Ioo (-Real.sqrt ε) (Real.sqrt ε)) ×ˢ
            (Ioo (-Real.sqrt ε) (Real.sqrt ε)) from ⟨abs_lt.mp hxy.2.2, abs_lt.mp hxz.2.2⟩),
        ← ENNReal.ofReal_mul hp1, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul (mul_nonneg hp1 hp2), ← ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hp1 hp2)
      simpa only [mul_left_comm, mul_assoc] using hh
    · simp [correlationEnergyProfile, hxz]
  · simp [correlationEnergyProfile, hxy]

/-- Source (2.13), as a bound on the actual tuple-space density integral. -/
theorem threePointCorrelationEnergy_le {r ε C α : ℝ} {ρ : Tuple 3 → ℝ≥0}
    (hε : 0 < ε) (hε4 : ε < 1 / 4) (hC : 0 ≤ C) (hα : 0 < α) (hρm : Measurable ρ)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, ∀ z ∈ window r, diameter3 x y z ≤ 1 →
      (ρ (tripleTuple x y z) : ℝ) ≤ C * (diameter3 x y z) ^ α) :
    threePointCorrelationEnergy r ε ρ ≤
      (ENNReal.ofReal (C * (2 : ℝ) ^ α) * volume (window r)) *
        ENNReal.ofReal (threePointCutoffEnergy α ε) := by
  have hε1 : ε < 1 := by linarith
  have hg := measurable_threeGapEnergyKernel hα hε hε1
  rw [threePointCorrelationEnergy,
    lintegral_tuple_three _ (measurable_threePointCorrelationTest r ε hρm)]
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (C * (2 : ℝ) ^ α) *
        (window r).indicator (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      apply lintegral_mono
      intro z
      exact threePointCorrelationTest_le hε hε4 hC hα hρ x y z
    _ = _ := by
      have hi (x y : ℝ) : Measurable (fun z : ℝ =>
          (window r).indicator (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x) := by
        by_cases hx : x ∈ window r
        · simp only [indicator_of_mem hx]
          exact hg.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
        · simp only [indicator_of_notMem hx]
          exact measurable_const
      have hm (x : ℝ) : Measurable (fun p : ℝ × ℝ =>
          (window r).indicator (fun x => threeGapEnergyKernel α ε (x - p.1, x - p.2)) x) := by
        by_cases hx : x ∈ window r
        · simp only [indicator_of_mem hx]
          exact hg.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))
        · simp only [indicator_of_notMem hx]
          exact measurable_const
      have ho : Measurable (fun p : ℝ × ℝ × ℝ =>
          (window r).indicator (fun x => threeGapEnergyKernel α ε (x - p.2.1, x - p.2.2)) p.1) :=
        Measurable.ite ((measurableSet_window r).preimage measurable_fst)
          (hg.comp ((measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
            (measurable_fst.sub (measurable_snd.comp measurable_snd)))) measurable_const
      have hmiddle (x : ℝ) : Measurable (fun y : ℝ => ∫⁻ z : ℝ,
          (window r).indicator (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x) :=
        (hm x).lintegral_prod_right
      have houter : Measurable (fun x : ℝ => ∫⁻ y : ℝ, ∫⁻ z : ℝ,
          (window r).indicator (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x) := by
        have hc : Measurable (fun x : ℝ => ∫⁻ p : ℝ × ℝ,
            (window r).indicator (fun x => threeGapEnergyKernel α ε (x - p.1, x - p.2)) x) :=
          Measurable.lintegral_prod_right
            (f := fun (x : ℝ) (p : ℝ × ℝ) =>
              (window r).indicator (fun x => threeGapEnergyKernel α ε (x - p.1, x - p.2)) x) ho
        have heq : (fun x : ℝ => ∫⁻ p : ℝ × ℝ,
            (window r).indicator (fun x => threeGapEnergyKernel α ε (x - p.1, x - p.2)) x) =
            (fun x : ℝ => ∫⁻ y : ℝ, ∫⁻ z : ℝ,
              (window r).indicator (fun x => threeGapEnergyKernel α ε (x - y, x - z)) x) := by
          funext x
          rw [Measure.volume_eq_prod, lintegral_prod _ (hm x).aemeasurable]
        exact heq ▸ hc
      simp_rw [lintegral_const_mul _ (hi _ _), lintegral_const_mul _ (hmiddle _)]
      rw [lintegral_const_mul _ houter, lintegral_triple_gap_shift r _ hg,
        lintegral_threeGapEnergyKernel hα hε hε1, mul_assoc]

/-- The actual tuple-space three-point density integral in (2.13) vanishes. -/
theorem threePointCorrelationEnergy_tendsto_zero {r C α : ℝ} {ρ : Tuple 3 → ℝ≥0}
    (hC : 0 ≤ C) (hα : 0 < α) (hρm : Measurable ρ)
    (hρ : ∀ x ∈ window r, ∀ y ∈ window r, ∀ z ∈ window r, diameter3 x y z ≤ 1 →
      (ρ (tripleTuple x y z) : ℝ) ≤ C * (diameter3 x y z) ^ α) :
    Tendsto (fun ε => threePointCorrelationEnergy r ε ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun ε => ENNReal.ofReal (threePointCutoffEnergy α ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (threePointCutoffEnergy_tendsto_zero hα)
  have hc : ENNReal.ofReal (C * (2 : ℝ) ^ α) * volume (window r) ≠ ⊤ := by
    apply (ENNReal.mul_lt_top ENNReal.ofReal_lt_top _).ne
    rw [window, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hu := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (C * (2 : ℝ) ^ α) * volume (window r)) ht (Or.inr hc)
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε4
    exact threePointCorrelationEnergy_le hε hε4 hC hα hρm hρ

end
end CollisionNoncollision
