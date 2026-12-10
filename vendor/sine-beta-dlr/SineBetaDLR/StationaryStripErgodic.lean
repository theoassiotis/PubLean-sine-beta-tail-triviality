module

public import SineBetaDLR.DiscreteEnergyRadii
public import SineBetaDLR.StationaryFieldAverages
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {Ω : Type*}

/-- Maximum of zero and the first finite orbit sums, evaluated recursively
from the first iterate. -/
private def orbitSumMaximum (T : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (f x + orbitSumMaximum T f n (T x))

private theorem orbitSumMaximum_nonneg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ orbitSumMaximum T f n x := by
  cases n <;> simp [orbitSumMaximum]

private theorem orbitSumMaximum_monotone (T : Ω → Ω) (f : Ω → ℝ) :
    Monotone (orbitSumMaximum T f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun x => orbitSumMaximum_nonneg T f 1 x
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

private theorem birkhoffSum_le_orbitSumMaximum (T : Ω → Ω) (f : Ω → ℝ)
    (n : ℕ) (x : Ω) : birkhoffSum T f n x ≤ orbitSumMaximum T f n x := by
  induction n generalizing x with
  | zero => simp [orbitSumMaximum]
  | succ n ih =>
    rw [birkhoffSum_succ_apply', orbitSumMaximum]
    exact le_max_of_le_right (add_le_add_right (ih (T x)) _)

variable [MeasurableSpace Ω]

private theorem measurable_orbitSumMaximum {T : Ω → Ω} (hT : Measurable T)
    {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) : Measurable (orbitSumMaximum T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

private theorem integrable_orbitSumMaximum {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (orbitSumMaximum T f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero Ω ℝ μ).sup (hf.add (hT.integrable_comp_of_integrable ih))

omit [MeasurableSpace Ω] in
private theorem orbitSumMaximum_sub_comp_le_indicator (T : Ω → Ω) (f : Ω → ℝ)
    (n : ℕ) (x : Ω) :
    orbitSumMaximum T f n x - orbitSumMaximum T f n (T x) ≤
      {y | 0 < orbitSumMaximum T f n y}.indicator f x := by
  by_cases hx : x ∈ {y | 0 < orbitSumMaximum T f n y}
  · rw [indicator_of_mem hx]
    cases n with
    | zero => exact (lt_irrefl 0 (show 0 < (0 : ℝ) from hx)).elim
    | succ n =>
      have hPos : 0 < f x + orbitSumMaximum T f n (T x) := by
        simpa only [mem_ofPred_eq, orbitSumMaximum, lt_max_iff, lt_irrefl, false_or] using hx
      rw [orbitSumMaximum, max_eq_right hPos.le]
      have h := orbitSumMaximum_monotone T f (Nat.le_succ n) (T x)
      linarith
  · rw [indicator_of_notMem hx]
    have hPos : orbitSumMaximum T f n x ≤ 0 := le_of_not_gt hx
    linarith [orbitSumMaximum_nonneg T f n (T x)]

/-- The maximal ergodic inequality in the full-measure case used below.
If some finite orbit sum of `f` is positive almost surely, its integral
is nonnegative. -/
theorem integral_nonneg_of_ae_exists_pos_birkhoffSum {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Measurable f) (hi : Integrable f μ)
    (hPos : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum T f n x) :
    0 ≤ ∫ x, f x ∂μ := by
  let E := fun n => {x | 0 < orbitSumMaximum T f n x}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (measurable_orbitSumMaximum hT.measurable hf n)
  let F := fun n => (E n).indicator f
  have hF (n : ℕ) : Measurable (F n) := hf.indicator (hE n)
  have hI (n : ℕ) : 0 ≤ ∫ x, F n x ∂μ := by
    let s := orbitSumMaximum T f n
    have hs : Measurable s := measurable_orbitSumMaximum hT.measurable hf n
    have hsi : Integrable s μ := integrable_orbitSumMaximum hT hi n
    have hsc : Integrable (fun x => s (T x)) μ := hT.integrable_comp_of_integrable hsi
    have hEq : (∫ x, s (T x) ∂μ) = ∫ x, s x ∂μ := by
      rw [← integral_map hT.measurable.aemeasurable hs.aestronglyMeasurable, hT.map_eq]
    have hZero : (∫ x, s x - s (T x) ∂μ) = 0 := by
      rw [integral_sub hsi hsc, hEq, sub_self]
    rw [← hZero]
    exact integral_mono (hsi.sub hsc) (hi.indicator (hE n)) (orbitSumMaximum_sub_comp_le_indicator T f n)
  have hLim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    · exact Eventually.of_forall (fun n => (hF n).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (fun x => by
        by_cases hx : x ∈ E n
        · rw [show F n x = f x from indicator_of_mem hx _]
        · rw [show F n x = 0 from indicator_of_notMem hx _]
          simp))
    · exact hi.norm
    · filter_upwards [hPos] with x hx
      obtain ⟨n, hn⟩ := hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      have hxE : x ∈ E m := hn.trans_le ((birkhoffSum_le_orbitSumMaximum T f n x).trans
        (orbitSumMaximum_monotone T f hm x))
      exact (indicator_of_mem hxE f).symm
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLim hI


/-- The nonnegative orbit average. Index zero has value zero. -/
def nonnegativeOrbitAverage (T : Ω → Ω) (g : Ω → ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  birkhoffSum T g n x / (n : ℝ≥0∞)

theorem measurable_nonnegativeOrbitAverage {T : Ω → Ω} (hT : Measurable T)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (nonnegativeOrbitAverage T g n) := by
  apply Measurable.div _ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ => hg.comp (hT.iterate i)

omit [MeasurableSpace Ω] in
private theorem limsup_mul_of_tendsto_one {u v : ℕ → ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 1)) :
    limsup (fun n => u n * v n) atTop = limsup u atTop := by
  change limsup (u * v) atTop = _
  apply le_antisymm
  · have h₁ : limsup v atTop ≠ ∞ := by rw [hv.limsup_eq]; simp
    have h₂ : limsup v atTop ≠ 0 := by rw [hv.limsup_eq]; simp
    simpa only [hv.limsup_eq, mul_one] using
      (ENNReal.limsup_mul_le' (u := u) (v := v) (Or.inr h₁) (Or.inr h₂))
  · simpa only [hv.liminf_eq, mul_one] using
      (ENNReal.le_limsup_mul (u := u) (v := v) (f := atTop))

omit [MeasurableSpace Ω] in
private theorem limsup_nonnegativeOrbitAverage_comp_eq (T : Ω → Ω) (g : Ω → ℝ≥0∞)
    (x : Ω) (hx : g x ≠ ∞) :
    limsup (fun n => nonnegativeOrbitAverage T g n (T x)) atTop =
      limsup (fun n => nonnegativeOrbitAverage T g n x) atTop := by
  let a := fun n => nonnegativeOrbitAverage T g n x
  let a' := fun n => nonnegativeOrbitAverage T g n (T x)
  let r := fun n : ℕ => 1 + (n : ℝ≥0∞)⁻¹
  let d := fun n : ℕ => g x / (n : ℝ≥0∞)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add ENNReal.tendsto_inv_nat_nhds_zero
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht := ((ENNReal.continuous_mul_const hx).tendsto (0 : ℝ≥0∞)).comp
      ENNReal.tendsto_inv_nat_nhds_zero
    change Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * g x) atTop
      (𝓝 ((0 : ℝ≥0∞) * g x)) at ht
    rw [zero_mul] at ht
    simpa only [d, ENNReal.div_eq_inv_mul] using ht
  have he : (fun n => d n + a' n) =ᶠ[atTop] (fun n => a (n + 1) * r n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hnTop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hn₁₀ : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hn₁Top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hrat : r n = ((n + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
      dsimp only [r]
      rw [Nat.cast_add, Nat.cast_one, add_mul, ENNReal.mul_inv_cancel hn₀ hnTop, one_mul]
    symm
    calc
      a (n + 1) * r n =
          (a (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by
            rw [hrat, mul_assoc]
      _ = birkhoffSum T g (n + 1) x * (n : ℝ≥0∞)⁻¹ := by
          have hcancel : a (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞) = birkhoffSum T g (n + 1) x :=
            ENNReal.div_mul_cancel hn₁₀ hn₁Top
          rw [hcancel]
      _ = d n + a' n := by
          rw [show d n + a' n = g x / (n : ℝ≥0∞) + birkhoffSum T g n (T x) / (n : ℝ≥0∞) from rfl,
            ENNReal.div_add_div_same, ← birkhoffSum_succ_apply', div_eq_mul_inv]
  change limsup a' atTop = limsup a atTop
  calc
    limsup a' atTop = limsup (d + a') atTop := (ENNReal.limsup_add_of_left_tendsto_zero hd a').symm
    _ = limsup (fun n => a (n + 1) * r n) atTop := limsup_congr he
    _ = limsup (fun n => a (n + 1)) atTop := limsup_mul_of_tendsto_one hr
    _ = limsup a atTop := limsup_nat_add _ _

/-- Upper expectation for the limsup of nonnegative time averages on a
probability space. The proof only needs the maximal inequality, applied
to the observable minus a truncated invariant limsup. -/
theorem lintegral_limsup_nonnegativeOrbitAverage_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hInt : (∫⁻ x, g x ∂μ) ≠ ∞) :
    (∫⁻ x, limsup (fun n => nonnegativeOrbitAverage T g n x) atTop ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  let L : Ω → ℝ≥0∞ := fun x => limsup (fun n => nonnegativeOrbitAverage T g n x) atTop
  have hL : Measurable L := Measurable.limsup (measurable_nonnegativeOrbitAverage hT.measurable hg)
  have hFin : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg.aemeasurable hInt
  have hOrbitFin : ∀ᵐ x ∂μ, ∀ i : ℕ, g (T^[i] x) < ∞ :=
    ae_all_iff.mpr fun i => (hT.iterate i).quasiMeasurePreserving.ae hFin
  have hReal : Integrable (fun x => (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable hInt
  have hCap (m : ℕ) : (∫⁻ x, L x ⊓ (m : ℝ≥0∞) ∂μ) ≤ ∫⁻ x, g x ∂μ := by
    let c := fun x => L x ⊓ (m : ℝ≥0∞)
    let a := fun x => (c x).toReal
    have hc : Measurable c := hL.min measurable_const
    have ha : Measurable a := hc.ennreal_toReal
    have hcFin (x : Ω) : c x < ∞ := lt_of_le_of_lt inf_le_right (ENNReal.natCast_lt_top _)
    have haInt : Integrable a μ := by
      apply integrable_toReal_of_lintegral_ne_top hc.aemeasurable
      exact ((lintegral_mono (f := c) (g := fun _ => (m : ℝ≥0∞)) fun _ => inf_le_right).trans_lt
        (by simp)).ne
    have hCapReal : (∫ x, a x ∂μ) ≤ ∫ x, (g x).toReal ∂μ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let b := fun x => a x - ε
      let f := fun x => (g x).toReal - b x
      have hb : Measurable b := ha.sub_const ε
      have hbInt : Integrable b μ := haInt.sub (integrable_const ε)
      have hPos : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum T f n x := by
        filter_upwards [hOrbitFin] with x hx
        have hInv : ∀ i : ℕ, b (T^[i] x) = b x := by
          intro i
          induction i with
          | zero => rfl
          | succ i ih =>
            have hh : L (T (T^[i] x)) = L (T^[i] x) :=
              limsup_nonnegativeOrbitAverage_comp_eq T g _ (hx i).ne
            rw [Function.iterate_succ_apply']
            exact (congrArg (fun q : ℝ≥0∞ => (q ⊓ (m : ℝ≥0∞)).toReal - ε) hh).trans ih
        by_cases hNeg : b x < 0
        · refine ⟨1, ?_⟩
          rw [birkhoffSum_one_apply]
          exact sub_pos.mpr (hNeg.trans_le ENNReal.toReal_nonneg)
        · have hb0 : 0 ≤ b x := le_of_not_gt hNeg
          have ha0 : 0 < a x := by
            change 0 ≤ a x - ε at hb0
            linarith
          have hlt : ENNReal.ofReal (b x) < L x := by
            calc
              _ < ENNReal.ofReal (a x) := (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by
                dsimp only [b]
                linarith)
              _ = c x := ENNReal.ofReal_toReal (hcFin x).ne
              _ ≤ L x := inf_le_left
          obtain ⟨n, hn, hn0⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
            (eventually_gt_atTop (0 : ℕ))).exists
          have hSFin : birkhoffSum T g n x ≠ ∞ := by
            unfold birkhoffSum
            exact ENNReal.sum_ne_top.mpr fun i _ => (hx i).ne
          have hAFin : nonnegativeOrbitAverage T g n x ≠ ∞ :=
            ENNReal.div_ne_top hSFin (by exact_mod_cast hn0.ne')
          have hnReal : b x < (nonnegativeOrbitAverage T g n x).toReal :=
            (ENNReal.ofReal_lt_iff_lt_toReal hb0 hAFin).mp hn
          have hPosn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
          rw [nonnegativeOrbitAverage, ENNReal.toReal_div, ENNReal.toReal_natCast,
            birkhoffSum, ENNReal.toReal_sum (fun i _ => (hx i).ne)] at hnReal
          refine ⟨n, ?_⟩
          have hnSum := (lt_div_iff₀ hPosn).mp hnReal
          have hB : (∑ i ∈ Finset.range n, b (T^[i] x)) = (n : ℝ) * b x := by
            simp [hInv, nsmul_eq_mul]
          unfold birkhoffSum f
          rw [Finset.sum_sub_distrib, hB]
          linarith
      have hMean := integral_nonneg_of_ae_exists_pos_birkhoffSum hT
        (hg.ennreal_toReal.sub hb) (hReal.sub hbInt) hPos
      change 0 ≤ ∫ x, (g x).toReal - b x ∂μ at hMean
      rw [integral_sub hReal hbInt] at hMean
      have hbEq : (∫ x, b x ∂μ) = (∫ x, a x ∂μ) - ε := by
        rw [show b = (fun x => a x - ε) from rfl, integral_sub haInt (integrable_const ε)]
        simp
      rw [hbEq] at hMean
      linarith
    rw [← ENNReal.toReal_le_toReal (by
      apply ne_of_lt
      exact (lintegral_mono (f := c) (g := fun _ => (m : ℝ≥0∞)) fun _ => inf_le_right).trans_lt
        (by simp)) hInt,
      ← integral_toReal hc.aemeasurable (ae_of_all _ hcFin), ← integral_toReal hg.aemeasurable hFin]
    exact hCapReal
  have hSup : L = fun x => ⨆ m : ℕ, L x ⊓ (m : ℝ≥0∞) := by
    funext x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  change (∫⁻ x, L x ∂μ) ≤ _
  rw [hSup, lintegral_iSup (fun m => hL.min measurable_const)]
  · exact iSup_le hCap
  · intro a b hab x
    exact inf_le_inf_left _ (Nat.cast_le.mpr hab)



private theorem ennreal_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  by_contra! h
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_add_lt_of_add_lt h
  have he : ∀ᶠ n in atTop, u n + v n ≤ a + b := by
    filter_upwards [eventually_lt_of_limsup_lt ha, eventually_lt_of_limsup_lt hb]
      with n hu hv
    exact add_le_add hu.le hv.le
  exact hab.not_ge (limsup_le_of_le (by isBoundedDefault) he)

/-- Mean of the forward cells based at `x` and the backward cells
starting at `S x`. Together they cover a symmetric half-open window. -/
def symmetricOrbitAverage (T S : Ω → Ω) (g : Ω → ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (nonnegativeOrbitAverage T g n x +
    nonnegativeOrbitAverage S (g ∘ S) n x)

/-- Upper expectation for the discrete symmetric-strip limsup. The two
shifts need only preserve the law. Their inverse relation is used in
applications to identify their orbit sums with adjacent cells. -/
theorem lintegral_limsup_symmetricOrbitAverage_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T S : Ω → Ω} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (hInt : (∫⁻ x, g x ∂μ) ≠ ∞) :
    (∫⁻ x, limsup (fun n => symmetricOrbitAverage T S g n x) atTop ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  let A := fun x => limsup (fun n => nonnegativeOrbitAverage T g n x) atTop
  let B := fun x => limsup (fun n => nonnegativeOrbitAverage S (g ∘ S) n x) atTop
  have hA : Measurable A := Measurable.limsup (measurable_nonnegativeOrbitAverage hT.measurable hg)
  have hB : Measurable B := Measurable.limsup
    (measurable_nonnegativeOrbitAverage hS.measurable (hg.comp hS.measurable))
  have hComp : (∫⁻ x, (g ∘ S) x ∂μ) = ∫⁻ x, g x ∂μ := hS.lintegral_comp hg
  have hABound : (∫⁻ x, A x ∂μ) ≤ ∫⁻ x, g x ∂μ :=
    lintegral_limsup_nonnegativeOrbitAverage_le hT hg hInt
  have hBBound : (∫⁻ x, B x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
    rw [← hComp]
    exact lintegral_limsup_nonnegativeOrbitAverage_le hS (hg.comp hS.measurable) (hComp.trans_ne hInt)
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞)⁻¹ * (A x + B x) ∂μ := by
      apply lintegral_mono
      intro x
      have hTwo : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
      change limsup (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ * (nonnegativeOrbitAverage T g n x +
        nonnegativeOrbitAverage S (g ∘ S) n x)) atTop ≤ _
      rw [ENNReal.limsup_const_mul_of_ne_top hTwo]
      exact mul_le_mul' le_rfl (ennreal_limsup_add_le _ _)
    _ = (2 : ℝ≥0∞)⁻¹ * ((∫⁻ x, A x ∂μ) + (∫⁻ x, B x ∂μ)) := by
      have hAB : Measurable (fun x => A x + B x) := hA.add hB
      rw [lintegral_const_mul _ hAB, lintegral_add_left hA]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ((∫⁻ x, g x ∂μ) + (∫⁻ x, g x ∂μ)) :=
      mul_le_mul' le_rfl (add_le_add hABound hBBound)
    _ = _ := by
      rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]



private theorem measurable_horizontalProjection : Measurable (fun X : Plane => X 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable

private theorem volume_verticalLine (r : ℝ) : (volume : Measure Plane) {X | X 0 = r} = 0 := by
  have hs : MeasurableSet {X : Plane | X 0 = r} :=
    measurableSet_eq_fun measurable_horizontalProjection measurable_const
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) (Function.eval 0 ⁻¹' {r}) = 0
  exact Measure.pi_eval_preimage_null _ (measure_singleton r)

/-- Nonnegative planar mass in the half-open horizontal cell `[a,b)`. -/
def horizontalCellMass (F : Ω × Plane → ℝ≥0∞) (x : Ω) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ X in {X : Plane | X 0 ∈ Ico a b}, F (x, X)

theorem measurable_horizontalCellMass {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (a b : ℝ) : Measurable (fun x => horizontalCellMass F x a b) :=
  hF.lintegral_prod_right' (ν := volume.restrict {X : Plane | X 0 ∈ Ico a b})

omit [MeasurableSpace Ω] in
/-- Adjacent half-open cell masses add to the mass of their union. -/
theorem horizontalCellMass_join (F : Ω × Plane → ℝ≥0∞) (x : Ω)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    horizontalCellMass F x a b + horizontalCellMass F x b c = horizontalCellMass F x a c := by
  let f : Plane → ℝ := fun X => X 0
  simp only [horizontalCellMass]
  change (∫⁻ X in f ⁻¹' Ico a b, F (x, X)) + (∫⁻ X in f ⁻¹' Ico b c, F (x, X)) =
    ∫⁻ X in f ⁻¹' Ico a c, F (x, X)
  rw [← lintegral_union (measurableSet_Ico.preimage measurable_horizontalProjection)
    (Ico_disjoint_Ico_same.preimage f), ← preimage_union, Ico_union_Ico_eq_Ico hab hbc]

omit [MeasurableSpace Ω] in
/-- Removing the right boundary of a closed strip preserves its planar integral. -/
theorem lintegral_closedStrip_eq_horizontalCellMass (F : Ω × Plane → ℝ≥0∞)
    (x : Ω) (R : ℝ) :
    (∫⁻ X in strip R, F (x, X)) = horizontalCellMass F x (-R) R := by
  have h : ∀ᵐ X : Plane ∂volume, X 0 ≠ R := by
    rw [ae_iff]
    simpa only [not_not] using volume_verticalLine R
  apply setLIntegral_congr
  filter_upwards [h] with X hx
  change (X 0 ∈ Icc (-R) R) = (X 0 ∈ Ico (-R) R)
  simp only [mem_Icc, mem_Ico, le_iff_lt_or_eq, hx, or_false]

/-- The planar mass in the literal symmetric strip, divided by its length
at positive radii. -/
def closedStripAverage (F : Ω × Plane → ℝ≥0∞) (R : ℝ) (x : Ω) : ℝ≥0∞ :=
  (ENNReal.ofReal R)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ∫⁻ X in strip R, F (x, X))

omit [MeasurableSpace Ω] in
theorem limsup_closedStripAverage_eq_natCast (F : Ω × Plane → ℝ≥0∞) (x : Ω) :
    limsup (fun R : ℝ => closedStripAverage F R x) atTop =
      limsup (fun n : ℕ => closedStripAverage F (n : ℝ) x) atTop := by
  apply limsup_normalized_monotone_natCast
  intro R S hRS
  exact mul_le_mul' le_rfl (lintegral_mono_set fun X hX =>
    ⟨(neg_le_neg hRS).trans hX.1, hX.2.trans hRS⟩)

theorem measurable_limsup_closedStripAverage {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => limsup (fun R : ℝ => closedStripAverage F R x) atTop) := by
  simp_rw [limsup_closedStripAverage_eq_natCast]
  apply Measurable.limsup
  intro n
  exact ((hF.lintegral_prod_right' (ν := volume.restrict (strip (n : ℝ)))).const_mul _).const_mul _

/-- A stationary nonnegative planar observable has expected upper
symmetric-strip density at most its expected mass in a unit cell.
The two orbit hypotheses identify exactly the half-open cells of the
positive and negative halves. Endpoints of the closed strip are null
for planar volume. -/
theorem lintegral_limsup_closedStripAverage_le_of_cellCovariance
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T S : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (hInt : (∫⁻ x, horizontalCellMass F x 0 1 ∂μ) ≠ ∞)
    (hPlus : ∀ᵐ x ∂μ, ∀ j : ℕ,
      horizontalCellMass F (T^[j] x) 0 1 = horizontalCellMass F x (j : ℝ) ((j : ℝ) + 1))
    (hMinus : ∀ᵐ x ∂μ, ∀ j : ℕ,
      horizontalCellMass F (S (S^[j] x)) 0 1 =
        horizontalCellMass F x (-((j : ℝ) + 1)) (-(j : ℝ))) :
    (∫⁻ x, limsup (fun R : ℝ => closedStripAverage F R x) atTop ∂μ) ≤
      ∫⁻ x, horizontalCellMass F x 0 1 ∂μ := by
  let g := fun x => horizontalCellMass F x 0 1
  have hg : Measurable g := measurable_horizontalCellMass hF 0 1
  apply le_trans _ (lintegral_limsup_symmetricOrbitAverage_le hT hS hg hInt)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hPlus, hMinus] with x hxp hxm
  rw [limsup_closedStripAverage_eq_natCast]
  have hp (n : ℕ) : birkhoffSum T g n x = horizontalCellMass F x 0 (n : ℝ) := by
    induction n with
    | zero => simp [horizontalCellMass]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, Nat.cast_succ]
      change horizontalCellMass F x 0 (n : ℝ) + horizontalCellMass F (T^[n] x) 0 1 = _
      rw [hxp n, horizontalCellMass_join F x (Nat.cast_nonneg _) (by linarith)]
  have hm (n : ℕ) : birkhoffSum S (g ∘ S) n x = horizontalCellMass F x (-(n : ℝ)) 0 := by
    induction n with
    | zero => simp [horizontalCellMass]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, Nat.cast_succ]
      change horizontalCellMass F x (-(n : ℝ)) 0 + horizontalCellMass F (S (S^[n] x)) 0 1 = _
      rw [hxm n, add_comm, horizontalCellMass_join F x (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg _))]
  apply limsup_congr (Eventually.of_forall fun n => ?_)
  unfold closedStripAverage
  rw [lintegral_closedStrip_eq_horizontalCellMass F x, ENNReal.ofReal_natCast]
  simp only [symmetricOrbitAverage, nonnegativeOrbitAverage, hp n, hm n]
  rw [ENNReal.div_add_div_same, add_comm (horizontalCellMass F x 0 (n : ℝ)),
    horizontalCellMass_join F x (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
    ENNReal.div_eq_inv_mul]
  ac_rfl



omit [MeasurableSpace Ω] in
theorem closedStripAverage_eq_length {F : Ω × Plane → ℝ≥0∞} {R : ℝ}
    (hR : 0 < R) (x : Ω) :
    closedStripAverage F R x = (ENNReal.ofReal (2 * R))⁻¹ * ∫⁻ X in strip R, F (x, X) := by
  have h₂ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [closedStripAverage, h₂, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hR,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * R), mul_inv_rev]

/-- The horizontal translation conjugates cell integration on every
volume-a.e. pair of covariant sections. -/
theorem horizontalCellMass_shift_eq {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (t a b : ℝ) {x y : Ω}
    (hEq : (fun X : Plane => F (y, X)) =ᵐ[volume] fun X => F (x, X + onAxis t)) :
    horizontalCellMass F y a b = horizontalCellMass F x (a + t) (b + t) := by
  let U := {X : Plane | X 0 ∈ Ico a b}
  let V := {X : Plane | X 0 ∈ Ico (a + t) (b + t)}
  have hV : MeasurableSet V := measurableSet_Ico.preimage measurable_horizontalProjection
  have hFₓ : Measurable (fun X : Plane => F (x, X)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hPre : (fun X : Plane => X + onAxis t) ⁻¹' V = U := by
    ext X
    change X 0 + t ∈ Ico (a + t) (b + t) ↔ X 0 ∈ Ico a b
    simp only [mem_Ico, add_le_add_iff_right, add_lt_add_iff_right]
  calc
    _ = ∫⁻ X in U, F (x, X + onAxis t) := lintegral_congr_ae (ae_restrict_of_ae hEq)
    _ = _ := by
      have hh := (measurePreserving_add_right (volume : Measure Plane) (onAxis t)).setLIntegral_comp_preimage
        hV hFₓ
      rw [hPre] at hh
      exact hh

/-- Integer shifts preserving the law and integer product-a.e. covariance
suffice for the real-radii upper expectation. -/
theorem lintegral_limsup_closedStripAverage_le_of_integerShifts
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (act : ℤ → Ω → Ω) (hMeas : ∀ j, Measurable (act j))
    (hZero : ∀ x, act 0 x = x) (hAdd : ∀ s t x, act s (act t x) = act (s + t) x)
    (hStat : ∀ j, μ.map (act j) = μ)
    {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (hCov : ∀ j : ℤ, ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      F (act j p.1, p.2) = F (p.1, p.2 + onAxis (j : ℝ)))
    (hInt : (∫⁻ x, horizontalCellMass F x 0 1 ∂μ) ≠ ∞) :
    (∫⁻ x, limsup (fun R : ℝ => closedStripAverage F R x) atTop ∂μ) ≤
      ∫⁻ x, horizontalCellMass F x 0 1 ∂μ := by
  have hIter (t : ℤ) (j : ℕ) (x : Ω) : (act t)^[j] x = act ((j : ℤ) * t) x := by
    induction j with
    | zero => simp [hZero]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hAdd, Nat.cast_succ]
      congr 1
      ring
  have hTranslate (t : ℤ) : ∀ᵐ x ∂μ,
      horizontalCellMass F (act t x) 0 1 = horizontalCellMass F x (t : ℝ) ((t : ℝ) + 1) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hCov t)] with x hx
    simpa only [zero_add, add_comm (1 : ℝ)] using horizontalCellMass_shift_eq hF (t : ℝ) 0 1 hx
  have hPlusLaw : MeasurePreserving (act 1) μ μ := ⟨hMeas 1, hStat 1⟩
  have hMinusLaw : MeasurePreserving (act (-1)) μ μ := ⟨hMeas (-1), hStat (-1)⟩
  apply lintegral_limsup_closedStripAverage_le_of_cellCovariance hPlusLaw hMinusLaw hF hInt
  · apply ae_all_iff.mpr
    intro j
    filter_upwards [hTranslate (j : ℤ)] with x hx
    simpa only [hIter, mul_one, Int.cast_natCast] using hx
  · apply ae_all_iff.mpr
    intro j
    filter_upwards [hTranslate (-((j : ℤ) + 1))] with x hx
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] at hx
    rw [hIter, hAdd, show -1 + (j : ℤ) * -1 = -((j : ℤ) + 1) by ring]
    rw [show -(j : ℝ) = -((j : ℝ) + 1) + 1 by ring]
    exact hx

/-- The real horizontal action needs only integer stationarity and integer
product-a.e. covariance to control the real-radii upper expectation. -/
theorem lintegral_limsup_closedStripAverage_le_of_horizontalAction
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : StationaryFieldAverages.HorizontalAction Ω)
    (hStat : ∀ j : ℤ, μ.map (A.act (j : ℝ)) = μ)
    {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (hCov : ∀ j : ℤ, ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      F (A.act (j : ℝ) p.1, p.2) = F (p.1, p.2 + onAxis (j : ℝ)))
    (hInt : (∫⁻ x, horizontalCellMass F x 0 1 ∂μ) ≠ ∞) :
    (∫⁻ x, limsup (fun R : ℝ => closedStripAverage F R x) atTop ∂μ) ≤
      ∫⁻ x, horizontalCellMass F x 0 1 ∂μ :=
  lintegral_limsup_closedStripAverage_le_of_integerShifts (fun j => A.act (j : ℝ))
    (fun _ => A.measurable_fixed _) (fun x => by simpa only [Int.cast_zero] using A.zero_act x)
    (fun s t x => by simpa only [Int.cast_add] using A.add_act (s : ℝ) (t : ℝ) x)
    hStat hF hCov hInt


end

end SineBetaDLR

end
