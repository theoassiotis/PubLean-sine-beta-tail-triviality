module

public import SineBetaMom.FiniteOPUCMoments
public import SineBetaMom.FiniteOPUCRegularity
public import SineBetaMom.KNChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Hom.Set

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Polynomial Topology

namespace SineBetaMom

noncomputable def knChartNode {n : ℕ} (x : KNChart n) (i : Fin (n + 1)) : ℂ :=
  unitPoint (knChartAngle x i)

noncomputable def knChartVerblunsky {n : ℕ} (x : KNChart n) (j : ℕ) : ℂ :=
  finiteVerblunsky (knChartNode x) (knChartWeight x) j

/-- The forward map from raw weights and angles to total mass, disk
coefficients and the terminal angle. -/
noncomputable def knSpectralToCoefficient {n : ℕ} (x : KNChart n) : KNChart n
  | .inl _ => ∑ i, knChartWeight x i
  | .inr (.inl (j,a)) => if a = 0 then (knChartVerblunsky x j.val).re else (knChartVerblunsky x j.val).im
  | .inr (.inr _) => (Complex.log (knChartVerblunsky x n)).im

@[simp] theorem knSpectralToCoefficient_mass {n : ℕ} (x : KNChart n) :
    knSpectralToCoefficient x (knMassIndex n) = ∑ i, knChartWeight x i := rfl

@[simp] theorem knSpectralToCoefficient_disk_re {n : ℕ} (x : KNChart n) (j : Fin n) :
    knSpectralToCoefficient x (knDiskIndex j 0) = (knChartVerblunsky x j.val).re := by
  simp [knSpectralToCoefficient, knDiskIndex]

@[simp] theorem knSpectralToCoefficient_disk_im {n : ℕ} (x : KNChart n) (j : Fin n) :
    knSpectralToCoefficient x (knDiskIndex j 1) = (knChartVerblunsky x j.val).im := by
  simp [knSpectralToCoefficient, knDiskIndex, show (1 : Fin 2) ≠ 0 by decide]

@[simp] theorem knSpectralToCoefficient_terminal {n : ℕ} (x : KNChart n) :
    knSpectralToCoefficient x (knTerminalIndex n) = (Complex.log (knChartVerblunsky x n)).im := rfl

/-- A sorted spectral chart with positive raw weights and interior angles
in the principal radian interval. -/
noncomputable def knSortedSpectralChart (n : ℕ) : Set (KNChart n) :=
  {x | (∀ i, 0 < knChartWeight x i) ∧
    (∀ i, knChartAngle x i ∈ Ioo (-Real.pi) Real.pi) ∧ StrictMono (knChartAngle x)}

/-- The domain of the smooth terminal argument coordinate. -/
noncomputable def knSortedSpectralChartSlit (n : ℕ) : Set (KNChart n) :=
  {x | x ∈ knSortedSpectralChart n ∧ knChartVerblunsky x n ≠ -1}

theorem knChartNode_norm {n : ℕ} (x : KNChart n) (i : Fin (n + 1)) :
    ‖knChartNode x i‖ = 1 := norm_unitPoint _

theorem knChartNode_injective {n : ℕ} {x : KNChart n}
    (hθ : ∀ i, knChartAngle x i ∈ angleInterval) (hSort : StrictMono (knChartAngle x)) :
    Function.Injective (knChartNode x) := fun i j h =>
  hSort.injective (unitPoint_injOn (hθ i) (hθ j) h)

theorem knSortedSpectralChart_angleInterval {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) (i : Fin (n + 1)) : knChartAngle x i ∈ angleInterval :=
  ⟨(hx.2.1 i).1.le, (hx.2.1 i).2⟩

theorem knSortedSpectralChart_node_injective {n : ℕ} {x : KNChart n} (hx : x ∈ knSortedSpectralChart n) :
    Function.Injective (knChartNode x) :=
  knChartNode_injective (knSortedSpectralChart_angleInterval hx) hx.2.2

private theorem unitPoint_log_im_eq {a : ℂ} (ha : ‖a‖ = 1) :
    unitPoint (Complex.log a).im = a := by
  have hLog : (Complex.log a).re = 0 := by rw [Complex.log_re, ha, Real.log_one]
  have hLog' : Complex.log a = Complex.I * ((Complex.log a).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hLog]
  rw [unitPoint, ← hLog', Complex.exp_log]
  exact norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)

/-- The chart recovers every coefficient, including its terminal unit-circle
value, by applying the inverse coordinate convention. -/
theorem knChartCoefficient_of_spectral_eq {n : ℕ} (x : KNChart n)
    (hw : ∀ i, 0 < knChartWeight x i) (hz : Function.Injective (knChartNode x))
    {j : ℕ} (hj : j ≤ n) :
    knChartCoefficient (knSpectralToCoefficient x) j = knChartVerblunsky x j := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [knChartCoefficient_terminal, knSpectralToCoefficient_terminal]
    exact unitPoint_log_im_eq (norm_finiteVerblunsky_terminal (Nat.succ_pos _) (knChartNode_norm x) hz hw)
  · rw [show j = (⟨j, hj⟩ : Fin n).val from rfl, knChartCoefficient_disk,
      knSpectralToCoefficient_disk_re, knSpectralToCoefficient_disk_im, mul_comm Complex.I]
    exact Complex.re_add_im _

/-- The two coordinate maps compute the same Laurent moments at the image
of the sorted spectral chart. -/
theorem knCoefficientLaurentMoments_comp_spectral {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) :
    knCoefficientLaurentMoments (knSpectralToCoefficient x) = knSpectralLaurentMoments x := by
  have hw := hx.1
  have hz := knSortedSpectralChart_node_injective hx
  let m := (∑ i, knChartWeight x i : ℝ)
  have hP (j : ℕ) (hj : j ≤ n + 1) :
      atomicPowerMoment (knChartNode x) (knChartWeight x) j =
        (m : ℂ) * szegoMoment (knChartCoefficient (knSpectralToCoefficient x)) j := by
    rw [atomicPowerMoment_eq_mass_mul_szegoMoment (knChartNode_norm x) hz hw j hj]
    congr 1
    apply szegoMoment_agree
    exact fun k hk => (knChartCoefficient_of_spectral_eq x hw hz (by omega : k ≤ n)).symm
  funext i
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · cases u
    change knCoefficientLaurentMoments (knSpectralToCoefficient x) (knMassIndex n) =
      knSpectralLaurentMoments x (knMassIndex n)
    simp [knCoefficientLaurentMoments, knSpectralLaurentMoments, knSpectralToCoefficient, knMassIndex,
      knLaurentExponent, knMomentPosition, Complex.ofReal_sum]
  · by_cases ha : a = 0
    · subst a
      rw [knSpectralLaurentMoments, show (.inr (.inl (j,0)) : KNChartIndex n) = knDiskIndex j 0 from rfl,
        knLaurentExponent_disk_positive, ← Int.natCast_succ]
      simp_rw [zpow_natCast]
      exact (hP (j.val + 1) (by omega)).symm
    · have ha' : a = 1 := by omega
      subst a
      rw [knSpectralLaurentMoments, show (.inr (.inl (j,1)) : KNChartIndex n) = knDiskIndex j 1 from rfl,
        knLaurentExponent_disk_negative, ← Int.natCast_succ]
      change ((m : ℝ) : ℂ) * star (szegoMoment (knChartCoefficient (knSpectralToCoefficient x)) (j.val + 1)) =
        ∑ i, (knChartWeight x i : ℂ) * (knChartNode x i) ^ (-((j.val + 1 : ℕ) : ℤ))
      rw [← atomicPowerMoment_star_eq_zpow_neg (knChartNode_norm x), hP (j.val + 1) (by omega),
        star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  · cases u
    rw [knSpectralLaurentMoments, show (.inr (.inr ()) : KNChartIndex n) = knTerminalIndex n from rfl,
      knLaurentExponent_terminal, ← Int.natCast_succ]
    simp_rw [zpow_natCast]
    exact (hP (n + 1) le_rfl).symm

private theorem node_range_subset_of_polynomial_eq {N : ℕ} {z z' : Fin N → ℂ}
    (hP : (∏ i, (X - C (z i))) = ∏ i, (X - C (z' i))) :
    range z ⊆ range z' := by
  rintro _ ⟨i, rfl⟩
  have hEval := congrArg (Polynomial.eval (z i)) hP
  simp only [eval_prod, eval_sub, eval_X, eval_C] at hEval
  have hL : (∏ j, (z i - z j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hL] at hEval
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hEval.symm
  exact ⟨j, (sub_eq_zero.mp hj).symm⟩

private theorem chart_eq_of_weight_angle_eq {n : ℕ} {x y : KNChart n}
    (hw : knChartWeight x = knChartWeight y) (hθ : knChartAngle x = knChartAngle y) : x = y := by
  funext i
  obtain ⟨⟨j,a⟩, hj⟩ := (knMomentEquiv n).symm.surjective i
  subst i
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · exact congrFun hw j
  · exact congrFun hθ j

/-- Injectivity of the forward chart, allowing the half-open principal angle
interval. The terminal polynomial recovers the sorted angles and the first
moments then recover the weights. -/
theorem knSpectralToCoefficient_eq_implies_eq {n : ℕ} {x y : KNChart n}
    (hxw : ∀ i, 0 < knChartWeight x i) (hyw : ∀ i, 0 < knChartWeight y i)
    (hxθ : ∀ i, knChartAngle x i ∈ angleInterval) (hyθ : ∀ i, knChartAngle y i ∈ angleInterval)
    (hxSort : StrictMono (knChartAngle x)) (hySort : StrictMono (knChartAngle y))
    (he : knSpectralToCoefficient x = knSpectralToCoefficient y) : x = y := by
  have hxz := knChartNode_injective hxθ hxSort
  have hyz := knChartNode_injective hyθ hySort
  have hA (j : ℕ) (hj : j ≤ n) : knChartVerblunsky x j = knChartVerblunsky y j := by
    rw [← knChartCoefficient_of_spectral_eq x hxw hxz hj, he,
      knChartCoefficient_of_spectral_eq y hyw hyz hj]
  have hPair := szegoPolynomialPair_agree (α := knChartVerblunsky x) (γ := knChartVerblunsky y)
    (k := n + 1) (fun j hj => hA j (by omega))
  have hOpuc :
      finiteOPUCPolynomial (knChartNode x) (knChartWeight x) (n + 1) =
        finiteOPUCPolynomial (knChartNode y) (knChartWeight y) (n + 1) := by
    exact congrArg Prod.fst
      ((finiteOPUCPair_eq_szegoPolynomialPair (knChartNode x) (knChartWeight x) (n + 1)).trans
        (hPair.trans (finiteOPUCPair_eq_szegoPolynomialPair (knChartNode y) (knChartWeight y) (n + 1)).symm))
  rw [finiteOPUCPolynomial_terminal (Nat.succ_pos _) (knChartNode_norm x) hxz hxw,
    finiteOPUCPolynomial_terminal (Nat.succ_pos _) (knChartNode_norm y) hyz hyw] at hOpuc
  have hAngles : range (knChartAngle x) = range (knChartAngle y) := by
    apply subset_antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, he⟩ := node_range_subset_of_polynomial_eq hOpuc (mem_range_self i)
      exact ⟨j, unitPoint_injOn (hyθ j) (hxθ i) he⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, he⟩ := node_range_subset_of_polynomial_eq hOpuc.symm (mem_range_self i)
      exact ⟨j, unitPoint_injOn (hxθ j) (hyθ i) he⟩
  have hθEq := hxSort.eq_of_range_eq hySort hAngles
  have hzEq : knChartNode x = knChartNode y := by
    funext i
    exact congrArg unitPoint (congrFun hθEq i)
  have hMass : (∑ i, knChartWeight x i) = ∑ i, knChartWeight y i := congrFun he (knMassIndex n)
  have hMom (j : ℕ) (hj : j < n + 1) :
      atomicPowerMoment (knChartNode x) (knChartWeight x) j =
        atomicPowerMoment (knChartNode y) (knChartWeight y) j := by
    rw [atomicPowerMoment_eq_mass_mul_szegoMoment (knChartNode_norm x) hxz hxw j hj.le,
      atomicPowerMoment_eq_mass_mul_szegoMoment (knChartNode_norm y) hyz hyw j hj.le, hMass]
    congr 1
    exact szegoMoment_agree (fun k hk => hA k (by omega))
  have hwEq : knChartWeight x = knChartWeight y := atomicWeight_eq_of_powerMoments_eq hxz
    (fun j hj => hzEq.symm ▸ hMom j hj)
  exact chart_eq_of_weight_angle_eq hwEq hθEq

theorem knSpectralToCoefficient_injOn_sorted {n : ℕ} :
    InjOn knSpectralToCoefficient (knSortedSpectralChart n) :=
  fun _ hx _ hy he => knSpectralToCoefficient_eq_implies_eq hx.1 hy.1
    (knSortedSpectralChart_angleInterval hx) (knSortedSpectralChart_angleInterval hy) hx.2.2 hy.2.2 he

theorem knSpectralToCoefficient_injOn_slit {n : ℕ} :
    InjOn knSpectralToCoefficient (knSortedSpectralChartSlit n) :=
  knSpectralToCoefficient_injOn_sorted.mono fun _ hx => hx.1

private theorem contDiff_knChartWeight {n : ℕ} {s : WithTop ℕ∞} (i : Fin (n + 1)) :
    ContDiff ℝ s (fun x : KNChart n => knChartWeight x i) := by
  unfold knChartWeight
  fun_prop

private theorem contDiff_knChartAngle {n : ℕ} {s : WithTop ℕ∞} (i : Fin (n + 1)) :
    ContDiff ℝ s (fun x : KNChart n => knChartAngle x i) := by
  unfold knChartAngle
  fun_prop

private theorem contDiff_knChartNode {n : ℕ} {s : WithTop ℕ∞} (i : Fin (n + 1)) :
    ContDiff ℝ s (fun x : KNChart n => knChartNode x i) := by
  unfold knChartNode unitPoint
  have h : ContDiff ℝ s (fun x : KNChart n => (knChartAngle x i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_knChartAngle i)
  fun_prop

theorem measurable_knChartVerblunsky {n : ℕ} (j : ℕ) :
    Measurable (fun x : KNChart n => knChartVerblunsky x j) :=
  measurable_finiteVerblunsky_of_measurable
    (fun i => (contDiff_knChartNode (s := 0) i).continuous.measurable)
    (fun i => (contDiff_knChartWeight (s := 0) i).continuous.measurable) j

theorem measurable_knSpectralToCoefficient {n : ℕ} :
    Measurable (knSpectralToCoefficient (n := n)) := by
  apply Measurable.of_eval
  intro i
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · exact Finset.measurable_fun_sum _ fun i _ => (contDiff_knChartWeight (s := 0) i).continuous.measurable
  · by_cases h : a = 0
    · simp only [knSpectralToCoefficient, ite_eq_left h]
      exact Complex.measurable_re.comp (measurable_knChartVerblunsky (n := n) j.val)
    · simp only [knSpectralToCoefficient, ite_eq_right h]
      exact Complex.measurable_im.comp (measurable_knChartVerblunsky (n := n) j.val)
  · change Measurable (fun x : KNChart n => (Complex.log (knChartVerblunsky x n)).im)
    exact Complex.measurable_im.comp (Complex.measurable_log.comp (measurable_knChartVerblunsky n))

theorem contDiffAt_knChartVerblunsky {n : ℕ} {s : WithTop ℕ∞} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) {j : ℕ} (hj : j ≤ n) :
    ContDiffAt ℝ s (fun y : KNChart n => knChartVerblunsky y j) x :=
  contDiffAt_finiteVerblunsky_of_contDiffAt (fun i => (contDiff_knChartNode i).contDiffAt)
    (fun i => (contDiff_knChartWeight i).contDiffAt) (Nat.lt_succ_of_le hj)
    (knSortedSpectralChart_node_injective hx) hx.1

private theorem unitPoint_pi_eq_neg_one : unitPoint Real.pi = -1 := by
  rw [unitPoint, mul_comm, Complex.exp_pi_mul_I]

theorem knChartVerblunsky_terminal_norm {n : ℕ} {x : KNChart n} (hx : x ∈ knSortedSpectralChart n) :
    ‖knChartVerblunsky x n‖ = 1 :=
  norm_finiteVerblunsky_terminal (Nat.succ_pos _) (knChartNode_norm x)
    (knSortedSpectralChart_node_injective hx) hx.1

theorem knChartVerblunsky_terminal_slit {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChartSlit n) : knChartVerblunsky x n ∈ Complex.slitPlane := by
  have hnorm := knChartVerblunsky_terminal_norm hx.1
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)⟩
  intro he
  have hA := unitPoint_log_im_eq hnorm
  rw [Complex.log_im, he, unitPoint_pi_eq_neg_one] at hA
  exact hx.2 hA.symm

theorem knSpectralToCoefficient_mass_pos {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) : 0 < knSpectralToCoefficient x (knMassIndex n) := by
  rw [knSpectralToCoefficient_mass]
  exact Finset.sum_pos (fun i _ => hx.1 i) Finset.univ_nonempty

theorem knChartVerblunsky_disk_norm_lt {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChart n) (j : Fin n) : ‖knChartVerblunsky x j.val‖ < 1 :=
  norm_finiteVerblunsky_lt_one (knChartNode_norm x) (knSortedSpectralChart_node_injective hx)
    hx.1 (by omega)

theorem knSpectralToCoefficient_terminal_mem_Ioo {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChartSlit n) :
    knSpectralToCoefficient x (knTerminalIndex n) ∈ Ioo (-Real.pi) Real.pi := by
  rw [knSpectralToCoefficient_terminal, Complex.log_im]
  exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne
    (Complex.mem_slitPlane_iff_arg.mp (knChartVerblunsky_terminal_slit hx)).1⟩

/-- The forward chart is smooth on the sorted open chart away from the
terminal argument cut. -/
theorem contDiffAt_knSpectralToCoefficient {n : ℕ} {s : WithTop ℕ∞} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChartSlit n) :
    ContDiffAt ℝ s (knSpectralToCoefficient (n := n)) x := by
  apply contDiffAt_pi.mpr
  intro i
  rcases i with u | ⟨⟨j,a⟩ | u⟩
  · exact ContDiffAt.sum fun i _ => (contDiff_knChartWeight i).contDiffAt
  · have hA := contDiffAt_knChartVerblunsky (s := s) hx.1 j.isLt.le
    by_cases h : a = 0
    · simp only [knSpectralToCoefficient, ite_eq_left h]
      have hR : ContDiffAt ℝ s Complex.re (knChartVerblunsky x j.val) :=
        Complex.reCLM.contDiff.contDiffAt
      exact hR.comp x hA
    · simp only [knSpectralToCoefficient, ite_eq_right h]
      have hI : ContDiffAt ℝ s Complex.im (knChartVerblunsky x j.val) :=
        Complex.imCLM.contDiff.contDiffAt
      exact hI.comp x hA
  · have hA := contDiffAt_knChartVerblunsky (s := s) hx.1 (le_rfl (a := n))
    have hLog : ContDiffAt ℝ s Complex.log (knChartVerblunsky x n) :=
      (Complex.contDiffAt_log (knChartVerblunsky_terminal_slit hx)).restrict_scalars ℝ
    change ContDiffAt ℝ s (fun y : KNChart n => (Complex.log (knChartVerblunsky y n)).im) x
    exact Complex.imCLM.contDiff.contDiffAt.comp x (hLog.comp x hA)

theorem isOpen_knSortedSpectralChart (n : ℕ) : IsOpen (knSortedSpectralChart n) := by
  let W := ⋂ i : Fin (n + 1), {x : KNChart n | 0 < knChartWeight x i}
  let A := ⋂ i : Fin (n + 1), {x : KNChart n | knChartAngle x i ∈ Ioo (-Real.pi) Real.pi}
  let P := {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2}
  let O := ⋂ p : P, {x : KNChart n | knChartAngle x p.1.1 < knChartAngle x p.1.2}
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (contDiff_knChartWeight (s := 0) i).continuous
  have hA : IsOpen A := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (contDiff_knChartAngle (s := 0) i).continuous
  have hO : IsOpen O := isOpen_iInter_of_finite fun p =>
    isOpen_lt (contDiff_knChartAngle (s := 0) p.1.1).continuous
      (contDiff_knChartAngle (s := 0) p.1.2).continuous
  have hEq : knSortedSpectralChart n = W ∩ A ∩ O := by
    ext x
    simp only [knSortedSpectralChart, mem_ofPred_eq, W, A, O, mem_iInter, mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, fun p => h.2.2 p.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2, fun i j hij => h.2 ⟨(i,j), hij⟩⟩
  rw [hEq]
  exact (hW.inter hA).inter hO

theorem isOpen_knSortedSpectralChartSlit (n : ℕ) : IsOpen (knSortedSpectralChartSlit n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hS := (isOpen_knSortedSpectralChart n).mem_nhds hx.1
  have hCont := (contDiffAt_knChartVerblunsky (s := 0) hx.1 (le_rfl (a := n))).continuousAt
  have hB : ∀ᶠ y in 𝓝 x, knChartVerblunsky y n ≠ -1 :=
    hCont.eventually ((isOpen_ne (x := (-1 : ℂ))).mem_nhds hx.2)
  exact inter_mem hS hB

theorem differentiableAt_knSpectralToCoefficient {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChartSlit n) :
    DifferentiableAt ℝ (knSpectralToCoefficient (n := n)) x :=
  (contDiffAt_knSpectralToCoefficient (s := 1) hx).differentiableAt one_ne_zero

end SineBetaMom

end
