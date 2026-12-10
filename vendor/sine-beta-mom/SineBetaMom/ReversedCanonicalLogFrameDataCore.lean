module

public import SineBetaMom.ReversedCanonicalPhase
public import SineBetaMom.ReversedCanonicalStochasticDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Matrix Topology

namespace SineBetaMom

/-- The physical time associated with the nonpositive logarithmic clock. -/
noncomputable def reversedCanonicalLogFrameClock (β t : ℝ) : ℝ := Real.exp (β*t/4)

theorem reversedCanonicalLogFrameClock_mem {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    reversedCanonicalLogFrameClock β t ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ.le ht) (by norm_num))⟩

theorem monotone_reversedCanonicalLogFrameClock {β : ℝ} (hβ : 0 ≤ β) :
    Monotone (reversedCanonicalLogFrameClock β) := by
  intro s t hst
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst hβ) (by norm_num))

theorem continuous_reversedCanonicalLogFrameClock (β : ℝ) :
    Continuous (reversedCanonicalLogFrameClock β) :=
  Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)

theorem hasDerivAt_reversedCanonicalLogFrameClock (β t : ℝ) :
    HasDerivAt (reversedCanonicalLogFrameClock β)
      (β/4*reversedCanonicalLogFrameClock β t) t := by
  have h := (Real.hasDerivAt_exp (β*t/4)).comp t
    (((hasDerivAt_id t).const_mul β).div_const 4)
  change HasDerivAt (fun u : ℝ => Real.exp (β*u/4)) (β/4*Real.exp (β*t/4)) t
  convert h using 1 <;> first | rfl | ring

/-- The continuous canonical solution evaluated at physical time (e^{βt/4}). -/
noncomputable def reversedCanonicalLogFrameSolution {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (β z t : ℝ) : Fin 2 → ℝ :=
  reversedDiracGlobalSolution ha hA z (reversedCanonicalLogFrameClock β t)

/-- The canonical moving frame `(H₀−xH₁,yH₁)` in logarithmic time. -/
noncomputable def reversedCanonicalLogFrameVector {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (β z t : ℝ) : ℝ × ℝ :=
  reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z)
    (reversedCanonicalLogFrameClock β t)

/-- The canonical derivative in logarithmic time before changing to the moving frame. -/
noncomputable def reversedCanonicalLogFrameDerivative {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (β z t : ℝ) : ℝ × ℝ :=
  let u := reversedCanonicalLogFrameClock β t
  let v := diracCanonicalRHS P z u (reversedCanonicalLogFrameSolution ha hA β z t)
  (β/4*u) • (v 0, v 1)

theorem continuousOn_reversedCanonicalLogFrameSolution
    {P : DiracPath} {a β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    ContinuousOn (reversedCanonicalLogFrameSolution ha hA β z) (Iic 0) := by
  have hC := (reversedDiracGlobalSolution_spec ha zero_le_one hA z).2.1.continuousOn
  rw [uIcc_of_le zero_le_one] at hC
  exact hC.comp (continuous_reversedCanonicalLogFrameClock β).continuousOn
    (fun _ ht => ⟨(reversedCanonicalLogFrameClock_mem hβ ht).1.le,
      (reversedCanonicalLogFrameClock_mem hβ ht).2⟩)

theorem continuousOn_reversedCanonicalLogFrameVector
    {P : DiracPath} {a β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    ContinuousOn (reversedCanonicalLogFrameVector ha hA β z) (Iic 0) := by
  have hH := continuousOn_reversedCanonicalLogFrameSolution hβ ha hA z
  have hxlog : ContinuousOn (fun t => P.x (reversedCanonicalLogFrameClock β t)) (Iic 0) := hx.comp (continuous_reversedCanonicalLogFrameClock β).continuousOn
    (fun _ ht => reversedCanonicalLogFrameClock_mem hβ ht)
  have hylog : ContinuousOn (fun t => P.y (reversedCanonicalLogFrameClock β t)) (Iic 0) := hy.comp (continuous_reversedCanonicalLogFrameClock β).continuousOn
    (fun _ ht => reversedCanonicalLogFrameClock_mem hβ ht)
  have h0 := (continuous_apply (0 : Fin 2)).comp_continuousOn hH
  have h1 := (continuous_apply (1 : Fin 2)).comp_continuousOn hH
  exact (h0.sub (hxlog.mul h1)).prodMk (hylog.mul h1)

theorem reversedCanonicalLogFrameVector_ne_zero
    {P : DiracPath} {a β t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (ht : t ≤ 0)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hypos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    reversedCanonicalLogFrameVector ha hA β z t ≠ 0 :=
  reversedCanonicalGlobalFrame_ne_zero ha hx hy hypos hA z
    ⟨reversedCanonicalLogFrameClock β t, (reversedCanonicalLogFrameClock_mem hβ ht).1.le,
      (reversedCanonicalLogFrameClock_mem hβ ht).2⟩

private theorem continuousOn_reversedCanonicalPhysicalRHS
    {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hypos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z : ℝ) (i : Fin 2) :
    ContinuousOn (fun u => (diracCanonicalRHS P z u (reversedDiracGlobalSolution ha hA z u)) i)
      (Ioc (0:ℝ) 1) := by
  let H := reversedDiracGlobalSolution ha hA z
  have hH := (reversedDiracGlobalSolution_spec ha zero_le_one hA z).2.1.continuousOn
  rw [uIcc_of_le zero_le_one] at hH
  have hJ : ContinuousOn H (Ioc (0:ℝ) 1) := hH.mono Ioc_subset_Icc_self
  have h0 := (continuous_apply (0 : Fin 2)).comp_continuousOn hJ
  have h1 := (continuous_apply (1 : Fin 2)).comp_continuousOn hJ
  have h2 : ContinuousOn (fun u => 2*P.y u) (Ioc (0:ℝ) 1) := continuousOn_const.mul hy
  have hne : ∀ u ∈ Ioc (0:ℝ) 1, 2*P.y u ≠ 0 := fun u hu =>
    (mul_pos (by norm_num : (0:ℝ) < 2) (hypos u hu)).ne'
  fin_cases i
  · refine ((((hx.neg.mul h0).add (((hx.pow 2).add (hy.pow 2)).mul h1)).const_mul z).div h2 hne).congr ?_
    intro u hu
    change (diracCanonicalRHS P z u (H u)) 0 = _
    rw [diracCanonicalRHS_eq_components (hypos u hu)]
    rfl
  · refine (((h0.neg.add (hx.mul h1)).const_mul z).div h2 hne).congr ?_
    intro u hu
    change (diracCanonicalRHS P z u (H u)) 1 = _
    rw [diracCanonicalRHS_eq_components (hypos u hu)]
    rfl

theorem continuousOn_reversedCanonicalLogFrameDerivative
    {P : DiracPath} {a β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hypos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    ContinuousOn (reversedCanonicalLogFrameDerivative ha hA β z) (Iic 0) := by
  have hClock : ContinuousOn (reversedCanonicalLogFrameClock β) (Iic 0) :=
    (continuous_reversedCanonicalLogFrameClock β).continuousOn
  have hR (i : Fin 2) := (continuousOn_reversedCanonicalPhysicalRHS ha hx hy hypos hA z i).comp
    hClock (fun _ ht => reversedCanonicalLogFrameClock_mem hβ ht)
  exact (hClock.const_mul (β/4)).smul ((hR 0).prodMk (hR 1))

/-- Exact logarithmic-time increments, including when the right endpoint
is the physical terminal point, follow by interval substitution. -/
theorem reversedCanonicalLogFrameSolution_sub_eq_integral
    {P : DiracPath} {a β s t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hypos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z : ℝ) (hst : s ≤ t) (ht : t ≤ 0) (i : Fin 2) :
    reversedCanonicalLogFrameSolution ha hA β z t i -
      reversedCanonicalLogFrameSolution ha hA β z s i =
      ∫ u in s..t, (![(reversedCanonicalLogFrameDerivative ha hA β z u).1,
        (reversedCanonicalLogFrameDerivative ha hA β z u).2] : Fin 2 → ℝ) i := by
  let H := reversedDiracGlobalSolution ha hA z
  let f := reversedCanonicalLogFrameClock β
  let g (u : ℝ) := (diracCanonicalRHS P z u (H u)) i
  have hfst : f s ≤ f t := monotone_reversedCanonicalLogFrameClock hβ.le hst
  have hfs : f s ∈ Ioc (0:ℝ) 1 := reversedCanonicalLogFrameClock_mem hβ (hst.trans ht)
  have hft : f t ∈ Ioc (0:ℝ) 1 := reversedCanonicalLogFrameClock_mem hβ ht
  have hAC₀ := (reversedDiracGlobalSolution_spec ha zero_le_one hA z).2.1
  have hAC : AbsolutelyContinuousOnInterval H (f s) (f t) := hAC₀.mono (by
    rw [uIcc_of_le hfst, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hfs.1.le hft.2)
  have hD₀ := (reversedDiracGlobalSolution_spec ha zero_le_one hA z).2.2
  have hD : ∀ᵐ u ∂volume, u ∈ uIoc (f s) (f t) →
      HasDerivAt H (diracCanonicalRHS P z u (H u)) u := by
    rw [uIoc_of_le hfst]
    filter_upwards [hD₀, Ioo_ae_eq_Ioc (μ := volume) (a := f s) (b := f t)] with u hu hU hut
    have he := hU.mpr hut
    exact hu ⟨hfs.1.trans he.1, he.2.trans_le hft.2⟩
  have hF : ContinuousOn g (f '' (uIcc s t)) := by
    refine (continuousOn_reversedCanonicalPhysicalRHS ha hx hy hypos hA z i).mono ?_
    rintro v ⟨u, hu, rfl⟩
    rw [uIcc_of_le hst] at hu
    exact reversedCanonicalLogFrameClock_mem hβ (hu.2.trans ht)
  have hChange := intervalIntegral.integral_comp_mul_deriv'
    (fun u _ => hasDerivAt_reversedCanonicalLogFrameClock β u)
    ((continuous_reversedCanonicalLogFrameClock β).const_mul (β/4)).continuousOn hF
  have hFTC : (∫ u in f s..f t, g u) = H (f t) i - H (f s) i :=
    reversedCanonicalStochastic_integral_canonicalRHS hAC hD i
  calc
    _ = ∫ u in f s..f t, g u := hFTC.symm
    _ = ∫ u in s..t, (g ∘ f) u * (β/4*f u) := hChange.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      fin_cases i <;> simp [f, g, H, reversedCanonicalLogFrameDerivative,
        reversedCanonicalLogFrameSolution, smul_eq_mul, mul_comm]

/-- In the same moving frame the logarithmic canonical derivative is
the deterministic spectral drift of the phase equation. -/
theorem reversedCanonicalLogFrameDerivative_in_frame
    {P : DiracPath} {a β t : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ)
    (hy : 0 < P.y (reversedCanonicalLogFrameClock β t)) :
    let u := reversedCanonicalLogFrameClock β t
    let g := reversedCanonicalLogFrameDerivative ha hA β z t
    (g.1-P.x u*g.2,P.y u*g.2) =
      canonicalPhaseReversedDrift β 0 z t (reversedCanonicalLogFrameVector ha hA β z t) := by
  intro u g
  let H := reversedDiracGlobalSolution ha hA z
  let r := diracCanonicalRHS P z u (H u)
  have hFrame := reversedCanonicalStochasticFrame_canonicalRHS hy z H
  have hEq : (g.1-P.x u*g.2,P.y u*g.2) =
      (β/4*u) • (r 0-P.x u*r 1,P.y u*r 1) := by
    apply Prod.ext <;>
      simp [g, r, H, u, reversedCanonicalLogFrameDerivative, reversedCanonicalLogFrameSolution,
        smul_eq_mul] <;> ring
  rw [hEq, hFrame]
  exact reversedCanonicalStochasticFrame_log_drift β z t
    (reversedCanonicalLogFrameVector ha hA β z t)

end SineBetaMom

end
