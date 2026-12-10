module

public import SineBetaMom.ReversedHyperbolicGrowth
public import SineBetaMom.ReversedHyperbolicGrowthBrownian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem upwardClock_upper {c ε M : ℝ} {B : ℝ → ℝ}
    (hr : 0 < c+ε) (hB : Continuous B) (hM : ∀ u ≥ 0, |B u| ≤ M+ε*u)
    {v : ℝ} (hv : 0 ≤ v) :
    hyperbolicClock (-c) B v ≤ (Real.exp (2*M)/(2*(c+ε))) *
      Real.exp (2*(c+ε)*v) := by
  let r := 2*(c+ε)
  have hr0 : 0 < r := by positivity
  let F (u : ℝ) := Real.exp (2*M) * Real.exp (r*u)
  have hF : IntegrableOn F (Iic v) :=
    (integrableOn_exp_mul_Iic hr0 v).const_mul _
  have hY := ((continuous_hyperbolicHeight hB (-c)).pow 2).intervalIntegrable (μ := volume) 0 v
  rw [hyperbolicClock, intervalIntegral.integral_of_le hv]
  calc
    _ ≤ ∫ u in Ioc (0:ℝ) v, F u := by
      refine setIntegral_mono_on hY.1 (hF.mono_set fun _ hx => hx.2) measurableSet_Ioc ?_
      intro u hu
      have hh := hyperbolicHeight_sq_le_exp (c := -c) (hM u hu.1.le)
      have hRate : -(2*(-c-ε)) = r := by unfold r; ring
      simpa only [F, hRate] using hh
    _ ≤ ∫ u in Iic v, F u := setIntegral_mono_set hF
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx => hx.2)
    _ = _ := by
      unfold F
      rw [integral_const_mul, integral_exp_mul_Iic hr0]
      unfold r
      ring

theorem exists_reversedHyperbolicUpwardX_bounds_of_growth
    {β δ η ε ρ : ℝ} (hβ : 0 < β) (hδ : -1/2 < δ) (hη : 0 < η)
    (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hRate : 2*(δ+1/2+ε)*ρ = δ+1/2+β*η/4)
    {B W : OneSidedRealPath}
    (hB : Tendsto (fun u : ℝ≥0 => B u/(u : ℝ)) atTop (𝓝 0))
    (hW : ∃ K ≥ (1:ℝ), ∀ u : ℝ≥0, |W u| ≤ K*(1+(u:ℝ)^ρ)) :
    ∃ C ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1,
      |reversedHyperbolicUpwardX β δ B W t| ≤ C*t^(-hyperbolicDecayRate β δ-η) := by
  let c := δ+1/2
  let r := 2*(c+ε)
  let d := c+β*η/4
  have hc : 0 < c := by unfold c; linarith
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < d := by unfold d; positivity
  have hR : r*ρ = d := hRate
  obtain ⟨M,hM⟩ := exists_oneSidedPath_abs_le_add_mul hB hε
  obtain ⟨K,hK,hW⟩ := hW
  have hExt (u : ℝ) (hu : 0 ≤ u) :
      |extendOneSidedPath B u| ≤ (M : ℝ) + ε*u := by
    simpa only [extendOneSidedPath, Real.coe_toNNReal _ hu] using hM u.toNNReal
  let D := Real.exp (2*(M : ℝ))/r
  have hD : 0 ≤ D := by unfold D; positivity
  have hDρ : 0 ≤ D^ρ := Real.rpow_nonneg hD _
  let C := K*(1+D^ρ)
  have hC : 1 ≤ C := by
    exact hK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) (le_add_of_nonneg_right hDρ))
  refine ⟨C,hC,fun t ht => ?_⟩
  let v := reversedHyperbolicPhysicalTime β t
  have hv : 0 ≤ v := reversedHyperbolicPhysicalTime_nonneg hβ ht
  let A := hyperbolicClock (-c) (extendOneSidedPath B) v
  have hA : 0 ≤ A := hyperbolicClock_nonneg _ _ hv
  have hAB : A ≤ D * Real.exp (r*v) :=
    upwardClock_upper (add_pos hc hε) (continuous_extendOneSidedPath B) hExt hv
  have hApow := Real.rpow_le_rpow hA hAB hρ
  have hExp : (Real.exp (r*v))^ρ = Real.exp (d*v) := by
    rw [← Real.exp_mul, mul_comm r v, mul_assoc, hR, mul_comm v d]
  rw [Real.mul_rpow hD (Real.exp_pos _).le, hExp] at hApow
  have hOne : 1 ≤ Real.exp (d*v) := Real.one_le_exp (mul_nonneg hd.le hv)
  have hExpTime : Real.exp (d*v) = t^(-hyperbolicDecayRate β δ-η) := by
    have h := exp_neg_reversedHyperbolicPhysicalTime (β := β) ht.1 (-d)
    rw [neg_neg] at h
    change Real.exp (d*v) = _ at h
    rw [h]
    congr 1
    unfold d c hyperbolicDecayRate
    field_simp [hβ.ne']
    ring
  change |W A.toNNReal| ≤ _
  calc
    _ ≤ K*(1+A^ρ) := by simpa only [Real.coe_toNNReal _ hA] using hW A.toNNReal
    _ ≤ K*(1+D^ρ*Real.exp (d*v)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hApow) (zero_le_one.trans hK)
    _ ≤ K*(Real.exp (d*v)+D^ρ*Real.exp (d*v)) :=
      mul_le_mul_of_nonneg_left (add_le_add hOne le_rfl) (zero_le_one.trans hK)
    _ = C*t^(-hyperbolicDecayRate β δ-η) := by rw [← hExpTime]; unfold C; ring

/-- The almost-sure upward reference bounds, with a common constant and the
exact Li–Valkó chart (0<t≤1), for every positive exponent loss. -/
theorem ae_reversedHyperbolicUpward_bounds {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ η : ℝ} (hβ : 0 < β) (hδ : -1/2 < δ) (hη : 0 < η) :
    ∀ᵐ p ∂μB.prod μW, ∃ C ≥ (1:ℝ), ∀ t ∈ Ioc (0:ℝ) 1,
      C⁻¹*t^(-hyperbolicDecayRate β δ+η) ≤ reversedHyperbolicUpwardY β δ p.1 t ∧
      reversedHyperbolicUpwardY β δ p.1 t ≤ C*t^(-hyperbolicDecayRate β δ-η) ∧
      |reversedHyperbolicUpwardX β δ p.1 p.2 t| ≤ C*t^(-hyperbolicDecayRate β δ-η) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let ε := β*η/8
  let r := δ+1/2+ε
  let e := β*η/(16*r)
  have hε : 0 < ε := by unfold ε; positivity
  have hr : 0 < r := by unfold r; linarith
  have he : 0 < e := by unfold e; positivity
  have hρ : 0 ≤ 1/2+e := by positivity
  have hRate : 2*(δ+1/2+ε)*(1/2+e) = δ+1/2+β*η/4 := by
    change 2*r*(1/2+e) = _
    unfold e
    field_simp [hr.ne']
    unfold r ε
    ring
  have hB' : MeasurePreserving (Prod.fst : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)
      (μB.prod μW) μB := measurePreserving_fst
  have hW' : MeasurePreserving (Prod.snd : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath)
      (μB.prod μW) μW := measurePreserving_snd
  filter_upwards [hB'.quasiMeasurePreserving.ae (ae_oneSidedBrownian_sublinear hB),
    hW'.quasiMeasurePreserving.ae (ae_oneSidedBrownian_polynomial_growth hW he)] with p hpB hpW
  obtain ⟨Cy,hCy,hy⟩ := exists_reversedHyperbolicUpwardY_bounds_of_sublinear (δ := δ) hβ hη hpB
  obtain ⟨Cx,hCx,hx⟩ :=
    exists_reversedHyperbolicUpwardX_bounds_of_growth hβ hδ hη hε hρ hRate hpB hpW
  let C := max Cy Cx
  have hCyC : Cy ≤ C := le_max_left _ _
  have hCxC : Cx ≤ C := le_max_right _ _
  refine ⟨C,hCy.trans hCyC,fun t ht => ?_⟩
  have hPowerNonneg (z : ℝ) : 0 ≤ t^z := Real.rpow_nonneg ht.1.le _
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hCy) hCyC)
      (hPowerNonneg _)).trans (hy t ht).1,
    (hy t ht).2.trans (mul_le_mul_of_nonneg_right hCyC (hPowerNonneg _)),
    (hx t ht).trans (mul_le_mul_of_nonneg_right hCxC (hPowerNonneg _))⟩

end SineBetaMom

end
