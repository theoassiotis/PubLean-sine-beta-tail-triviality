module

public import SineBetaMom.ReversedCanonicalGlobal
public import SineBetaMom.ReversedCanonicalGrowth
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Interval Matrix Topology

namespace SineBetaMom

/-- Source moving affine frame, before its scalar L² normalization. -/
noncomputable def reversedCanonicalFrameVector (P : DiracPath) (H : ℝ → Fin 2 → ℝ)
    (t : ℝ) : ℝ × ℝ :=
  (H t 0 - P.x t * H t 1, P.y t * H t 1)

private theorem abs_reversedDiracWeightedCoefficient_snd_le {P : DiracPath} {a η C t : ℝ}
    (hC : 0 < C) (hη : 0 ≤ η) (ht : t ∈ Ioc (0:ℝ) 1)
    (hLower : C⁻¹*t^(-a+η) ≤ P.y t) (hX : |P.x t| ≤ C*t^(-a-η))
    (u : ℝ × ℝ) :
    |(reversedDiracWeightedCoefficient P a t u).2| ≤ ((C+C^2)/2*‖u‖)*t^(-2*η) := by
  have ht₀ : 0 < t := ht.1
  have hl : 0 < C⁻¹*t^(-a+η) := mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)
  have hy : 0 < P.y t := hl.trans_le hLower
  have hInv : (P.y t)⁻¹ ≤ C*t^(a-η) := by
    refine (inv_anti₀ hl hLower).trans_eq ?_
    rw [mul_inv, inv_inv, ← Real.rpow_neg ht.1.le]
    congr 2
    ring
  have hA : |t^(-a)*(1/(2*P.y t))| ≤ (C/2)*t^(-2*η) := by
    rw [abs_of_nonneg (by positivity), one_div, mul_inv]
    calc
      _ = (t^(-a)/2)*(P.y t)⁻¹ := by ring
      _ ≤ (t^(-a)/2)*(C*t^(a-η)) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = (C/2)*t^(-η) := by
        rw [show -η = (-a)+(a-η) by ring, Real.rpow_add ht.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith))
        (by positivity)
  have hB : |-P.x t/(2*P.y t)| ≤ (C^2/2)*t^(-2*η) := by
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*P.y t)]
    calc
      _ = (|P.x t|/2)*(P.y t)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      _ ≤ (C*t^(-a-η)/2)*(C*t^(a-η)) :=
        mul_le_mul (div_le_div_of_nonneg_right hX (by norm_num)) hInv
          (inv_pos.mpr hy).le (by positivity)
      _ = _ := by
        rw [show -2*η = (-a-η)+(a-η) by ring, Real.rpow_add ht.1]
        ring
  rw [reversedDiracWeightedCoefficient_apply, diracHamiltonian_eq_entries_of_pos hy]
  change |-(t^(-a)*(1/(2*P.y t)))*u.1 - (-P.x t/(2*P.y t))*u.2| ≤ _
  have hx₁ : |u.1| ≤ ‖u‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have hx₂ : |u.2| ≤ ‖u‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_right _ _
  calc
    _ ≤ |-(t^(-a)*(1/(2*P.y t)))*u.1| + |(-P.x t/(2*P.y t))*u.2| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
        (-(t^(-a)*(1/(2*P.y t)))*u.1) (-((-P.x t/(2*P.y t))*u.2))
    _ = |t^(-a)*(1/(2*P.y t))| *|u.1| + |-P.x t/(2*P.y t)| *|u.2| := by
      simp only [abs_mul,abs_neg]
    _ ≤ ((C/2)*t^(-2*η))*‖u‖ + ((C^2/2)*t^(-2*η))*‖u‖ :=
      add_le_add (mul_le_mul hA hx₁ (abs_nonneg _) (by positivity))
        (mul_le_mul hB hx₂ (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Quantitative second-coordinate entrance. With the source envelopes,
the metric weight is removed without losing the normalization. -/
theorem abs_reversedDiracUnscale_second_le {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z : ℝ) {g : ReversedCanonicalPath 1}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha zero_le_one hA g)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |reversedDiracUnscale a zero_le_one g t 1| ≤
      (|z| *((C+C^2)/2*‖g‖)/(a-2*η+1))*t^(a-2*η+1) := by
  let F := reversedCanonicalForcing zero_le_one (reversedDiracWeightedCoefficient P a) g
  let D := (C+C^2)/2*‖g‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCut : uIcc (0:ℝ) t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ht.2
  have hF := intervalIntegrable_reversedCanonicalForcing zero_le_one hA g
  have hI := (intervalIntegrable_reversedCanonical_weightedIntegrand ha zero_le_one
    (intervalIntegrable_reversedCanonicalSnd hF)).mono_set hCut
  have hPow : -1 < a-2*η := by linarith
  have hP := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hPow).const_mul D
  have hBnd : (∫ s in 0..t, |s^a*(F s).2|) ≤ ∫ s in 0..t, D*s^(a-2*η) := by
    rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hI.abs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hP)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))] with s hs
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
    have hU : ‖reversedCanonicalExtend zero_le_one g s‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g _
    have hV := abs_reversedDiracWeightedCoefficient_snd_le hC hη hs'
      (hLower s hs') (hX s hs') (reversedCanonicalExtend zero_le_one g s)
    have hC' : 0 ≤ (C+C^2)/2 := by positivity
    have hW : |(F s).2| ≤ D*s^(-2*η) :=
      hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hC') (Real.rpow_nonneg hs.1.le _))
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    calc
      _ ≤ s^a*(D*s^(-2*η)) := mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hs.1.le _)
      _ = _ := by
        rw [show a-2*η = a+(-2*η) by ring, Real.rpow_add hs.1 a (-2*η)]
        ring
  have hSol := congrFun (reversedDiracUnscale_eq_integrals ha zero_le_one hA z hg
    (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)) (1:Fin 2)
  change reversedDiracUnscale a zero_le_one g t 1 = z*(∫ s in 0..t, s^a*(F s).2) at hSol
  rw [hSol,abs_mul]
  calc
    _ ≤ |z| *(∫ s in 0..t, |s^a*(F s).2|) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm
        (f := fun s => s^a*(F s).2) (μ := volume) ht.1.le)) (abs_nonneg _)
    _ ≤ |z| *(∫ s in 0..t, D*s^(a-2*η)) := mul_le_mul_of_nonneg_left hBnd (abs_nonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hPow),
        Real.zero_rpow (show a-2*η+1 ≠ 0 by linarith),sub_zero]
      dsimp [D]
      ring

/-- The source moving-frame solution tends to (1,0) at the reversed
singular endpoint. This is the entrance needed by the phase equation. -/
theorem tendsto_reversedCanonicalFrameVector_entrance {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z : ℝ) {g : ReversedCanonicalPath 1}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha zero_le_one hA g) :
    Tendsto (reversedCanonicalFrameVector P (reversedDiracUnscale a zero_le_one g))
      (𝓝[>] (0:ℝ)) (𝓝 (1,0)) := by
  let H := reversedDiracUnscale a zero_le_one g
  let D := |z| *((C+C^2)/2*‖g‖)/(a-2*η+1)
  have hD : 0 ≤ D := by
    have hp : 0 < a-2*η+1 := by linarith
    dsimp [D]
    positivity
  have hDom : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    have hM : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    exact hM.mono fun t ht => Ioo_subset_Ioc_self ht
  have hLimit : Tendsto (fun t : ℝ => (C*D)*t^(1-3*η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (q := 1-3*η) (by linarith)).tendsto 0
    rw [Real.zero_rpow (sub_pos.mpr hη₃).ne'] at h
    simpa only [mul_zero] using (h.const_mul (C*D)).mono_left nhdsWithin_le_nhds
  have hSmall {v : ℝ → ℝ} (hv : ∀ t ∈ Ioc (0:ℝ) 1, |v t| ≤ C*t^(-a-η)) :
      Tendsto (fun t => v t*H t 1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
    filter_upwards [hDom] with t ht
    have hB := abs_reversedDiracUnscale_second_le ha hC hη hη₃ hLower hX hA z hg ht
    simp only [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (C*t^(-a-η))*(D*t^(a-2*η+1)) :=
        mul_le_mul (hv t ht) hB (abs_nonneg _) (by positivity [Real.rpow_nonneg ht.1.le (-a-η)])
      _ = _ := by
        rw [show 1-3*η = (-a-η)+(a-2*η+1) by ring,
          Real.rpow_add ht.1 (-a-η) (a-2*η+1)]
        ring
  have hx := hSmall hX
  have hy := hSmall (v := P.y) (fun t ht => by
    have hy₀ : 0 < P.y t := (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht)
    rw [abs_of_pos hy₀]
    exact hUpper t ht)
  have h₀ : H 0 0 = 1 := by
    have hz := (reversedDiracUnscale_spec ha zero_le_one hA z hg).1
    exact congrFun hz 0
  have hCont : Continuous (fun t => H t 0) := (continuous_reversedCanonicalExtend zero_le_one g).fst
  have hs := (hCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h₀] at hs
  have hA₀ := hs.sub hx
  rw [sub_zero] at hA₀
  exact hA₀.prodMk_nhds hy

end SineBetaMom

end
