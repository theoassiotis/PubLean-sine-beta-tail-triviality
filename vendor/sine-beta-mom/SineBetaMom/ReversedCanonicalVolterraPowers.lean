module

public import SineBetaMom.ReversedCanonicalVolterra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

private theorem reversedCanonicalMass_power_integral {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hF : IntervalIntegrable f volume 0 t) (n : ℕ) :
    let M (s : ℝ) := ∫ v in 0..s, f v
    IntervalIntegrable (fun s => f s * M s ^ n) volume 0 t ∧
      (∫ s in 0..t, f s * M s ^ n) = M t ^ (n+1)/(n+1 : ℕ) := by
  dsimp only
  let M (s : ℝ) := ∫ v in 0..s, f v
  have hM : AbsolutelyContinuousOnInterval M 0 t :=
    hF.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hP (k : ℕ) : AbsolutelyContinuousOnInterval (fun s => M s ^ k) 0 t := by
    induction k with
    | zero =>
      simp only [pow_zero]
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
      intro x _ y _
      simp
    | succ k ih =>
      simp only [pow_succ]
      change AbsolutelyContinuousOnInterval ((fun s => M s ^ k) * M) 0 t
      exact ih.mul hM
  let G (s : ℝ) := M s ^ (n+1)/(n+1 : ℕ)
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  have hG : AbsolutelyContinuousOnInterval G 0 t := by
    have hp := (hP (n+1)).const_smul ((n+1 : ℝ)⁻¹)
    convert hp using 1
    funext s
    dsimp [G]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  have hEq : ∀ᵐ s ∂volume, s ∈ uIoc (0:ℝ) t →
      deriv G s = f s * M s ^ n := by
    filter_upwards [hF.ae_hasDerivAt_integral] with s hs hsI
    have hs' : s ∈ uIcc (0:ℝ) t := by
      rw [uIcc_of_le ht]
      rw [uIoc_of_le ht] at hsI
      exact ⟨hsI.1.le,hsI.2⟩
    have hD : HasDerivAt M (f s) s := hs hs' 0 (by simp)
    have hDG := (hD.pow (n+1)).div_const (n+1 : ℝ)
    have hDeriv : HasDerivAt G (f s * M s ^ n) s := by
      convert hDG using 1
      · funext x
        simp [G]
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp [hn]
    exact hDeriv.deriv
  have hE : deriv G =ᵐ[volume.restrict (uIoc 0 t)] (fun s => f s * M s ^ n) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hEq
  refine ⟨hG.intervalIntegrable_deriv.congr_ae hE, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hE, hG.integral_deriv_eq_sub]
  simp [G, M]

private theorem norm_reversedCanonicalVolterra_pointwise_le_of_integrand {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {A : ℝ → ReversedCanonicalCoefficient}
    (hA : IntervalIntegrable A volume 0 T) (g : ReversedCanonicalPath T) (t : Icc (0:ℝ) T)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 (t:ℝ))
    (hDom : ∀ s ∈ Icc (0:ℝ) (t:ℝ), ‖reversedCanonicalForcing hT A g s‖ ≤ B s) :
    ‖reversedCanonicalVolterra ha hT hA g t‖ ≤ ∫ s in 0..(t:ℝ), B s := by
  have hSub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.2.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right t.2.2
  have hIt := (intervalIntegrable_reversedCanonicalForcing hT hA g).mono_set hSub
  have hL {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 (t:ℝ))
      (h : ∀ s, ‖u s‖ ≤ ‖reversedCanonicalForcing hT A g s‖) :
      (∫ s in 0..(t:ℝ), ‖u s‖) ≤ ∫ s in 0..(t:ℝ), B s :=
    intervalIntegral.integral_mono_on t.2.1 hu.norm hB fun s hs => (h s).trans (hDom s hs)
  rw [reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at, Prod.norm_def]
  apply max_le
  · exact (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
      (hL (intervalIntegrable_reversedCanonicalFst hIt) (fun _ => le_max_left _ _))
  · exact (norm_reversedCanonicalPrimitive_le ha t.2.1 (intervalIntegrable_reversedCanonicalSnd hIt)).trans
      (hL (intervalIntegrable_reversedCanonicalSnd hIt) (fun _ => le_max_right _ _))

/-- Each Volterra iterate improves the integrated coefficient bound by
one factorial, including for the weighted second coordinate. -/
theorem norm_reversedCanonicalVolterra_iterate_pointwise_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (n : ℕ) (g : ReversedCanonicalPath T) (t : Icc (0:ℝ) T) :
    ‖((reversedCanonicalVolterra ha hT hA : ReversedCanonicalPath T → ReversedCanonicalPath T)^[n]) g t‖ ≤
      (∫ s in 0..(t:ℝ), ‖A s‖)^n / (n.factorial : ℝ) * ‖g‖ := by
  let L : ReversedCanonicalPath T → ReversedCanonicalPath T := reversedCanonicalVolterra ha hT hA
  change ‖(L^[n]) g t‖ ≤ _
  induction n generalizing t with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      using ContinuousMap.norm_coe_le_norm g t
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let M (s : ℝ) := ∫ v in 0..s, ‖A v‖
    let B (s : ℝ) := ‖g‖/(n.factorial : ℝ) * (‖A s‖ * M s^n)
    have hSub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 T := by
      rw [uIcc_of_le t.2.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right t.2.2
    obtain ⟨hBi,hBint⟩ := reversedCanonicalMass_power_integral t.2.1 (hA.norm.mono_set hSub) n
    have hB : IntervalIntegrable B volume 0 (t:ℝ) := hBi.const_mul _
    have hStep := norm_reversedCanonicalVolterra_pointwise_le_of_integrand ha hT hA
      ((L^[n]) g) t hB (fun s hs => ?_)
    · refine hStep.trans_eq ?_
      change (∫ s in 0..(t:ℝ), B s) = M t ^ (n+1)/(Nat.factorial (n+1) : ℝ) * ‖g‖
      have hBg : (∫ s in 0..(t:ℝ), ‖A s‖ * M s ^ n) = M t ^ (n+1)/(n+1 : ℕ) := hBint
      dsimp only [B]
      rw [intervalIntegral.integral_const_mul, hBg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hs : (n+1 : ℝ) ≠ 0 := by positivity
      field_simp [hn,hs]
    · have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.trans t.2.2⟩
      have hi := ih ⟨s,hs'⟩
      rw [reversedCanonicalForcing, reversedCanonicalExtend_of_mem hT _ hs']
      refine ((A s).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq ?_)
      change ‖A s‖ * (M s^n/(n.factorial : ℝ) * ‖g‖) = B s
      dsimp [B]
      ring

theorem norm_reversedCanonicalVolterra_iterate_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (n : ℕ) (g : ReversedCanonicalPath T) :
    ‖((reversedCanonicalVolterra ha hT hA : ReversedCanonicalPath T → ReversedCanonicalPath T)^[n]) g‖ ≤
      (∫ s in 0..T, ‖A s‖)^n / (n.factorial : ℝ) * ‖g‖ := by
  have hPos := reversedCanonicalVolterraMass_nonneg hT A
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hM := intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
    (Eventually.of_forall fun s => norm_nonneg (A s)) hA.norm
  refine (norm_reversedCanonicalVolterra_iterate_pointwise_le ha hT hA n g t).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (reversedCanonicalVolterraMass_nonneg t.2.1 A) hM n) (by positivity)) (norm_nonneg _)

end SineBetaMom

end
