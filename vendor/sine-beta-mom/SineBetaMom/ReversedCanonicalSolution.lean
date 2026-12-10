module

public import SineBetaMom.ReversedCanonicalCoefficient
public import SineBetaMom.ReversedCanonicalFixedPoint
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Interval Matrix Topology

namespace SineBetaMom

/-- The left entrance solution on a cutoff with enough room for the
spectral parameter, expressed in the continuous weighted coordinates. -/
noncomputable def reversedDiracLocalWeightedSolution {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (z : ℝ) (hz : |z| * (∫ t in 0..T, ‖reversedDiracWeightedCoefficient P a t‖) < 1) :
    ReversedCanonicalPath T :=
  reversedCanonicalFixedPoint (reversedCanonicalVolterra ha hT hA)
    (ContinuousMap.const _ (1,0)) z
    ((mul_le_mul_of_nonneg_left (norm_reversedCanonicalVolterra_le ha hT hA) (abs_nonneg _)).trans_lt hz)

theorem reversedDiracLocalWeightedSolution_eq {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (z : ℝ) (hz : |z| * (∫ t in 0..T, ‖reversedDiracWeightedCoefficient P a t‖) < 1) :
    let g := reversedDiracLocalWeightedSolution ha hT hA z hz
    g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g :=
  reversedCanonicalFixedPoint_eq _ _ z _

theorem reversedDiracLocalWeightedSolution_unique {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    {z : ℝ} (hz : |z| * (∫ t in 0..T, ‖reversedDiracWeightedCoefficient P a t‖) < 1)
    {g : ReversedCanonicalPath T}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g) :
    g = reversedDiracLocalWeightedSolution ha hT hA z hz :=
  reversedCanonicalFixedPoint_unique _ _ z _ hg

/-- Undo the power weight in the second coordinate of the continuous solution. -/
noncomputable def reversedDiracUnscale {T : ℝ} (a : ℝ) (hT : 0 ≤ T)
    (g : ReversedCanonicalPath T) (t : ℝ) : Fin 2 → ℝ :=
  let u := reversedCanonicalExtend hT g t
  ![u.1,t^a*u.2]

theorem reversedDiracUnscale_eq_integrals {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (z : ℝ) {g : ReversedCanonicalPath T}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    let F := reversedCanonicalForcing hT (reversedDiracWeightedCoefficient P a) g
    reversedDiracUnscale a hT g t =
      ![1 + z * (∫ s in 0..t, (F s).1), z * (∫ s in 0..t, s^a * (F s).2)] := by
  dsimp only
  let F := reversedCanonicalForcing hT (reversedDiracWeightedCoefficient P a) g
  have hG := congrArg (fun f : ReversedCanonicalPath T => f ⟨t,ht⟩) hg
  change g ⟨t,ht⟩ = (ContinuousMap.const _ ((1:ℝ),(0:ℝ)) +
    z • reversedCanonicalVolterra ha hT hA g : ReversedCanonicalPath T) ⟨t,ht⟩ at hG
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at] at hG
  change ![(reversedCanonicalExtend hT g t).1, t^a * (reversedCanonicalExtend hT g t).2] = _
  rw [reversedCanonicalExtend_of_mem hT g ht, hG]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_add]
  have hCancel : t^a * (z * reversedCanonicalPrimitive a (fun s => (F s).2) t) =
      z * (∫ s in 0..t, s^a * (F s).2) := by
    rcases eq_or_lt_of_le ht.1 with he | hp
    · rw [← he]
      simp
    · unfold reversedCanonicalPrimitive
      calc
        _ = z * ((t^a*t^(-a)) * (∫ s in 0..t, s^a * (F s).2)) := by ring
        _ = _ := by rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hCancel]

set_option maxHeartbeats 600000 in
/-- The weighted fixed point gives a genuinely absolutely continuous
canonical solution at the singular left endpoint, with the paper's
normalization and the original differential equation. -/
theorem reversedDiracUnscale_spec {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (z : ℝ) {g : ReversedCanonicalPath T}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g) :
    let H := reversedDiracUnscale a hT g
    H 0 = diracLeftBoundary ∧ AbsolutelyContinuousOnInterval H 0 T ∧
      ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) T → HasDerivAt H (diracCanonicalRHS P z t (H t)) t := by
  dsimp only
  let H := reversedDiracUnscale a hT g
  let F := reversedCanonicalForcing hT (reversedDiracWeightedCoefficient P a) g
  let X (t : ℝ) := 1+z*(∫ s in 0..t, (F s).1)
  let Y (t : ℝ) := z*(∫ s in 0..t, s^a*(F s).2)
  let L (t : ℝ) : Fin 2 → ℝ := ![X t,Y t]
  have hEq : EqOn H L (Icc 0 T) :=
    fun _ ht => reversedDiracUnscale_eq_integrals ha hT hA z hg ht
  have hF := intervalIntegrable_reversedCanonicalForcing hT hA g
  have hF₁ := intervalIntegrable_reversedCanonicalFst hF
  have hF₂ := intervalIntegrable_reversedCanonical_weightedIntegrand ha hT
    (intervalIntegrable_reversedCanonicalSnd hF)
  have hConst {E : Type} [PseudoMetricSpace E] (v : E) :
      AbsolutelyContinuousOnInterval (fun _ => v) 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    intro x _ y _
    simp
  have hX : AbsolutelyContinuousOnInterval X 0 T := by
    change AbsolutelyContinuousOnInterval ((fun _ : ℝ => (1:ℝ)) +
      z • (fun t => ∫ s in 0..t, (F s).1)) 0 T
    exact (hConst (1:ℝ)).add
      ((hF₁.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).const_smul z)
  have hY : AbsolutelyContinuousOnInterval Y 0 T := by
    change AbsolutelyContinuousOnInterval (z • (fun t => ∫ s in 0..t, s^a*(F s).2)) 0 T
    exact (hF₂.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).const_smul z
  have hLC : AbsolutelyContinuousOnInterval L 0 T := by
    have h := (hX.smul (hConst (![1,0] : Fin 2 → ℝ))).add
      (hY.smul (hConst (![0,1] : Fin 2 → ℝ)))
    apply h.congr
    intro t _
    ext i
    fin_cases i <;> simp [L]
  refine ⟨?_, hLC.congr ?_, ?_⟩
  · rw [show reversedDiracUnscale a hT g 0 = L 0 from hEq ⟨le_rfl,hT⟩]
    simp [L,X,Y,diracLeftBoundary]
  · intro t ht
    rw [uIcc_of_le hT] at ht
    exact (hEq ht).symm
  filter_upwards [hF₁.ae_hasDerivAt_integral, hF₂.ae_hasDerivAt_integral] with t hD₁ hD₂ ht
  have hta : t ∈ uIcc (0:ℝ) T := by
    rw [uIcc_of_le hT]
    exact Ioo_subset_Icc_self ht
  have hDX : HasDerivAt X (z*(F t).1) t :=
    ((hD₁ hta 0 (by simp)).const_mul z).const_add 1
  have hDY : HasDerivAt Y (z*(t^a*(F t).2)) t :=
    (hD₂ hta 0 (by simp)).const_mul z
  have hDL : HasDerivAt L ![z*(F t).1,z*(t^a*(F t).2)] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hDX
    · exact hDY
  have hR : diracCanonicalRHS P z t (H t) = ![z*(F t).1,z*(t^a*(F t).2)] :=
    diracCanonicalRHS_reversedDiracWeightedCoefficient ht.1 a z (reversedCanonicalExtend hT g t)
  rw [hR]
  apply hDL.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hEq (Ioo_subset_Icc_self hs)

/-- Local singular left entrance with the source normalization. -/
theorem reversedDiracLocalSolution_spec {P : DiracPath} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (z : ℝ) (hz : |z| * (∫ t in 0..T, ‖reversedDiracWeightedCoefficient P a t‖) < 1) :
    let H := reversedDiracUnscale a hT (reversedDiracLocalWeightedSolution ha hT hA z hz)
    H 0 = diracLeftBoundary ∧ AbsolutelyContinuousOnInterval H 0 T ∧
      ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) T → HasDerivAt H (diracCanonicalRHS P z t (H t)) t :=
  reversedDiracUnscale_spec ha hT hA z (reversedDiracLocalWeightedSolution_eq ha hT hA z hz)

end SineBetaMom

end
