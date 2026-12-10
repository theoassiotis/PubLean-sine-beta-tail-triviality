module

public import SineBetaMom.ReversedCanonicalGlobal
public import SineBetaMom.ReversedCanonicalEntrance
public import SineBetaMom.DiracCanonicalAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

private noncomputable def affineWeightedPath {p T : ℝ} (hp : 0 ≤ p) (a b : ℝ) (g : ReversedCanonicalPath T) :
    ReversedCanonicalPath T :=
  ⟨fun t => ((g t).1 - a*((t:ℝ)^p*(g t).2), b*(g t).2), by
    have he : Continuous (fun t : Icc (0:ℝ) T => (t:ℝ)^p) :=
      (Real.continuous_rpow_const hp).comp continuous_subtype_val
    exact (g.continuous.fst.sub (continuous_const.mul (he.mul g.continuous.snd))).prodMk
      (continuous_const.mul g.continuous.snd)⟩

private theorem reversedDiracUnscale_affineWeightedPath {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (a b : ℝ) (g : ReversedCanonicalPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    reversedDiracUnscale p hT (affineWeightedPath hp a b g) t =
      diracAffineVector a b (reversedDiracUnscale p hT g t) := by
  unfold reversedDiracUnscale
  rw [reversedCanonicalExtend_of_mem hT g ht, reversedCanonicalExtend_of_mem hT (affineWeightedPath hp a b g) ht]
  ext i
  fin_cases i <;> simp [affineWeightedPath, diracAffineVector] <;> ring

set_option maxHeartbeats 450000 in
/-- The weighted left-normalized solution transforms covariantly under a
constant affine normalization of the upper half-plane path. Thus the frame
at an observation time can be recovered from geometry normalized there. -/
theorem reversedDiracWeightedGlobalSolution_affine {P : DiracPath} {p T a b : ℝ}
    (hp : 0 ≤ p) (hT : 0 ≤ T) (hb : 0 < b) (hPos : ∀ t ∈ Ioc (0:ℝ) T, 0 < P.y t)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P p) volume 0 T)
    (hA' : IntervalIntegrable (reversedDiracWeightedCoefficient (diracAffineNormalize P a b) p) volume 0 T)
    (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA' z) t =
      diracAffineVector a b (reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA z) t) := by
  let Q := diracAffineNormalize P a b
  let g := reversedDiracWeightedGlobalSolution hp hT hA z
  let g' := affineWeightedPath hp a b g
  let f := reversedCanonicalForcing hT (reversedDiracWeightedCoefficient P p) g
  let f' := reversedCanonicalForcing hT (reversedDiracWeightedCoefficient Q p) g'
  have hF (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) : (f' s).1 = (f s).1 - a*(s^p*(f s).2) ∧
      (f' s).2 = b*(f s).2 := by
    have hAff := diracCanonicalRHS_affineNormalize (a := a) (hPos s hs) hb 1 (reversedDiracUnscale p hT g s)
    rw [← reversedDiracUnscale_affineWeightedPath hp hT a b g (Ioc_subset_Icc_self hs)] at hAff
    change diracCanonicalRHS Q 1 s ![(reversedCanonicalExtend hT g' s).1,s^p*(reversedCanonicalExtend hT g' s).2] =
      diracAffineVector a b (diracCanonicalRHS P 1 s ![(reversedCanonicalExtend hT g s).1,s^p*(reversedCanonicalExtend hT g s).2]) at hAff
    rw [diracCanonicalRHS_reversedDiracWeightedCoefficient hs.1 p 1,
      diracCanonicalRHS_reversedDiracWeightedCoefficient hs.1 p 1] at hAff
    change ![1*(f' s).1,1*(s^p*(f' s).2)] = diracAffineVector a b ![1*(f s).1,1*(s^p*(f s).2)] at hAff
    have hx := congrFun hAff 0
    have hy := congrFun hAff 1
    simp only [diracAffineVector, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hx hy
    refine ⟨hx, mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 p).ne' ?_⟩
    rw [hy]
    ring
  have hFixed : g' = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra hp hT hA' g' := by
    apply ContinuousMap.ext
    intro u
    have hu := u.property
    let r : ℝ := u
    have hF₁ := intervalIntegral.integral_congr_ae' (a := 0) (b := r) (μ := volume)
      (Eventually.of_forall fun s hs => (hF s ⟨hs.1,hs.2.trans hu.2⟩).1)
      (Eventually.of_forall fun _ hs => False.elim (not_lt_of_ge hu.1 (hs.1.trans_le hs.2)))
    have hF₂ := intervalIntegral.integral_congr_ae' (a := 0) (b := r) (μ := volume)
      (Eventually.of_forall fun s hs => congrArg (fun y : ℝ => s^p*y) (hF s ⟨hs.1,hs.2.trans hu.2⟩).2)
      (Eventually.of_forall fun _ hs => False.elim (not_lt_of_ge hu.1 (hs.1.trans_le hs.2)))
    have hg := reversedDiracWeightedGlobalSolution_eq hp hT hA z
    have hU := reversedDiracUnscale_eq_integrals hp hT hA z hg hu
    have hG := congrArg (fun v : ReversedCanonicalPath T => v u) hg
    have hX := congrFun hU 0
    have hY := congrFun hU 1
    change (reversedCanonicalExtend hT g r).1 = 1+z*(∫ s in 0..r, (f s).1) at hX
    change r^p*(reversedCanonicalExtend hT g r).2 = z*(∫ s in 0..r, s^p*(f s).2) at hY
    rw [reversedCanonicalExtend_of_mem hT g hu] at hX hY
    have hY' : r^p*(g u).2 = z*(∫ s in 0..r, s^p*(f s).2) := hY
    have hX' : (g u).1 = 1+z*(∫ s in 0..r, (f s).1) := hX
    have hG₂ : (g u).2 = z*reversedCanonicalPrimitive p (fun s => (f s).2) r := by
      simpa only [g, f, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, zero_add] using congrArg Prod.snd hG
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at]
    apply Prod.ext
    · change (g u).1 - a*(r^p*(g u).2) = 1+z*(∫ s in 0..r, (f' s).1)
      rw [hX', hY', hF₁]
      have hI := intervalIntegrable_reversedCanonicalForcing hT hA g
      have hSub : uIcc (0:ℝ) r ⊆ uIcc 0 T := by
        rw [uIcc_of_le hu.1, uIcc_of_le hT]
        exact Icc_subset_Icc_right hu.2
      have hI₁ := (intervalIntegrable_reversedCanonicalFst hI).mono_set hSub
      have hI₂ := (intervalIntegrable_reversedCanonical_weightedIntegrand hp hT
        (intervalIntegrable_reversedCanonicalSnd hI)).mono_set hSub
      rw [intervalIntegral.integral_sub hI₁ (hI₂.const_mul a), intervalIntegral.integral_const_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
      change b*(g u).2 = z*reversedCanonicalPrimitive p (fun s => (f' s).2) r
      rw [hG₂]
      unfold reversedCanonicalPrimitive
      rw [hF₂]
      simp_rw [show (fun s => s^p*(b*(f s).2)) = fun s => b*(s^p*(f s).2) from funext fun _ => by ring,
        intervalIntegral.integral_const_mul]
      ring
  have hUni := (existsUnique_reversedDiracWeightedGlobalSolution hp hT hA' z).unique hFixed
    (reversedDiracWeightedGlobalSolution_eq hp hT hA' z)
  rw [← hUni]
  exact reversedDiracUnscale_affineWeightedPath hp hT a b g ht

/-- Affine normalization of a compact prefix preserves the complete
unscaled frame on that prefix. -/
theorem reversedCanonicalFrameVector_affine {P : DiracPath} {p T a b : ℝ}
    (hp : 0 ≤ p) (hT : 0 ≤ T) (hb : 0 < b) (hPos : ∀ t ∈ Ioc (0:ℝ) T, 0 < P.y t)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P p) volume 0 T)
    (hA' : IntervalIntegrable (reversedDiracWeightedCoefficient (diracAffineNormalize P a b) p) volume 0 T)
    (z : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    reversedCanonicalFrameVector (diracAffineNormalize P a b)
        (reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA' z)) t =
      reversedCanonicalFrameVector P
        (reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA z)) t := by
  let H := reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA z)
  let H' := reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hA' z)
  let Q := diracAffineNormalize P a b
  have hH : H' t = diracAffineVector a b (H t) :=
    reversedDiracWeightedGlobalSolution_affine hp hT hb hPos hA hA' z ht
  have hF : diracUnscaledCoordinates Q t (H' t) = diracUnscaledCoordinates P t (H t) :=
    (congrArg (diracUnscaledCoordinates Q t) hH).trans (diracUnscaledCoordinates_affineNormalize hb.ne' _)
  exact Prod.ext (congrFun hF 0) (congrFun hF 1)

end SineBetaMom

end
