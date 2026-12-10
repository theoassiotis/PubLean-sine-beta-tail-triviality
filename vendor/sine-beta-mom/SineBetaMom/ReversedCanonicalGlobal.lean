module

public import SineBetaMom.ReversedCanonicalSolution
public import SineBetaMom.ReversedCanonicalVolterraPowers
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

namespace SineBetaMom

private theorem reversedCanonicalPicard_iterate_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (n : ℕ) (x y : E) :
    ((reversedCanonicalPicard L u z)^[n]) x - ((reversedCanonicalPicard L u z)^[n]) y =
      z^n • ((L : E → E)^[n]) (x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have h (x y : E) : reversedCanonicalPicard L u z x - reversedCanonicalPicard L u z y =
        z • L (x-y) := by simp [reversedCanonicalPicard, map_sub, smul_sub]
    rw [h, ih, map_smul, smul_smul, pow_succ, mul_comm (z^n) z]

/-- On a bounded real spectral window, a common iterate of the left
Volterra map is a uniform contraction on the entire time interval. -/
theorem exists_contractingWith_reversedCanonicalPicard_iterate {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (u : ReversedCanonicalPath T) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n : ℕ, ∃ K : ℝ≥0, K < 1 ∧ ∀ z : ℝ, |z| ≤ B →
      ContractingWith K ((reversedCanonicalPicard (reversedCanonicalVolterra ha hT hA) u z)^[n]) := by
  let D := ∫ s in 0..T, ‖A s‖
  have hD : 0 ≤ D := reversedCanonicalVolterraMass_nonneg hT A
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (B*D)).eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  let k := (B*D)^n/(n.factorial : ℝ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k < 1 := hn n le_rfl
  have hkNN : k.toNNReal < 1 := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ hk, NNReal.coe_one]
    exact hk1
  refine ⟨n,k.toNNReal,hkNN,fun z hz => ⟨hkNN,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk, reversedCanonicalPicard_iterate_sub,
    norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    _ ≤ |z|^n * (D^n/(n.factorial : ℝ)*‖x-y‖) := mul_le_mul_of_nonneg_left
      (norm_reversedCanonicalVolterra_iterate_le ha hT hA n (x-y)) (pow_nonneg (abs_nonneg _) _)
    _ ≤ B^n * (D^n/(n.factorial : ℝ)*‖x-y‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz n) (by positivity)
    _ = _ := by dsimp [k]; rw [mul_pow]; ring

theorem existsUnique_reversedDiracWeightedGlobalSolution {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) (z : ℝ) :
    ∃! g : ReversedCanonicalPath T,
      g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g := by
  let u : ReversedCanonicalPath T := ContinuousMap.const _ (1,0)
  let f := reversedCanonicalPicard (reversedCanonicalVolterra ha hT hA) u z
  obtain ⟨n,K,_,h⟩ := exists_contractingWith_reversedCanonicalPicard_iterate ha hT hA u (abs_nonneg z)
  have hc : ContractingWith K (f^[n]) := h z le_rfl
  refine ⟨hc.fixedPoint (f^[n]), hc.isFixedPt_fixedPoint_iterate.eq.symm, ?_⟩
  intro y hy
  have hY : IsFixedPt f y := hy.symm
  exact hc.fixedPoint_unique (hY.iterate n)

/-- The real spectral solution on the whole interval, in weighted
coordinates, requires only integrability of the weighted coefficient. -/
noncomputable def reversedDiracWeightedGlobalSolution {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) (z : ℝ) :
    ReversedCanonicalPath T :=
  (existsUnique_reversedDiracWeightedGlobalSolution ha hT hA z).exists.choose

theorem reversedDiracWeightedGlobalSolution_eq {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) (z : ℝ) :
    let g := reversedDiracWeightedGlobalSolution ha hT hA z
    g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hT hA g :=
  (existsUnique_reversedDiracWeightedGlobalSolution ha hT hA z).exists.choose_spec

theorem reversedDiracGlobalSolution_spec {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) (z : ℝ) :
    let H := reversedDiracUnscale a hT (reversedDiracWeightedGlobalSolution ha hT hA z)
    H 0 = diracLeftBoundary ∧ AbsolutelyContinuousOnInterval H 0 T ∧
      ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) T → HasDerivAt H (diracCanonicalRHS P z t (H t)) t :=
  reversedDiracUnscale_spec ha hT hA z (reversedDiracWeightedGlobalSolution_eq ha hT hA z)

private theorem continuous_reversedCanonicalPicard_iterate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (u x : E) (n : ℕ) :
    Continuous (fun z : ℝ => ((reversedCanonicalPicard L u z)^[n]) x) := by
  induction n with
  | zero => simpa only [Function.iterate_zero,id_eq] using (continuous_const : Continuous (fun _ : ℝ => x))
  | succ n ih =>
    simp only [Function.iterate_succ_apply',reversedCanonicalPicard]
    exact continuous_const.add (continuous_id.smul (L.continuous.comp ih))

/-- One continuous family in the spectral parameter governs all real
solutions on the closed time interval. -/
theorem continuous_reversedDiracWeightedGlobalSolution {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) :
    Continuous (reversedDiracWeightedGlobalSolution ha hT hA) := by
  let L := reversedCanonicalVolterra ha hT hA
  let u : ReversedCanonicalPath T := ContinuousMap.const _ (1,0)
  let G := reversedDiracWeightedGlobalSolution ha hT hA
  let f (z : ℝ) := reversedCanonicalPicard L u z
  have hFix (z : ℝ) : IsFixedPt (f z) (G z) :=
    (reversedDiracWeightedGlobalSolution_eq ha hT hA z).symm
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let B := |z₀|+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨n,K,_,hContr⟩ := exists_contractingWith_reversedCanonicalPicard_iterate ha hT hA u hB
  have hFn : Continuous (fun z => ((f z)^[n]) (G z₀)) := continuous_reversedCanonicalPicard_iterate L u _ n
  have hSmall : Tendsto (fun z => dist (G z₀) (((f z)^[n]) (G z₀)) / (1-(K:ℝ))) (𝓝 z₀) (𝓝 0) := by
    have hD : Continuous (fun z => dist (G z₀) (((f z)^[n]) (G z₀))) := continuous_const.dist hFn
    have h := (hD.div_const (1-(K:ℝ))).continuousAt (x := z₀)
    have hS : ((f z₀)^[n]) (G z₀) = G z₀ := ((hFix z₀).iterate n).eq
    simpa only [ContinuousAt, hS, dist_self, zero_div] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hSmall.eventually_lt_const hε, Metric.ball_mem_nhds z₀ zero_lt_one] with z hz hz'
  have hzB : |z| ≤ B := by
    have hc : |z-z₀| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hz'
    calc
      |z| = |(z-z₀)+z₀| := by rw [sub_add_cancel]
      _ ≤ |z-z₀|+|z₀| := abs_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  have hc : ContractingWith K ((f z)^[n]) := hContr z hzB
  change dist (G z) (G z₀) < ε
  rw [dist_comm]
  exact (hc.dist_le_of_fixedPoint (G z₀) ((hFix z).iterate n)).trans_lt hz

/-- The unweighted canonical vectors, in particular the terminal
vector, depend continuously on the real spectral parameter. -/
theorem continuous_reversedDiracGlobalSolution_eval {P : DiracPath} {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T) (t : ℝ) :
    Continuous (fun z => reversedDiracUnscale a hT (reversedDiracWeightedGlobalSolution ha hT hA z) t) := by
  let U (z : ℝ) := reversedCanonicalExtend hT (reversedDiracWeightedGlobalSolution ha hT hA z) t
  have hEval : LipschitzWith 1 (fun g : ReversedCanonicalPath T => g (projIcc 0 T hT t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact ContinuousMap.norm_coe_le_norm (f-g) _
  have hU : Continuous U := hEval.continuous.comp (continuous_reversedDiracWeightedGlobalSolution ha hT hA)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hU.fst
  · exact continuous_const.mul hU.snd

end SineBetaMom

end
