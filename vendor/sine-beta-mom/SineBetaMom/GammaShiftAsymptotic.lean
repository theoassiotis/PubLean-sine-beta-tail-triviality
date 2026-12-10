module

public import SineBetaMom.RealGammaBinet
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem sum_exp_neg_succ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.exp (-(a*((j:ℝ)+1))*t)) =
      (1-Real.exp (-(a*(n:ℝ))*t))/(Real.exp (t*a)-1) := by
  let q := Real.exp (-(a*t))
  have hat : 0 < a*t := mul_pos ha ht
  have he : 0 < Real.exp (a*t)-1 := by linarith [Real.add_one_le_exp (a*t)]
  have hq : q < 1 := by dsimp [q]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_neg_of_pos hat)
  have hpow (j : ℕ) : Real.exp (-(a*((j:ℝ)+1))*t) = q^j*q := by
    rw [show -(a*((j:ℝ)+1))*t = (j:ℝ)*(-(a*t)) + -(a*t) by ring, Real.exp_add]
    dsimp [q]
    rw [Real.exp_nat_mul]
  simp_rw [hpow, ← Finset.sum_mul, geom_sum_eq hq.ne]
  have hN : Real.exp (-(a*(n:ℝ))*t) = q^n := by
    rw [show -(a*(n:ℝ))*t = (n:ℝ)*(-(a*t)) by ring, Real.exp_nat_mul]
  have hd : q*(Real.exp (t*a)-1) = 1-q := by
    rw [mul_comm t a, mul_sub, mul_one, show q*Real.exp (a*t) = 1 by
      dsimp [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
  rw [hN, div_mul_eq_mul_div]
  have he' : Real.exp (t*a)-1 ≠ 0 := by simpa only [mul_comm t a] using he.ne'
  apply (div_eq_div_iff (sub_ne_zero.mpr hq.ne) he').mpr
  rw [mul_assoc, hd]
  ring

private noncomputable def binetShiftIntegrand (β z t : ℝ) : ℝ :=
  binetKernel t * ((Real.exp (-t*z)-1)/(Real.exp (t*β/2)-1))

private noncomputable def gammaShiftBinet (β z : ℝ) (n : ℕ) : ℝ :=
  ∫ t in Ioi (0:ℝ), binetShiftIntegrand β z t * (1-Real.exp (-(β/2*(n:ℝ))*t))

private theorem gammaShiftRemainder_eq {β z : ℝ} (hβ : 0 < β) (hz : -β/2 < z) (n : ℕ) :
    gammaShiftRemainder β z n = gammaShiftStirling β z n + gammaShiftBinet β z n := by
  let a := β/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hz' : -a < z := by dsimp [a]; linarith
  have hbase (j : ℕ) : 0 < a*((j:ℝ)+1) := by positivity
  have hshift (j : ℕ) : 0 < a*((j:ℝ)+1)+z := by
    linarith only [hz', mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) j)]
  have hI (j : ℕ) : IntegrableOn (fun t => binetKernel t *
      (Real.exp (-(a*((j:ℝ)+1)+z)*t)-Real.exp (-(a*((j:ℝ)+1))*t))) (Ioi 0) :=
    integrableOn_binetKernel_exp_sub (hbase j) (hshift j)
  unfold gammaShiftRemainder gammaShiftLogRatio gammaShiftStirling
  have hterm (j : ℕ) :=
    log_gamma_sub_eq_stirlingMain_binet (hbase j) (hshift j)
  simp only [← show a=β/2 from rfl, hterm, Finset.sum_add_distrib]
  have hsum :
      (∑ j ∈ Finset.range n, ∫ t in Ioi (0:ℝ), binetKernel t *
        (Real.exp (-(a*((j:ℝ)+1)+z)*t)-Real.exp (-(a*((j:ℝ)+1))*t))) =
        gammaShiftBinet β z n := by
    rw [← integral_finsetSum _ (fun j _ => hI j)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold binetShiftIntegrand
    change (∑ j ∈ Finset.range n, _) =
      binetKernel t * ((Real.exp (-t*z)-1)/(Real.exp (t*β/2)-1)) *
        (1-Real.exp (-(a*(n:ℝ))*t))
    have hK (j : ℕ) : binetKernel t *
        (Real.exp (-(a*((j:ℝ)+1)+z)*t)-Real.exp (-(a*((j:ℝ)+1))*t)) =
        (binetKernel t*(Real.exp (-t*z)-1))*Real.exp (-(a*((j:ℝ)+1))*t) := by
      rw [show -(a*((j:ℝ)+1)+z)*t = -t*z + -(a*((j:ℝ)+1))*t by ring,
        Real.exp_add]
      ring
    simp_rw [hK, ← Finset.mul_sum, sum_exp_neg_succ ha ht, show t*a = t*β/2 by dsimp [a]; ring]
    ring
  rw [hsum]
  ring

private theorem tendsto_gammaShiftBinet {β z : ℝ} (hβ : 0 < β) (hz : -β/2 < z) :
    Tendsto (gammaShiftBinet β z) atTop (𝓝 (∫ t in Ioi (0:ℝ), binetShiftIntegrand β z t)) := by
  have hI : IntegrableOn (binetShiftIntegrand β z) (Ioi 0) := integrableOn_specialY_binet hβ hz
  apply tendsto_integral_of_dominated_convergence (fun t => ‖binetShiftIntegrand β z t‖)
  · intro n
    unfold binetShiftIntegrand binetKernel
    fun_prop
  · exact hI.norm
  · intro n
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht' : 0 ≤ t := ht.le
    have hExp : Real.exp (-(β/2*(n:ℝ))*t) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht'
    rw [norm_mul, Real.norm_eq_abs (1-Real.exp _), abs_of_nonneg (sub_nonneg.mpr hExp)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (Real.exp_pos _).le)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    have hc : -(β/2*t) < 0 := neg_neg_of_pos (by positivity)
    have hE : Tendsto (fun n : ℕ => Real.exp (-(β/2*(n:ℝ))*t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc)
      exact h.congr fun n => by dsimp; congr 1; ring
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).const_mul (binetShiftIntegrand β z t)

/-- DHR Theorem 5.1 in the fixed-real-shift range needed by Lemma 2.6. -/
theorem gammaShiftProductAsymptotic : GammaShiftProductAsymptotic := by
  intro β z hβ hz
  have hEq : gammaShiftRemainder β z = fun n => gammaShiftStirling β z n + gammaShiftBinet β z n :=
    funext (gammaShiftRemainder_eq hβ hz)
  rw [hEq]
  have h := (tendsto_gammaShiftStirling hβ hz).add (tendsto_gammaShiftBinet hβ hz)
  convert h using 1
  congr 1
  unfold specialY binetShiftIntegrand binetKernel
  ring

end SineBetaMom

end
