module

public import SineBetaDLR.PeriodicElectricPotential
public import Mathlib.Data.Int.Interval

@[expose] public section

open Set
open scoped Classical Topology BigOperators

namespace SineBetaDLR

noncomputable section

/-- Analytic factor for the row particle at `u` and all its periodic copies. -/
def periodicParticleSineFactor (p u : ℝ) (z : ℂ) : ℂ := periodicSineFactor p (z - (u : ℂ))

theorem analyticAt_periodicParticleSineFactor (p u : ℝ) (z : ℂ) :
    AnalyticAt ℂ (periodicParticleSineFactor p u) z := by
  unfold periodicParticleSineFactor
  simpa only [sub_add_cancel] using
    (analyticAt_periodicSineFactor p (z - (u : ℂ))).comp_sub (u : ℂ)

theorem periodicParticleSineFactor_eq_zero_iff {p : ℝ} (hp : 0 < p) (u : ℝ) (z : ℂ) :
    periodicParticleSineFactor p u z = 0 ↔ ∃ k : ℤ, z = ((u + (k : ℝ) * p : ℝ) : ℂ) := by
  rw [periodicParticleSineFactor, periodicSineFactor_eq_zero_iff hp]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
  exact exists_congr (fun k => sub_eq_iff_eq_add.trans ⟨fun h => h.trans (add_comm _ _),
    fun h => h.trans (add_comm _ _)⟩)

private theorem exists_analytic_remove_finset_zeros {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (s : Finset ℂ) :
    (∀ a ∈ s, f a = 0) →
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z, f z = (∏ a ∈ s, (z - a)) * g z := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨f, hf, by simp⟩
  | insert a s ha ih =>
    intro hzero
    have hsmall (w : ℂ) (hw : w ∈ s) := hzero w (Finset.mem_insert_of_mem hw)
    obtain ⟨g, hg, heq⟩ := ih hsmall
    have hprod : (∏ w ∈ s, (a - w)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun w hw => sub_ne_zero.mpr (fun h => ha (h ▸ hw)))
    have hga : g a = 0 := by
      have h := hzero a (Finset.mem_insert_self a s)
      rw [heq a, mul_eq_zero] at h
      exact h.resolve_left hprod
    refine ⟨dslope g a, fun z => (hg z).dslope a, fun z => ?_⟩
    have hdiv : (z - a) * dslope g a z = g z := by
      simpa [smul_eq_mul, hga] using sub_smul_dslope g a z
    rw [heq z, Finset.prod_insert ha, mul_right_comm, hdiv, mul_comm]

theorem hasDerivAt_periodicParticleSineFactor (p u : ℝ) (z : ℂ) :
    HasDerivAt (periodicParticleSineFactor p u)
      (2 * (Complex.cos (((Real.pi / p : ℝ) : ℂ) * (z - (u : ℂ))) *
        (((Real.pi / p : ℝ) : ℂ)))) z := by
  let c := ((Real.pi / p : ℝ) : ℂ)
  have harg := ((hasDerivAt_id z).sub_const (u : ℂ)).const_mul c
  have h := ((Complex.hasDerivAt_sin (c * (z - (u : ℂ)))).comp z harg).const_mul (2 : ℂ)
  change HasDerivAt (fun w : ℂ => 2 * Complex.sin (c * (w - (u : ℂ)))) _ z
  simpa only [Function.comp_def, id_eq, mul_one] using h

private theorem deriv_periodicParticleSineFactor_ne_zero {p : ℝ} (hp : 0 < p) {u : ℝ} {z : ℂ}
    (hz : periodicParticleSineFactor p u z = 0) : deriv (periodicParticleSineFactor p u) z ≠ 0 := by
  let c := ((Real.pi / p : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hp.ne')
  have hs : Complex.sin (c * (z - (u : ℂ))) = 0 := by
    change 2 * Complex.sin (c * (z - (u : ℂ))) = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hCos : Complex.cos (c * (z - (u : ℂ))) ≠ 0 := by
    intro h
    simpa [hs, h] using Complex.sin_sq_add_cos_sq (c * (z - (u : ℂ)))
  rw [(hasDerivAt_periodicParticleSineFactor p u z).deriv]
  exact mul_ne_zero (by norm_num) (mul_ne_zero hCos hc)

/-- Divide the entire sine factor by any finite collection of its simple zeros.
The analytic quotient has no zero at a removed pole or at a point outside the
remaining sine zeros. -/
theorem exists_periodicParticleSineFactor_quotient {p : ℝ} (hp : 0 < p) (u : ℝ)
    (s : Finset ℂ) (hs : ∀ a ∈ s, periodicParticleSineFactor p u a = 0) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, periodicParticleSineFactor p u z = (∏ a ∈ s, (z - a)) * g z) ∧
      (∀ z, periodicParticleSineFactor p u z ≠ 0 ∨ z ∈ s → g z ≠ 0) := by
  obtain ⟨g, hg, heq⟩ := exists_analytic_remove_finset_zeros
    (analyticAt_periodicParticleSineFactor p u) s hs
  refine ⟨g, hg, heq, fun z hz hG => ?_⟩
  rcases hz with hz | hz
  · exact hz (by rw [heq, hG, mul_zero])
  have hprod : (∏ a ∈ s, (z - a)) = 0 := Finset.prod_eq_zero hz (sub_self z)
  let F (w : ℂ) := ∏ a ∈ s, (w - a)
  have hF : DifferentiableAt ℂ F z := by dsimp [F]; fun_prop
  have hZ : HasDerivAt (periodicParticleSineFactor p u) 0 z := by
    have h := hF.hasDerivAt.mul (hg z).differentiableAt.hasDerivAt
    have hfun : periodicParticleSineFactor p u = (fun w => F w * g w) := funext heq
    rw [hfun]
    change HasDerivAt (F * g) 0 z
    simpa only [show F z = 0 from hprod, hG, zero_mul, mul_zero, add_zero] using h
  exact (deriv_periodicParticleSineFactor_ne_zero hp (hs z hz)) hZ.deriv

end

end SineBetaDLR

end
