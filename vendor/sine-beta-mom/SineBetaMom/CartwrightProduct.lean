module

public import SineBetaMom.CartwrightAsymptotics
public import SineBetaMom.SecularGenusOne
import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

open Complex Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem hasDerivAt_genusOneFactor_zero (x : ℝ) :
    HasDerivAt (genusOneFactor x) 0 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).div_const (x : ℂ)
  have hE := (Complex.hasDerivAt_exp ((0 : ℂ) / (x : ℂ))).comp 0 h
  change HasDerivAt ((fun z : ℂ => 1 - z / (x : ℂ)) * (Complex.exp ∘ fun z => z / (x : ℂ))) 0 0
  simpa using (h.const_sub (1 : ℂ)).mul hE

private theorem hasDerivAt_normalizedGenusOneProduct_zero (points : Set ℝ) (γ R : ℝ) :
    HasDerivAt (normalizedGenusOneProduct points γ R) (-(γ : ℂ)) 0 := by
  have hF (s : Finset ℝ) : HasDerivAt (fun z : ℂ => ∏ x ∈ s, genusOneFactor x z) 0 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (hasDerivAt_const (0 : ℂ) (1 : ℂ))
    | @insert x s hx ih =>
      simp only [Finset.prod_insert hx]
      change HasDerivAt (genusOneFactor x * fun z => ∏ y ∈ s, genusOneFactor y z) 0 0
      simpa using (hasDerivAt_genusOneFactor_zero x).mul ih
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (-(γ : ℂ) * z)) (-(γ : ℂ)) 0 := by
    have h := (Complex.hasDerivAt_exp (-(γ : ℂ) * (0 : ℂ))).comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_mul (-(γ : ℂ)))
    simpa only [Function.comp_def, mul_one, mul_zero, Complex.exp_zero, one_mul] using h
  have hD := hE.mul (hF (symmetricTruncation points R))
  unfold normalizedGenusOneProduct
  simpa only [Pi.mul_def, genusOneFactor, zero_div, sub_zero, Complex.exp_zero, mul_one, zero_mul, mul_zero,
    Finset.prod_const_one, add_zero] using hD

/-- The real exponential parameter is fixed by the derivative at zero in a
locally uniform normalized genus-one representation. -/
theorem deriv_zero_of_normalizedGenusOneProduct {f : ℂ → ℂ} {points : Set ℝ} {γ : ℝ}
    (hCanon : TendstoLocallyUniformly (normalizedGenusOneProduct points γ) f atTop) :
    deriv f 0 = -(γ : ℂ) := by
  have hDiff (R : ℝ) : Differentiable ℂ (normalizedGenusOneProduct points γ R) := by
    unfold normalizedGenusOneProduct
    fun_prop
  have hD := (hCanon.tendstoLocallyUniformlyOn (s := univ) |>.deriv
    (Eventually.of_forall fun R => (hDiff R).differentiableOn) isOpen_univ).tendsto_at (mem_univ (0 : ℂ))
  have hC (R : ℝ) : deriv (normalizedGenusOneProduct points γ R) 0 = -(γ : ℂ) :=
    (hasDerivAt_normalizedGenusOneProduct_zero points γ R).deriv
  have hC' : (fun R => (deriv ∘ normalizedGenusOneProduct points γ) R 0) = fun _ => -(γ : ℂ) :=
    funext hC
  rw [hC'] at hD
  exact tendsto_nhds_unique hD tendsto_const_nhds

private theorem symmetricProduct_eq_normalizedGenusOne_div
    (points : Set ℝ) (γ R : ℝ) (z : ℂ) :
    symmetricRealZeroProduct points R z = normalizedGenusOneProduct points γ R z /
      Complex.exp (z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ)) := by
  have hSum : (∑ x ∈ symmetricTruncation points R, z / (x : ℂ)) =
      z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  apply (eq_div_iff (Complex.exp_ne_zero _)).mpr
  rw [normalizedGenusOneProduct, Finset.prod_mul_distrib, ← Complex.exp_sum, hSum,
    symmetricRealZeroProduct, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The reciprocal principal value cancels the genus-one exponential terms
when it equals the normalizing parameter. -/
theorem symmetricRealZeroProduct_tendsto_of_genus_and_reciprocalSum {f : ℂ → ℂ} {points : Set ℝ} {γ : ℝ}
    (hC : TendstoLocallyUniformly (normalizedGenusOneProduct points γ) f atTop)
    (hSum : Tendsto (fun R => ∑ x ∈ symmetricTruncation points R, x⁻¹) atTop (𝓝 γ)) :
    ∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (f z)) := by
  intro z
  have hExp : Tendsto (fun R => Complex.exp (z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ)))
      atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (by
      simpa only [sub_self] using hSum.sub_const γ :
      Tendsto (fun R : ℝ => (∑ x ∈ symmetricTruncation points R, x⁻¹) - γ) atTop (𝓝 0))
    have hO : Tendsto (fun R : ℝ => (((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, ofReal_zero] using h
    have hT := (Complex.continuous_exp.tendsto (z * (0 : ℂ))).comp (hO.const_mul z)
    simpa only [Function.comp_def, mul_zero, Complex.exp_zero] using hT
  rw [show (fun R => symmetricRealZeroProduct points R z) =
    (fun R => normalizedGenusOneProduct points γ R z /
      Complex.exp (z * ((∑ x ∈ symmetricTruncation points R, x⁻¹ : ℝ) - γ : ℝ))) from
      funext fun R => symmetricProduct_eq_normalizedGenusOne_div points γ R z]
  simpa only [Pi.div_def, div_one] using (hC.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ z)).div
    hExp (one_ne_zero (α := ℂ))

/-- Levin's boundary and count asymptotics determine the symmetric product
from a normalized genus-one representation, including its linear exponent. -/
theorem symmetricRealZeroProduct_tendsto_of_cartwright_asymptotics {f : ℂ → ℂ} {points : Set ℝ}
    (hf : Differentiable ℂ f) (hf₀ : f 0 = 1)
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) (hZeros : f ⁻¹' {0} = Complex.ofReal '' points)
    (hSimple : ∀ x ∈ points, deriv f (x : ℂ) ≠ 0)
    (hBoundary : Tendsto (cartwrightBoundaryCoefficient f) (atTop ⊓ 𝓟 (regularZeroRadii points)) (𝓝 0))
    (hBalance : Tendsto (fun R => symmetricSignedZeroCount points R / R) atTop (𝓝 0))
    (hGenus : HasNormalizedGenusOneProduct f points) :
    ∀ z, Tendsto (fun R : ℝ => symmetricRealZeroProduct points R z) atTop (𝓝 (f z)) := by
  obtain ⟨γ, hC⟩ := hGenus
  have hSum := tendsto_symmetricReciprocalSum_of_cartwright_asymptotics hf (by rw [hf₀]; exact one_ne_zero)
    hLocal hZeros hSimple hBoundary hBalance
  rw [hf₀, div_one, deriv_zero_of_normalizedGenusOneProduct hC, neg_re, ofReal_re, neg_neg] at hSum
  exact symmetricRealZeroProduct_tendsto_of_genus_and_reciprocalSum hC hSum

end SineBetaMom

end
