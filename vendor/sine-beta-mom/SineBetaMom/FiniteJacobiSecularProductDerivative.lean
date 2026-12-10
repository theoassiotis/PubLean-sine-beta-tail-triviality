module

public import SineBetaMom.SecularProductStability
import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem hasDerivAt_reciprocalGenusOneFactor_zero (r : ℝ) :
    HasDerivAt (reciprocalGenusOneFactor r) 0 0 := by
  have hLinear : HasDerivAt (fun z : ℂ => z * (r : ℂ)) (r : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const (r : ℂ)
  have hFactor : HasDerivAt (fun z : ℂ => 1 - z * (r : ℂ)) (-(r : ℂ)) 0 := by
    exact hLinear.const_sub 1
  have hExp : HasDerivAt (fun z : ℂ => Complex.exp (z * (r : ℂ))) (r : ℂ) 0 := by
    simpa using hLinear.cexp
  unfold reciprocalGenusOneFactor
  simpa only [zero_mul, Complex.exp_zero, sub_zero, one_mul, mul_one, neg_add_cancel] using
    hFactor.fun_mul hExp

private theorem hasDerivAt_normalizedReciprocalFinset_zero {ι : Type*}
    (r : ι → ℝ) (γ : ℝ) (s : Finset ι) :
    HasDerivAt (fun z : ℂ => Complex.exp (-(γ : ℂ) * z) *
      ∏ i ∈ s, reciprocalGenusOneFactor (r i) z) (-(γ : ℂ)) 0 := by
  classical
  have hP : HasDerivAt (fun z : ℂ => ∏ i ∈ s, reciprocalGenusOneFactor (r i) z) 0 0 := by
    simpa using HasDerivAt.fun_finsetProd (u := s) (fun i _ =>
      hasDerivAt_reciprocalGenusOneFactor_zero (r i))
  have hLinear : HasDerivAt (fun z : ℂ => -(γ : ℂ) * z) (-(γ : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(γ : ℂ))
  have hExp : HasDerivAt (fun z : ℂ => Complex.exp (-(γ : ℂ) * z)) (-(γ : ℂ)) 0 := by
    simpa using hLinear.cexp
  simpa [reciprocalGenusOneFactor] using hExp.fun_mul hP

private theorem deriv_zero_eq_of_locallyUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {d : ℂ}
    (hConv : TendstoLocallyUniformly F f l)
    (hEntire : ∀ᶠ i in l, Differentiable ℂ (F i))
    (hDeriv : ∀ᶠ i in l, deriv (F i) 0 = d) : deriv f 0 = d := by
  have h := ((hConv.tendstoLocallyUniformlyOn (s := univ)).deriv
    (hEntire.mono fun _ hi => hi.differentiableOn) isOpen_univ).tendsto_at (mem_univ (0 : ℂ))
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds hDeriv

/-- The canonical primary factors have vanishing derivative at the origin.
A normalized reciprocal product therefore recovers its exponential coefficient
from its derivative at zero. -/
theorem deriv_normalizedReciprocalSecular_zero {ι : Type*} {r : ι → ℝ}
    (hr : Summable (fun i => (r i)^2)) (γ : ℝ) :
    deriv (normalizedReciprocalSecular r γ) 0 = -(γ : ℂ) := by
  let a : ℂ → ℂ := fun z => Complex.exp (-(γ : ℂ) * z)
  have hA : Continuous a := by dsimp [a]; fun_prop
  have hConst : TendstoLocallyUniformly (fun _ : Finset ι => a) a atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
  have hProd := reciprocalGenusOneProduct_finset_tendstoLocallyUniformly r hr
  have hConv := hConst.mul₀ hProd hA (continuous_reciprocalGenusOneProduct r hr)
  apply deriv_zero_eq_of_locallyUniformly hConv
  · exact Eventually.of_forall fun s => by
      change Differentiable ℂ (fun z => a z * ∏ i ∈ s, reciprocalGenusOneFactor (r i) z)
      refine Differentiable.mul (by dsimp [a]; fun_prop) (Differentiable.fun_finsetProd ?_)
      intro i _
      unfold reciprocalGenusOneFactor
      fun_prop
  · exact Eventually.of_forall fun s => (hasDerivAt_normalizedReciprocalFinset_zero r γ s).deriv

/-- In a locally uniform limit of normalized real-zero truncations the
coefficient is the negative of the complex derivative at zero. -/
theorem deriv_zero_of_normalizedGenusOneProduct_tendstoLocallyUniformly
    {points : Set ℝ} {f : ℂ → ℂ} {γ : ℝ}
    (h : TendstoLocallyUniformly (normalizedGenusOneProduct points γ) f atTop) :
    deriv f 0 = -(γ : ℂ) := by
  apply deriv_zero_eq_of_locallyUniformly h
  · exact Eventually.of_forall fun R => by
      unfold normalizedGenusOneProduct
      fun_prop
  · exact Eventually.of_forall fun R => by
      change deriv (fun z : ℂ => Complex.exp (-(γ : ℂ) * z) *
        ∏ x ∈ symmetricTruncation points R, genusOneFactor x z) 0 = -(γ : ℂ)
      simpa only [reciprocalGenusOneFactor_inv_eq_genusOneFactor] using
        (hasDerivAt_normalizedReciprocalFinset_zero (fun x : ℝ => x⁻¹) γ
          (symmetricTruncation points R)).deriv

/-- Two limits of canonical products with the same real zeros agree once
their derivatives at the origin agree. -/
theorem HasNormalizedGenusOneProduct.eq_of_deriv_zero_eq
    {points : Set ℝ} {f g : ℂ → ℂ}
    (hf : HasNormalizedGenusOneProduct f points) (hg : HasNormalizedGenusOneProduct g points)
    (hD : deriv f 0 = deriv g 0) : f = g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hEq : a = b := Complex.ofReal_injective <| neg_injective <|
    (deriv_zero_of_normalizedGenusOneProduct_tendstoLocallyUniformly ha).symm.trans <|
      hD.trans (deriv_zero_of_normalizedGenusOneProduct_tendstoLocallyUniformly hb)
  subst b
  funext z
  exact tendsto_nhds_unique ((ha.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z))
    ((hb.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z))

end SineBetaMom

end
