module

public import SineBetaMom.DiracSpectralMeasurableKernel

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Square summability of the reciprocals gives local finiteness of the
corresponding spectral point set, with repeated entries counted as points. -/
theorem locallyFinite_reciprocalSpectralPoints {ι : Type*} {r : ι → ℝ}
    (hS : Summable (fun i => (r i)^2)) (R : ℝ) :
    (reciprocalSpectralPoints r ∩ Icc (-R) R).Finite := by
  let M := |R| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let F := {i | ¬ (r i)^2 < (M⁻¹)^2}
  have hF : F.Finite :=
    eventually_cofinite.1 (hS.tendsto_cofinite_zero (gt_mem_nhds (sq_pos_of_pos (inv_pos.mpr hM))))
  refine (hF.image fun i => (r i)⁻¹).subset ?_
  rintro x ⟨⟨i, hi, rfl⟩, hR⟩
  have hx0 := inv_ne_zero hi
  have hXM : |(r i)⁻¹| ≤ M := (abs_le.mpr hR).trans
    ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  have hInv : M⁻¹ ≤ |(r i)⁻¹|⁻¹ := (inv_le_inv₀ hM (abs_pos.mpr hx0)).mpr hXM
  refine ⟨i, ?_, rfl⟩
  change ¬ (r i)^2 < (M⁻¹)^2
  rw [← sq_abs (r i)]
  rw [abs_inv, inv_inv] at hInv
  exact not_lt.mpr (pow_le_pow_left₀ (inv_nonneg.mpr hM.le) hInv 2)

/-- The normalized reciprocal product has no complex zeros outside the
real spectral points. -/
theorem normalizedReciprocalSecular_zeroSet_eq {ι : Type*} {r : ι → ℝ}
    (hS : Summable (fun i => (r i)^2)) (γ : ℝ) :
    normalizedReciprocalSecular r γ ⁻¹' {0} = Complex.ofReal '' reciprocalSpectralPoints r := by
  ext z
  change normalizedReciprocalSecular r γ z = 0 ↔ z ∈ Complex.ofReal '' reciprocalSpectralPoints r
  rw [normalizedReciprocalSecular_eq_zero_iff hS]
  constructor
  · rintro ⟨i, hi⟩
    have hr : r i ≠ 0 := fun h => by simp [h] at hi
    refine ⟨(r i)⁻¹, ⟨i, hr, rfl⟩, ?_⟩
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, hi]
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hi, Complex.ofReal_one]⟩

/-- Distinct nonzero slots give the pointwise canonical product in the exact
trace normalization after discarding zero padding. -/
theorem normalizedReciprocalSecular_eq_reciprocalSpectralPoints_product
    {ι : Type*} {r : ι → ℝ} (hInj : Set.InjOn r {i | r i ≠ 0}) (γ : ℝ) (z : ℂ) :
    normalizedReciprocalSecular r γ z = Complex.exp (-(γ : ℂ) * z) *
      ∏' x : reciprocalSpectralPoints r, genusOneFactor (x : ℝ) z := by
  let I := {i // r i ≠ 0}
  let f (i : I) : reciprocalSpectralPoints r := ⟨(r i)⁻¹, ⟨i, i.property, rfl⟩⟩
  have hI : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (hInj i.property j.property (inv_injective (congrArg Subtype.val hij)))
  have hS : Function.Surjective f := by
    rintro ⟨_, i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  let e := Equiv.ofBijective f ⟨hI, hS⟩
  have hEntry (i : I) : ((e i : ℝ))⁻¹ = r i := inv_inv _
  calc
    normalizedReciprocalSecular r γ z =
        normalizedReciprocalSecular (fun i : I => ((e i : ℝ))⁻¹) γ z := by
      unfold normalizedReciprocalSecular
      simp only [hEntry]
      congr 1
      symm
      exact tprod_subtype_eq_of_mulSupport_subset (f := fun i => reciprocalGenusOneFactor (r i) z)
        (s := {i | r i ≠ 0}) fun i hi h0 => hi (by simp [h0, reciprocalGenusOneFactor])
    _ = _ := normalizedReciprocalSecular_eq_genusOnePointwise e γ z

end SineBetaMom

end
