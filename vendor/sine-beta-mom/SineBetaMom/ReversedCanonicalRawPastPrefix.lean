module

public import SineBetaMom.ReversedCanonicalRawPastGeometry
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Filter MeasureTheory Set unitInterval
open scoped Topology

namespace SineBetaMom

/-- Agreement of the affine-normalized geometry throughout a prefix gives
literal agreement of the normalized lifted phases on that prefix. -/
theorem reversedCanonicalPowerBoundedPhase_eq_of_normalized_prefix {P Q : DiracPath} {a η S : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1) (hS : S ∈ Ioc (0 : ℝ) 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y) (hxQM : Measurable Q.x) (hyQM : Measurable Q.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (hxQ : ContinuousOn Q.x (Ioc (0 : ℝ) 1)) (hyQ : ContinuousOn Q.y (Ioc (0 : ℝ) 1))
    (hP : ReversedCanonicalPowerBounds P a η) (hQ : ReversedCanonicalPowerBounds Q a η)
    (hNorm : ∀ u ∈ Ioc (0 : ℝ) S, Q.x u = (P.x u - P.x S)/P.y S ∧ Q.y u = P.y u/P.y S)
    (z : ℝ) (u : I) (hu : (u : ℝ) ≤ S) :
    reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy hP (z,u) =
      reversedCanonicalPowerBoundedPhase ha hη hη₃ hxQM hyQM hxQ hyQ hQ (z,u) := by
  let hA := ReversedCanonicalPowerBounds.intervalIntegrable hP hη₃ hxM hyM
  let hB := ReversedCanonicalPowerBounds.intervalIntegrable hQ hη₃ hxQM hyQM
  have hS₀ : 0 ≤ S := hS.1.le
  have hSub : uIcc (0 : ℝ) S ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hS₀, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hS.2
  let hBc := hB.mono_set hSub
  have hFrames (v : I) (hv : (v : ℝ) ≤ S) :
      reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) v =
        reversedCanonicalFrameVector Q (reversedDiracGlobalSolution ha hB z) v := by
    rcases eq_or_lt_of_le v.property.1 with hz | hv₀
    · rw [← hz, reversedCanonicalGlobalFrame_zero, reversedCanonicalGlobalFrame_zero]
    · have hvt : (v : ℝ) ∈ Ioc (0 : ℝ) S := ⟨hv₀, hv⟩
      have h := reversedCanonicalFrameVector_from_normalized_prefix ha hS₀ zero_le_one hS.2
        (fun _ hw => ReversedCanonicalPowerBounds.height_pos hP hw)
        (ReversedCanonicalPowerBounds.height_pos hP hS) hA hBc
        (fun w hw => (hNorm w hw).1) (fun w hw => (hNorm w hw).2) z hvt
      have hCut := reversedDiracUnscale_prefix_eq ha hS₀ zero_le_one hS.2 hB hBc
        (fun _ _ => rfl) (fun _ _ => rfl) z (Ioc_subset_Icc_self hvt)
      unfold reversedCanonicalFrameVector at h ⊢
      unfold reversedDiracGlobalSolution
      rw [hCut]
      exact h
  let s (v : I) : I := ⟨S * (v : ℝ), mul_nonneg hS₀ v.property.1,
    (mul_le_of_le_one_right hS₀ v.property.2).trans hS.2⟩
  have hs : Continuous s := (continuous_subtype_val.const_mul S).subtype_mk _
  have hs₀ : s 0 = 0 := by apply Subtype.ext; simp [s]
  have hsS (v : I) : (s v : ℝ) ≤ S := mul_le_of_le_one_right hS₀ v.property.2
  let f := reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy hP
  let g := reversedCanonicalPowerBoundedPhase ha hη hη₃ hxQM hyQM hxQ hyQ hQ
  let F : C(I, ℝ) := ⟨fun v => f (z, s v), f.continuous.comp (continuous_const.prodMk hs)⟩
  let G : C(I, ℝ) := ⟨fun v => g (z, s v), g.continuous.comp (continuous_const.prodMk hs)⟩
  have hZero : F 0 = G 0 := by
    change f (z,s 0) = g (z,s 0)
    rw [hs₀]
    exact (reversedCanonicalPowerBoundedPhase_zero ha hη hη₃ hxM hyM hx hy hP z).trans
      (reversedCanonicalPowerBoundedPhase_zero ha hη hη₃ hxQM hyQM hxQ hyQ hQ z).symm
  have hLift (v : I) : ((F v / 2 : ℝ) : Real.Angle) = ((G v / 2 : ℝ) : Real.Angle) := by
    have hf := canonicalPhase_half_coe_of_four_pi
      (reversedCanonicalPowerBoundedPhase_lifts ha hη hη₃ hxM hyM hx hy hP hA z (s v))
    have hg := canonicalPhase_half_coe_of_four_pi
      (reversedCanonicalPowerBoundedPhase_lifts ha hη hη₃ hxQM hyQM hxQ hyQ hQ hB z (s v))
    rw [hFrames _ (hsS v)] at hf
    exact hf.trans hg.symm
  have hEq := reversedCanonicalMeasurability_phasePath_unique F G hZero hLift
  let v : I := ⟨(u : ℝ)/S, div_nonneg u.property.1 hS₀, (div_le_one hS.1).mpr hu⟩
  have hv : s v = u := by
    apply Subtype.ext
    change S * ((u : ℝ) / S) = (u : ℝ)
    field_simp [hS.1.ne']
  simpa only [F,G,ContinuousMap.coe_mk,hv] using congrArg (fun h : C(I,ℝ) => h v) hEq

end SineBetaMom

end
