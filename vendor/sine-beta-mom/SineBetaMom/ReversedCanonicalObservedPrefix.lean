module

public import SineBetaMom.ReversedCanonicalAffine
public import SineBetaMom.ReversedCanonicalRestriction

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval

namespace SineBetaMom

private theorem reversedDiracWeightedGlobalSolution_congr_positive {P Q : DiracPath} {p T : ℝ}
    (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hP : IntervalIntegrable (reversedDiracWeightedCoefficient P p) volume 0 T)
    (hQ : IntervalIntegrable (reversedDiracWeightedCoefficient Q p) volume 0 T)
    (hx : EqOn P.x Q.x (Ioc 0 T)) (hy : EqOn P.y Q.y (Ioc 0 T)) (z : ℝ) :
    reversedDiracWeightedGlobalSolution hp hT hP z = reversedDiracWeightedGlobalSolution hp hT hQ z := by
  let g := reversedDiracWeightedGlobalSolution hp hT hP z
  have hV : reversedCanonicalVolterra hp hT hP g = reversedCanonicalVolterra hp hT hQ g := by
    apply ContinuousMap.ext
    intro t
    rw [reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at,
      reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at]
    have h (s : ℝ) (hs : s ∈ Ioc (0:ℝ) t) :
        reversedCanonicalForcing hT (reversedDiracWeightedCoefficient P p) g s =
          reversedCanonicalForcing hT (reversedDiracWeightedCoefficient Q p) g s := by
      have hst : s ∈ Ioc (0:ℝ) T := ⟨hs.1,hs.2.trans t.property.2⟩
      unfold reversedCanonicalForcing
      rw [reversedDiracWeightedCoefficient_congr (hx hst) (hy hst) p]
    have he (s : ℝ) (hs : s ∈ uIoc (0:ℝ) t) := h s ((uIoc_of_le t.property.1) ▸ hs)
    apply Prod.ext
    · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => congrArg Prod.fst (he s hs))
    · unfold reversedCanonicalPrimitive
      exact congrArg ((t:ℝ)^(-p) * ·) (intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun s hs => congrArg (fun u : ReversedCanonicalPair => s^p*u.2) (he s hs)))
  have hFix := reversedDiracWeightedGlobalSolution_eq hp hT hP z
  change g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra hp hT hP g at hFix
  rw [hV] at hFix
  exact (existsUnique_reversedDiracWeightedGlobalSolution hp hT hQ z).unique hFix
    (reversedDiracWeightedGlobalSolution_eq hp hT hQ z)

/-- The full canonical frame up through an observation time is determined
by the earlier geometry after centering and dilating at that time. The
observed geometry only needs agreement at positive physical times. -/
theorem reversedCanonicalFrameVector_from_normalized_prefix
    {P Q : DiracPath} {p S T : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (hPos : ∀ t ∈ Ioc (0:ℝ) T, 0 < P.y t) (hYS : 0 < P.y S)
    (hP : IntervalIntegrable (reversedDiracWeightedCoefficient P p) volume 0 T)
    (hQ : IntervalIntegrable (reversedDiracWeightedCoefficient Q p) volume 0 S)
    (hx : ∀ t ∈ Ioc (0:ℝ) S, Q.x t = (P.x t-P.x S)/P.y S)
    (hy : ∀ t ∈ Ioc (0:ℝ) S, Q.y t = P.y t/P.y S)
    (z : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) S) :
    reversedCanonicalFrameVector P (reversedDiracUnscale p hT (reversedDiracWeightedGlobalSolution hp hT hP z)) t =
      reversedCanonicalFrameVector Q (reversedDiracUnscale p hS (reversedDiracWeightedGlobalSolution hp hS hQ z)) t := by
  let R := diracAffineNormalize P (P.x S) (P.y S)
  have hSub : uIcc (0:ℝ) S ⊆ uIcc 0 T := by
    rw [uIcc_of_le hS, uIcc_of_le hT]
    exact Icc_subset_Icc_right hST
  have hPcut := hP.mono_set hSub
  have hR : IntervalIntegrable (reversedDiracWeightedCoefficient R p) volume 0 S := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS] at hQ ⊢
    exact hQ.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      reversedDiracWeightedCoefficient_congr (hx s hs) (hy s hs) p)
  have hSame := reversedDiracUnscale_prefix_eq hp hS hT hST hP hPcut
    (fun _ _ => rfl) (fun _ _ => rfl) z (Ioc_subset_Icc_self ht)
  have hAff := reversedCanonicalFrameVector_affine hp hS hYS
    (fun s hs => hPos s ⟨hs.1,hs.2.trans hST⟩) hPcut hR z (Ioc_subset_Icc_self ht)
  have hR' := reversedDiracWeightedGlobalSolution_congr_positive hp hS hR hQ
    (fun s hs => (hx s hs).symm) (fun s hs => (hy s hs).symm) z
  have hXT : R.x t = Q.x t := (hx t ht).symm
  have hYT : R.y t = Q.y t := (hy t ht).symm
  unfold reversedCanonicalFrameVector at hAff ⊢
  rw [hR', hXT, hYT] at hAff
  rw [hSame]
  exact hAff.symm

end SineBetaMom

end
