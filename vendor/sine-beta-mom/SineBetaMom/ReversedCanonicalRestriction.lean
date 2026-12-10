module

public import SineBetaMom.ReversedCanonicalGlobal

@[expose] public section

open MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

/-- Restrict a continuous canonical path to an earlier physical cutoff. -/
def reversedCanonicalRestriction {S T : ℝ} (hST : S ≤ T) (g : ReversedCanonicalPath T) :
    ReversedCanonicalPath S where
  toFun t := g ⟨t,⟨t.2.1,t.2.2.trans hST⟩⟩
  continuous_toFun := g.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem reversedCanonicalRestriction_apply {S T : ℝ} (hST : S ≤ T)
    (g : ReversedCanonicalPath T) (t : Icc (0:ℝ) S) :
    reversedCanonicalRestriction hST g t = g ⟨t,⟨t.2.1,t.2.2.trans hST⟩⟩ := rfl

theorem reversedCanonicalForcing_restrict {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    {A B : ℝ → ReversedCanonicalCoefficient} (hAB : EqOn A B (Icc 0 S))
    (g : ReversedCanonicalPath T) {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) :
    reversedCanonicalForcing hS B (reversedCanonicalRestriction hST g) s =
      reversedCanonicalForcing hT A g s := by
  have hsT : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.trans hST⟩
  unfold reversedCanonicalForcing
  rw [reversedCanonicalExtend_of_mem hS _ hs,reversedCanonicalExtend_of_mem hT _ hsT,
    reversedCanonicalRestriction_apply,hAB hs]

/-- The weighted Volterra map only reads coefficients and path values at
times no later than the evaluation time. -/
theorem reversedCanonicalRestriction_volterra {a S T : ℝ} (ha : 0 ≤ a)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    {A B : ℝ → ReversedCanonicalCoefficient}
    (hA : IntervalIntegrable A volume 0 T) (hB : IntervalIntegrable B volume 0 S)
    (hAB : EqOn A B (Icc 0 S)) (g : ReversedCanonicalPath T) :
    reversedCanonicalRestriction hST (reversedCanonicalVolterra ha hT hA g) =
      reversedCanonicalVolterra ha hS hB (reversedCanonicalRestriction hST g) := by
  apply ContinuousMap.ext
  intro t
  rw [reversedCanonicalRestriction_apply,reversedCanonicalVolterra_apply,
    reversedCanonicalVolterraApply_at,reversedCanonicalVolterra_apply,reversedCanonicalVolterraApply_at]
  have hF (s : ℝ) (hs : s ∈ uIcc (0:ℝ) (t:ℝ)) :
      reversedCanonicalForcing hS B (reversedCanonicalRestriction hST g) s =
        reversedCanonicalForcing hT A g s := by
    rw [uIcc_of_le t.2.1] at hs
    exact reversedCanonicalForcing_restrict hS hT hST hAB g ⟨hs.1,hs.2.trans t.2.2⟩
  apply Prod.ext
  · exact intervalIntegral.integral_congr (fun s hs => congrArg Prod.fst (hF s hs).symm)
  · change (t:ℝ)^(-a) * (∫ s in 0..(t:ℝ), s^a * (reversedCanonicalForcing hT A g s).2) =
      (t:ℝ)^(-a) * (∫ s in 0..(t:ℝ), s^a *
        (reversedCanonicalForcing hS B (reversedCanonicalRestriction hST g) s).2)
    exact congrArg ((t:ℝ)^(-a) * ·) (intervalIntegral.integral_congr
      (fun s hs => congrArg (fun u : ReversedCanonicalPair => s^a * u.2) (hF s hs).symm))

theorem reversedDiracWeightedCoefficient_congr {P Q : DiracPath} {t : ℝ}
    (hx : P.x t = Q.x t) (hy : P.y t = Q.y t) (a : ℝ) :
    reversedDiracWeightedCoefficient P a t = reversedDiracWeightedCoefficient Q a t := by
  have hF : diracFrame P t = diracFrame Q t := by simp only [diracFrame,hx,hy]
  have hH : diracHamiltonian P t = diracHamiltonian Q t := by simp only [diracHamiltonian,hF]
  apply ContinuousLinearMap.ext
  intro u
  simp only [reversedDiracWeightedCoefficient_apply,hH]

/-- The globally constructed canonical solution restricted to a prefix is
the solution of the prefix problem. This establishes exact left-prefix
causality for two paths with identical coefficients on that prefix. -/
theorem reversedDiracWeightedGlobalSolution_restrict {P Q : DiracPath} {a S T : ℝ}
    (ha : 0 ≤ a) (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (hP : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (hQ : IntervalIntegrable (reversedDiracWeightedCoefficient Q a) volume 0 S)
    (hx : EqOn P.x Q.x (Icc 0 S)) (hy : EqOn P.y Q.y (Icc 0 S)) (z : ℝ) :
    reversedCanonicalRestriction hST (reversedDiracWeightedGlobalSolution ha hT hP z) =
      reversedDiracWeightedGlobalSolution ha hS hQ z := by
  let G := reversedDiracWeightedGlobalSolution ha hT hP z
  let F := reversedDiracWeightedGlobalSolution ha hS hQ z
  have hG := reversedDiracWeightedGlobalSolution_eq ha hT hP z
  have hA : EqOn (reversedDiracWeightedCoefficient P a) (reversedDiracWeightedCoefficient Q a)
      (Icc 0 S) := fun _ ht => reversedDiracWeightedCoefficient_congr (hx ht) (hy ht) a
  have hComm := reversedCanonicalRestriction_volterra ha hS hT hST hP hQ hA G
  have hFix : reversedCanonicalRestriction hST G =
      ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha hS hQ (reversedCanonicalRestriction hST G) := by
    rw [← hComm]
    apply ContinuousMap.ext
    intro t
    simp only [reversedCanonicalRestriction_apply,ContinuousMap.add_apply,ContinuousMap.const_apply,
      ContinuousMap.coe_smul,Pi.smul_apply]
    exact congrArg (fun f : ReversedCanonicalPath T => f ⟨t,⟨t.2.1,t.2.2.trans hST⟩⟩) hG
  change reversedCanonicalRestriction hST G = F
  exact (existsUnique_reversedDiracWeightedGlobalSolution ha hS hQ z).unique
    hFix (reversedDiracWeightedGlobalSolution_eq ha hS hQ z)

/-- The unweighted canonical vector at any retained time is determined
by the same cutoff data. -/
theorem reversedDiracUnscale_prefix_eq {P Q : DiracPath} {a S T : ℝ}
    (ha : 0 ≤ a) (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (hP : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T)
    (hQ : IntervalIntegrable (reversedDiracWeightedCoefficient Q a) volume 0 S)
    (hx : EqOn P.x Q.x (Icc 0 S)) (hy : EqOn P.y Q.y (Icc 0 S)) (z : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) S) :
    reversedDiracUnscale a hT (reversedDiracWeightedGlobalSolution ha hT hP z) t =
      reversedDiracUnscale a hS (reversedDiracWeightedGlobalSolution ha hS hQ z) t := by
  have hG := congrArg (fun g : ReversedCanonicalPath S => g ⟨t,ht⟩)
    (reversedDiracWeightedGlobalSolution_restrict ha hS hT hST hP hQ hx hy z)
  rw [reversedCanonicalRestriction_apply] at hG
  have htT : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hST⟩
  unfold reversedDiracUnscale
  rw [reversedCanonicalExtend_of_mem hT _ htT,reversedCanonicalExtend_of_mem hS _ ht,hG]

end SineBetaMom

end
