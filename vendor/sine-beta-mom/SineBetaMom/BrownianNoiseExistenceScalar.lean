module

public import SineBetaMom.BrownianNoiseExistenceProduct
public import SineBetaMom.PhasePathObservationPast
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SineBetaMom

abbrev OneSidedRealPath := C(ℝ≥0, ℝ)

/-- Two independent one-sided paths, with the second path read backward
and its sign reversed. Centering gives the same value at zero for every
pair of paths. -/
noncomputable def twoSidedScalarPath (t : ℝ) (p : OneSidedRealPath × OneSidedRealPath) : ℝ :=
  (p.1 t.toNNReal - p.1 0) - (p.2 (-t).toNNReal - p.2 0)

theorem measurable_twoSidedScalarPath (t : ℝ) : Measurable (twoSidedScalarPath t) :=
  (((ContinuousMap.measurable_eval t.toNNReal).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval 0).comp measurable_fst)).sub
    (((ContinuousMap.measurable_eval (-t).toNNReal).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd))

theorem continuous_twoSidedScalarPath (p : OneSidedRealPath × OneSidedRealPath) :
    Continuous (fun t => twoSidedScalarPath t p) := by
  unfold twoSidedScalarPath
  fun_prop

@[simp] theorem twoSidedScalarPath_zero (p : OneSidedRealPath × OneSidedRealPath) :
    twoSidedScalarPath 0 p = 0 := by simp [twoSidedScalarPath]

private theorem toNNReal_sub_neg_toNNReal (t : ℝ) :
    (t.toNNReal : ℝ) - ((-t).toNNReal : ℝ) = t := by
  by_cases h : 0 ≤ t
  · rw [Real.coe_toNNReal _ h, Real.toNNReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · obtain ht := (le_of_not_ge h)
    rw [Real.toNNReal_of_nonpos ht, Real.coe_toNNReal _ (neg_nonneg.mpr ht)]
    simp

private theorem nnreal_elapsed (a b : ℝ) (hab : a ≤ b) :
    (b.toNNReal - a.toNNReal) + ((-a).toNNReal - (-b).toNNReal) = (b - a).toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_sub (Real.toNNReal_mono hab),
    NNReal.coe_sub (Real.toNNReal_mono (neg_le_neg hab)), Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  linarith [toNNReal_sub_neg_toNNReal a, toNNReal_sub_neg_toNNReal b]

private theorem oneSided_increment_hasLaw {μ : Measure OneSidedRealPath}
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    HasLaw (fun p : OneSidedRealPath => p b - p a) (gaussianReal 0 (b - a)) μ := by
  have hd : nndist (b : ℝ) (a : ℝ) = b - a := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hab]
    change dist (b : ℝ) (a : ℝ) = (b : ℝ) - (a : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  rw [← hd]
  exact hW.hasLaw_sub b a

/-- The covariance of a scalar increment is its full elapsed time,
including intervals that contain time zero. -/
theorem twoSidedScalar_increment_law {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {a b : ℝ} (hab : a ≤ b) :
    (μ.prod μ).map (fun p => twoSidedScalarPath b p - twoSidedScalarPath a p) =
      gaussianReal 0 (b - a).toNNReal := by
  let X (w : OneSidedRealPath) := w b.toNNReal - w a.toNNReal
  let Y (w : OneSidedRealPath) := w (-a).toNNReal - w (-b).toNNReal
  have hX : Measurable X := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hXL := (oneSided_increment_hasLaw hW (Real.toNNReal_mono hab)).comp
    (measurePreserving_fst (μ := μ) (ν := μ)).hasLaw
  have hYL := (oneSided_increment_hasLaw hW (Real.toNNReal_mono (neg_le_neg hab))).comp
    (measurePreserving_snd (μ := μ) (ν := μ)).hasLaw
  have hInd := indepFun_prod (μ := μ) (ν := μ) hX hY
  have hEq : (fun p => twoSidedScalarPath b p - twoSidedScalarPath a p) =
      (fun p : OneSidedRealPath × OneSidedRealPath => X p.1) + fun p => Y p.2 := by
    funext p
    simp only [twoSidedScalarPath, Pi.add_apply, X, Y]
    ring
  rw [hEq, gaussianReal_add_gaussianReal_of_indepFun hInd hXL hYL, nnreal_elapsed a b hab, add_zero]

/-- Observations of all past scalar increments on the two-sided path. -/
noncomputable def twoSidedScalarPast (a : ℝ) (p : OneSidedRealPath × OneSidedRealPath)
    (u : NoisePastInterval a) : ℝ :=
  twoSidedScalarPath u.val.2 p - twoSidedScalarPath u.val.1 p

theorem measurable_twoSidedScalarPast (a : ℝ) : Measurable (twoSidedScalarPast a) :=
  Measurable.of_eval fun u => (measurable_twoSidedScalarPath u.val.2).sub
    (measurable_twoSidedScalarPath u.val.1)

/-- The raw past comprises forward observations of the positive half
and shifted forward increments of the reversed negative half. Both
blocks are independent of the corresponding new increment. -/
theorem indepFun_twoSidedScalarPast_increment {μ : Measure OneSidedRealPath}
    [IsProbabilityMeasure μ] (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    {a b : ℝ} (hab : a ≤ b) :
    IndepFun (twoSidedScalarPast a) (fun p => twoSidedScalarPath b p - twoSidedScalarPath a p)
      (μ.prod μ) := by
  let A := a.toNNReal
  let B := (-a).toNNReal
  let L (t : ℝ≥0) (p : OneSidedRealPath) (s : Iic t) := p s.val
  let R (t : ℝ≥0) (p : OneSidedRealPath) (s : ℝ≥0) := p (t + s) - p t
  have hL (t : ℝ≥0) : Measurable (L t) := Measurable.of_eval fun s =>
    ContinuousMap.measurable_eval s.val
  have hR (t : ℝ≥0) : Measurable (R t) := Measurable.of_eval fun s =>
    (ContinuousMap.measurable_eval (t + s)).sub (ContinuousMap.measurable_eval t)
  have hI₁ : IndepFun (L A) (R A) μ := (hW.indepFun_shift A).symm
  have hI₂ : IndepFun (R B) (L B) μ := hW.indepFun_shift B
  have hI := indepFun_prod_blocks (hL A) (hR A) (hR B) (hL B) hI₁ hI₂
  let f (v : (Iic A → ℝ) × (ℝ≥0 → ℝ)) (u : NoisePastInterval a) :=
    (v.1 ⟨u.val.2.toNNReal, Real.toNNReal_mono u.property.2⟩ -
      v.1 ⟨u.val.1.toNNReal, Real.toNNReal_mono (u.property.1.trans u.property.2)⟩) +
    (v.2 ((-u.val.1).toNNReal - B) - v.2 ((-u.val.2).toNNReal - B))
  let g (v : (ℝ≥0 → ℝ) × (Iic B → ℝ)) :=
    v.1 (b.toNNReal - A) + (v.2 ⟨B, le_rfl⟩ -
      v.2 ⟨(-b).toNNReal, Real.toNNReal_mono (neg_le_neg hab)⟩)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro u
    have hu : u.val.1 ≤ a := u.property.1.trans u.property.2
    have hv : u.val.2 ≤ a := u.property.2
    exact (((measurable_pi_apply (⟨u.val.2.toNNReal, Real.toNNReal_mono hv⟩ : Iic A)).comp
      measurable_fst).sub
      ((measurable_pi_apply (⟨u.val.1.toNNReal, Real.toNNReal_mono hu⟩ : Iic A)).comp
        measurable_fst)).add
        (((measurable_pi_apply ((-u.val.1).toNNReal - B)).comp measurable_snd).sub
          ((measurable_pi_apply ((-u.val.2).toNNReal - B)).comp measurable_snd))
  have hg : Measurable g := by
    unfold g
    exact ((measurable_pi_apply (b.toNNReal - A)).comp measurable_fst).add
      (((measurable_pi_apply (⟨B, le_rfl⟩ : Iic B)).comp measurable_snd).sub
        ((measurable_pi_apply (⟨(-b).toNNReal, Real.toNNReal_mono (neg_le_neg hab)⟩ : Iic B)).comp
          measurable_snd))
  have hPast : f ∘ (fun p : OneSidedRealPath × OneSidedRealPath => (L A p.1, R B p.2)) =
      twoSidedScalarPast a := by
    funext p u
    simp only [Function.comp_apply, f, twoSidedScalarPast, twoSidedScalarPath, L, R]
    rw [add_tsub_cancel_of_le (Real.toNNReal_mono (neg_le_neg (u.property.1.trans u.property.2))),
      add_tsub_cancel_of_le (Real.toNNReal_mono (neg_le_neg u.property.2))]
    ring
  have hInc : g ∘ (fun p : OneSidedRealPath × OneSidedRealPath => (R A p.1, L B p.2)) =
      fun p => twoSidedScalarPath b p - twoSidedScalarPath a p := by
    funext p
    simp only [Function.comp_apply, g, twoSidedScalarPath, L, R]
    rw [add_tsub_cancel_of_le (Real.toNNReal_mono hab)]
    ring
  rw [← hPast, ← hInc]
  exact hI.comp hf hg

end SineBetaMom

end
