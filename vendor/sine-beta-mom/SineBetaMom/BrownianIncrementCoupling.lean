module

public import SineBetaMom.BrownianNoiseExistence
public import SineBetaMom.CouplingTransfer
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaMom

/-- The successive Brownian increments along a deterministic ordered grid. -/
def brownianGridIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (w : OneSidedRealPath) (j : Fin n) : ℝ := w (t j.succ) - w (t j.castSucc)

theorem measurable_brownianGridIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    Measurable (brownianGridIncrement t) := by
  unfold brownianGridIncrement
  fun_prop

theorem hasLaw_brownianGridIncrement {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μ) :
    HasLaw (brownianGridIncrement t)
      (Measure.pi fun j : Fin n => gaussianReal 0 (t j.succ - t j.castSucc)) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hInd : iIndepFun (fun j w => brownianGridIncrement t w j) μ :=
    hB.hasIndepIncrements n t ht
  have hMeas (j : Fin n) : Measurable (fun w => brownianGridIncrement t w j) :=
    (measurable_pi_apply j).comp (measurable_brownianGridIncrement t)
  have hOne (j : Fin n) :
      μ.map (fun w => brownianGridIncrement t w j) = gaussianReal 0 (t j.succ - t j.castSucc) := by
    have hj := ht (Fin.castSucc_le_succ j)
    have hv : nndist (t j.succ : ℝ) (t j.castSucc : ℝ) = t j.succ - t j.castSucc := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hj]
      change dist (t j.succ : ℝ) (t j.castSucc : ℝ) = _
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hj))]
    have h := (hB.hasLaw_sub (t j.succ) (t j.castSucc)).map_eq
    change μ.map (fun w : OneSidedRealPath => w (t j.succ) - w (t j.castSucc)) =
      gaussianReal 0 (nndist (t j.succ : ℝ) (t j.castSucc : ℝ)) at h
    rw [hv] at h
    exact h
  refine ⟨(measurable_brownianGridIncrement t).aemeasurable, ?_⟩
  rw [show μ.map (brownianGridIncrement t) =
    Measure.pi (fun j => μ.map (fun w => brownianGridIncrement t w j)) from
      (iIndepFun_iff_map_fun_eq_pi_map fun j => (hMeas j).aemeasurable).mp hInd]
  simp_rw [hOne]

/-- Normalize the independent increments to the standard normal law. -/
noncomputable def brownianGridStandardIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (w : OneSidedRealPath) (j : Fin n) : ℝ :=
  (Real.sqrt ((t j.succ - t j.castSucc : ℝ≥0) : ℝ))⁻¹ * brownianGridIncrement t w j

theorem measurable_brownianGridStandardIncrement {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    Measurable (brownianGridStandardIncrement t) := by
  apply measurable_pi_iff.mpr
  intro j
  exact ((measurable_pi_apply j).comp (measurable_brownianGridIncrement t)).const_mul _

theorem hasLaw_brownianGridStandardIncrement {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t)
    {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μ) :
    HasLaw (brownianGridStandardIncrement t) (Measure.pi fun _ : Fin n => gaussianReal 0 1) μ := by
  let d (j : Fin n) := t j.succ - t j.castSucc
  let ν (j : Fin n) := gaussianReal 0 (d j)
  let f (j : Fin n) (x : ℝ) := (Real.sqrt (d j : ℝ))⁻¹ * x
  have hf (j : Fin n) : Measurable (f j) := measurable_id.const_mul _
  have hm (j : Fin n) : MeasurePreserving (f j) (ν j) (gaussianReal 0 1) := by
    refine ⟨hf j, ?_⟩
    have hd : 0 < d j := by dsimp [d]; exact tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
    have hd' : 0 < (d j : ℝ) := NNReal.coe_pos.mpr hd
    dsimp [f, ν]
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    change (Real.sqrt (d j : ℝ))⁻¹ ^ 2 * (d j : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt hd'.le, inv_mul_cancel₀ hd'.ne']
  exact (measurePreserving_pi _ _ hm).hasLaw.comp (hasLaw_brownianGridIncrement ht.monotone hB)

/-- Realize any finite product of scalar couplings over the exact Brownian
path law by equating its Gaussian coordinates to the standardized increments. -/
theorem exists_brownianGridCoupling {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t)
    {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (w : OneSidedRealPath) => w u) μ)
    (κ : Fin n → Measure (ℝ × ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hκ : ∀ j, (κ j).map Prod.snd = gaussianReal 0 1) :
    ∃ ρ : Measure (OneSidedRealPath × (Fin n → ℝ × ℝ)),
      MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ (Measure.pi κ) ∧
      ∀ᵐ p ∂ρ, ∀ j : Fin n, brownianGridStandardIncrement t p.1 j = (p.2 j).2 := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let sndRow (a : Fin n → ℝ × ℝ) (j : Fin n) := (a j).2
  have hProj (j : Fin n) : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (κ j) (gaussianReal 0 1) :=
    ⟨measurable_snd, hκ j⟩
  have hRow : MeasurePreserving sndRow (Measure.pi κ)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := measurePreserving_pi _ _ hProj
  obtain ⟨ρ, hFirst, hSecond, hAgree⟩ := exists_observationCoupling μ (Measure.pi κ)
    (measurable_brownianGridStandardIncrement t) hRow.measurable
    ((hasLaw_brownianGridStandardIncrement ht hB).map_eq.trans hRow.map_eq.symm)
  exact ⟨ρ, hFirst, hSecond, hAgree.mono fun p hp j => congrFun hp j⟩

end SineBetaMom

end
