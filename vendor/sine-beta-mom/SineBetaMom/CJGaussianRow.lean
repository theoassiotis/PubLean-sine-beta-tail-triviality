module

public import SineBetaMom.CJGaussianClock
public import SineBetaMom.CJGaussianCoupling
public import SineBetaMom.BrownianIncrementCoupling
public import SineBetaMom.CJHyperbolicCoefficientFinite
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set

namespace SineBetaMom

theorem finiteVerblunskyShape_pos_castSucc {β : ℝ} (hβ : 0 < β) {n : ℕ} (j : Fin n) :
    0 < finiteVerblunskyShape β j.castSucc := by
  rw [finiteVerblunskyShape_castSucc]
  exact div_pos (mul_pos hβ (by exact_mod_cast Nat.sub_pos_of_lt j.isLt)) (by norm_num)

/-- The first row couples the vertical steps, the second row couples the
horizontal steps, and the last variable is the independent terminal Pearson
coefficient. -/
abbrev CJGaussianRowAux (n : ℕ) := ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) × ℝ

instance (n : ℕ) : StandardBorelSpace (CJGaussianRowAux n) := by
  let : StandardBorelSpace (Fin n → ℝ × ℝ) := inferInstance
  let : StandardBorelSpace ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

noncomputable def cjGaussianRowAuxLaw (β δ : ℝ) (n : ℕ) : Measure (CJGaussianRowAux n) :=
  ((Measure.pi fun j : Fin n => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)).prod
    (Measure.pi fun j : Fin n => cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc))).prod
    (cjPearsonLaw (δ+1))

theorem cjGaussianRowAuxLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    IsProbabilityMeasure (cjGaussianRowAuxLaw β δ n) := by
  let (j : Fin n) := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let (j : Fin n) := cjGaussianPearsonCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  unfold cjGaussianRowAuxLaw
  infer_instance

private def cjGaussianAuxGaussian {n : ℕ} (r : CJGaussianRowAux n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun j => (r.1.1 j).2, fun j => (r.1.2 j).2)

private theorem measurePreserving_cjGaussianAuxGaussian {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (n : ℕ) : MeasurePreserving (cjGaussianAuxGaussian (n := n)) (cjGaussianRowAuxLaw β δ n)
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  let (j : Fin n) := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let (j : Fin n) := cjGaussianPearsonCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have hB (j : Fin n) : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
      (cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)) (gaussianReal 0 1) :=
    ⟨measurable_snd, (cjGaussianBetaPrimeCoupling_marginals hδ (finiteVerblunskyShape_pos_castSucc hβ j)).2⟩
  have hW (j : Fin n) : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
      (cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc)) (gaussianReal 0 1) :=
    ⟨measurable_snd, (cjGaussianPearsonCoupling_marginals hδ (finiteVerblunskyShape_pos_castSucc hβ j)).2⟩
  exact ((measurePreserving_pi _ _ hB).prod (measurePreserving_pi _ _ hW)).comp measurePreserving_fst

/-- Couple an exact finite auxiliary row with the full pair of Brownian
paths. Each standard Gaussian coordinate agrees with the corresponding
path increment, and both marginals are exact. -/
theorem exists_cjGaussianRowCoupling {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ)
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) :
    ∃ ρ : Measure ((OneSidedRealPath × OneSidedRealPath) × CJGaussianRowAux n),
      IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (μB.prod μW) ∧
      MeasurePreserving Prod.snd ρ (cjGaussianRowAuxLaw β δ n) ∧
      ∀ᵐ p ∂ρ, ∀ j : Fin n,
        brownianGridStandardIncrement (cjGaussianGrid β n) p.1.1 j = (p.2.1.1 j).2 ∧
        brownianGridStandardIncrement (cjGaussianGrid β n) p.1.2 j = (p.2.1.2 j).2 := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjGaussianRowAuxLaw β δ n) := cjGaussianRowAuxLaw_isProbabilityMeasure hβ hδ n
  have hM := measurable_brownianGridStandardIncrement (cjGaussianGrid β n)
  have hG₁ := (hasLaw_brownianGridStandardIncrement (strictMono_cjGaussianGrid hβ n) hB).map_eq
  have hG₂ := (hasLaw_brownianGridStandardIncrement (strictMono_cjGaussianGrid hβ n) hW).map_eq
  have hAux := measurePreserving_cjGaussianAuxGaussian hβ hδ n
  have hZ : (μB.prod μW).map
      (Prod.map (brownianGridStandardIncrement (cjGaussianGrid β n))
        (brownianGridStandardIncrement (cjGaussianGrid β n))) =
      (cjGaussianRowAuxLaw β δ n).map cjGaussianAuxGaussian := by
    rw [← Measure.map_prod_map _ _ hM hM, hG₁, hG₂, hAux.map_eq]
  obtain ⟨ρ, hF, hS, hAgree⟩ := exists_observationCoupling (μB.prod μW)
    (cjGaussianRowAuxLaw β δ n) (hM.prodMap hM) hAux.measurable hZ
  refine ⟨ρ, (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp ?_, hF, hS, ?_⟩
  · rw [hF.map_eq]; infer_instance
  · filter_upwards [hAgree] with p hp
    intro j
    exact ⟨congrFun (congrArg Prod.fst hp) j, congrFun (congrArg Prod.snd hp) j⟩

end SineBetaMom

end
