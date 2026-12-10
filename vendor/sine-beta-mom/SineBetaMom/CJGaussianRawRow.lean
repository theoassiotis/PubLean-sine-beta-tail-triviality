module

public import SineBetaMom.CJGaussianRow
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- Invert the vertical normalization on the exact finite Beta-prime law. -/
noncomputable def cjGaussianVerticalUnscale (s x : ℝ) : ℝ :=
  1 + Real.sqrt (2/s) * x

theorem cjGaussianVerticalUnscale_scale {s : ℝ} (hs : 0 < s) (y : ℝ) :
    cjGaussianVerticalUnscale s (cjGaussianBetaPrimeScale s y) = y := by
  unfold cjGaussianVerticalUnscale cjGaussianBetaPrimeScale
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show (2/s)*(s/2) = 1 by field_simp,
    Real.sqrt_one, one_mul]
  ring

/-- Invert the horizontal normalization on the exact finite Pearson law. -/
noncomputable def cjGaussianHorizontalUnscale (s x : ℝ) : ℝ := x / Real.sqrt (2*s)

theorem cjGaussianHorizontalUnscale_scale {s : ℝ} (hs : 0 < s) (y : ℝ) :
    cjGaussianHorizontalUnscale s (Real.sqrt (2*s) * y) = y := by
  unfold cjGaussianHorizontalUnscale
  have h : Real.sqrt (2*s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

theorem measurePreserving_cjGaussianVerticalUnscale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    MeasurePreserving (cjGaussianVerticalUnscale s) (cjGaussianBetaPrimeLaw s δ)
      (cjBetaPrimeLaw s (s+2*δ+1)) := by
  have hm : Measurable (cjGaussianVerticalUnscale s) := by unfold cjGaussianVerticalUnscale; fun_prop
  refine ⟨hm, ?_⟩
  rw [← map_cjBetaPrimeLaw_cjGaussianBetaPrimeScale hs δ,
    Measure.map_map hm (measurable_cjGaussianBetaPrimeScale s),
    show cjGaussianVerticalUnscale s ∘ cjGaussianBetaPrimeScale s = id from
      funext (cjGaussianVerticalUnscale_scale hs), Measure.map_id]

theorem measurePreserving_cjGaussianHorizontalUnscale {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    MeasurePreserving (cjGaussianHorizontalUnscale s) (cjGaussianPearsonLaw δ s)
      (cjPearsonLaw (s+δ+1)) := by
  have hm : Measurable (cjGaussianHorizontalUnscale s) := by unfold cjGaussianHorizontalUnscale; fun_prop
  refine ⟨hm, ?_⟩
  rw [← map_cjPearsonLaw_gaussianScale hs δ, Measure.map_map hm (by fun_prop),
    show cjGaussianHorizontalUnscale s ∘ (fun y : ℝ => Real.sqrt (2*s) * y) = id from
      funext (cjGaussianHorizontalUnscale_scale hs), Measure.map_id]

/-- Read the original finite hyperbolic row from the Gaussian coupling.
The terminal step has zero height and its independently sampled Pearson
horizontal coordinate. -/
noncomputable def cjGaussianAuxRawRow (β : ℝ) {n : ℕ} (r : CJGaussianRowAux n) : Fin (n+1) → ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ × ℝ) (Fin.last n)).symm
    ((0, r.2), fun j =>
      (cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.1 j).1,
        cjGaussianHorizontalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.2 j).1))

theorem cjGaussianAuxRawRow_castSucc (β : ℝ) {n : ℕ} (r : CJGaussianRowAux n) (j : Fin n) :
    cjGaussianAuxRawRow β r j.castSucc =
      (cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.1 j).1,
        cjGaussianHorizontalUnscale (finiteVerblunskyShape β j.castSucc) (r.1.2 j).1) := by
  simp [cjGaussianAuxRawRow, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem cjGaussianAuxRawRow_last (β : ℝ) {n : ℕ} (r : CJGaussianRowAux n) :
    cjGaussianAuxRawRow β r (Fin.last n) = (0, r.2) := by
  simp [cjGaussianAuxRawRow, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem measurePreserving_cjGaussianAuxRawRow {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (cjGaussianAuxRawRow β (n := n)) (cjGaussianRowAuxLaw β δ n)
      (Measure.pi fun j : Fin (n+1) => finiteCJHyperbolicLaw β δ j) := by
  let s (j : Fin n) := finiteVerblunskyShape β j.castSucc
  let U (j : Fin n) := cjGaussianBetaPrimeCoupling δ (s j)
  let V (j : Fin n) := cjGaussianPearsonCoupling δ (s j)
  let μ₀ (j : Fin n) := cjBetaPrimeLaw (s j) (s j+2*δ+1)
  let ν₀ (j : Fin n) := cjPearsonLaw (s j+δ+1)
  let terminal := cjPearsonLaw (δ+1)
  let terminal' := (Measure.dirac (0 : ℝ)).prod terminal
  let (j : Fin n) : IsProbabilityMeasure (U j) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let (j : Fin n) : IsProbabilityMeasure (V j) :=
    cjGaussianPearsonCoupling_isProbabilityMeasure hδ (finiteVerblunskyShape_pos_castSucc hβ j)
  let (j : Fin n) : IsProbabilityMeasure (μ₀ j) := by
    have hs := finiteVerblunskyShape_pos_castSucc hβ j
    have h := cjBetaPrimeLaw_fact30_isProbabilityMeasure (a := 2 * s j) (by positivity) hδ
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  let (j : Fin n) : IsProbabilityMeasure (ν₀ j) :=
    cjPearsonLaw_isProbabilityMeasure (by have := finiteVerblunskyShape_pos_castSucc hβ j; dsimp [s]; linarith)
  let : IsProbabilityMeasure terminal := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have hp (j : Fin n) : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (U j) (cjGaussianBetaPrimeLaw (s j) δ) :=
    ⟨measurable_fst, (cjGaussianBetaPrimeCoupling_marginals hδ (finiteVerblunskyShape_pos_castSucc hβ j)).1⟩
  have hq (j : Fin n) : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (V j) (cjGaussianPearsonLaw δ (s j)) :=
    ⟨measurable_fst, (cjGaussianPearsonCoupling_marginals hδ (finiteVerblunskyShape_pos_castSucc hβ j)).1⟩
  have hV (j : Fin n) : MeasurePreserving (fun z => cjGaussianVerticalUnscale (s j) z.1) (U j) (μ₀ j) :=
    (measurePreserving_cjGaussianVerticalUnscale (finiteVerblunskyShape_pos_castSucc hβ j) δ).comp (hp j)
  have hH (j : Fin n) : MeasurePreserving (fun z => cjGaussianHorizontalUnscale (s j) z.1) (V j) (ν₀ j) :=
    (measurePreserving_cjGaussianHorizontalUnscale (finiteVerblunskyShape_pos_castSucc hβ j) δ).comp (hq j)
  have hT : MeasurePreserving (Prod.mk (0 : ℝ)) terminal terminal' :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod 0).symm⟩
  have hDisk := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ₀ ν₀).symm.comp
    ((measurePreserving_pi _ _ hV).prod (measurePreserving_pi _ _ hH))
  let ν (j : Fin (n+1)) := finiteCJHyperbolicLaw β δ j
  let (j : Fin (n+1)) := finiteCJHyperbolicLaw_isProbabilityMeasure hβ hδ j
  have hInsert := (measurePreserving_piFinSuccAbove ν (Fin.last n)).symm
  have hLast : ν (Fin.last n) = terminal' := by simp [ν, finiteCJHyperbolicLaw, terminal', terminal]
  have hOther : (fun j : Fin n => ν ((Fin.last n).succAbove j)) = fun j => (μ₀ j).prod (ν₀ j) := by
    funext j
    simp [ν, finiteCJHyperbolicLaw, μ₀, ν₀, s, j.isLt]
  rw [hLast, hOther] at hInsert
  exact hInsert.comp (Measure.measurePreserving_swap.comp (hDisk.prod hT))

end SineBetaMom

end
