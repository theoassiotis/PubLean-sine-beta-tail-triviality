module

public import SineBetaMom.PhaseNoiseIsometry
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaMom

/-- The three centered quadratic features of a planar Brownian increment. -/
def brownianQuadraticFeature (i : Fin 3) (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  ![z.1^2-v, z.1*z.2, z.2^2-v] i

theorem measurable_brownianQuadraticFeature (i : Fin 3) (v : ℝ) :
    Measurable (brownianQuadraticFeature i v) := by
  fin_cases i
  · change Measurable (fun z : ℝ × ℝ => z.1^2-v)
    fun_prop
  · change Measurable (fun z : ℝ × ℝ => z.1*z.2)
    fun_prop
  · change Measurable (fun z : ℝ × ℝ => z.2^2-v)
    fun_prop

private theorem gaussianUnit_square_memLp :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow' (p := 4)
  convert h using 1
  funext x
  rw [Real.norm_eq_abs]
  calc
    (x^2)^2 = (|x|^2)^2 := by rw [sq_abs]
    _ = |x|^4 := by ring

private theorem gaussianUnit_square_mean :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have hMean : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
  change (∫ x : ℝ, id x ^ 2 ∂gaussianReal 0 1) = 1
  rw [← variance_of_integral_eq_zero measurable_id.aemeasurable hMean,
    variance_id_gaussianReal]
  rfl

private theorem std_quadraticFeature_moments (i : Fin 3) :
    let G := gaussianReal 0 1
    MemLp (brownianQuadraticFeature i 1) 2 (G.prod G) ∧
      (∫ z, brownianQuadraticFeature i 1 z ∂G.prod G) = 0 := by
  let G := gaussianReal 0 1
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) G (G.prod G) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) G (G.prod G) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hS (p : ℝ × ℝ → ℝ) (hp : HasLaw p G (G.prod G)) :
      MemLp (fun z => (p z)^2-1) 2 (G.prod G) ∧
        (∫ z, (p z)^2-1 ∂G.prod G) = 0 := by
    have hLp' : MemLp (fun z => (p z)^2) 2 (G.prod G) :=
      (memLp_map_measure_iff (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
        hp.aemeasurable).mp (hp.map_eq.symm ▸ gaussianUnit_square_memLp)
    have hm : (∫ z, (p z)^2 ∂G.prod G) = ∫ z : ℝ, z^2 ∂G :=
      hp.integral_comp (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
    refine ⟨hLp'.sub (memLp_const 1), ?_⟩
    rw [integral_sub (hLp'.integrable (by norm_num)) (integrable_const _)]
    change (∫ z, (p z)^2 ∂G.prod G) - _ = _
    rw [hm, gaussianUnit_square_mean]
    simp
  fin_cases i
  · exact hS Prod.fst hX
  · change MemLp (fun z : ℝ × ℝ => z.1*z.2) 2 (G.prod G) ∧
      (∫ z : ℝ × ℝ, z.1*z.2 ∂G.prod G) = 0
    constructor
    · apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      simp_rw [mul_pow]
      exact (gaussianUnit_square_memLp.integrable (by norm_num)).mul_prod
        (gaussianUnit_square_memLp.integrable (by norm_num))
    · rw [integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
      simp [G, integral_id_gaussianReal]
  · exact hS Prod.snd hY

/-- A fixed finite reference constant for each centered quadratic feature. -/
noncomputable def brownianQuadraticVariance (i : Fin 3) : ℝ :=
  ∫ z, (brownianQuadraticFeature i 1 z)^2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

theorem brownianQuadraticVariance_nonneg (i : Fin 3) : 0 ≤ brownianQuadraticVariance i :=
  integral_nonneg fun _ => sq_nonneg _

/-- Each feature of the exact Brownian increment is centered, square
integrable, and has second moment proportional to the squared width. -/
theorem brownianQuadraticFeature_increment_moments {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) (i : Fin 3) :
    let F (ω : P.Sample) := brownianQuadraticFeature i (b-a) (noiseIncrement P a b ω)
    MemLp F 2 P.law ∧ (∫ ω, F ω ∂P.law) = 0 ∧
      (∫ ω, (F ω)^2 ∂P.law) = (b-a)^2 * brownianQuadraticVariance i := by
  let v := Real.toNNReal (b-a)
  let G := gaussianReal 0 v
  let S := gaussianReal 0 1
  let r := Real.sqrt (b-a)
  have hr : r^2 = b-a := Real.sq_sqrt (sub_nonneg.mpr hab)
  have hv : NNReal.mk (r^2) (sq_nonneg r) = v :=
    NNReal.eq (hr.trans (Real.coe_toNNReal _ (sub_nonneg.mpr hab)).symm)
  have hR : MeasurePreserving (fun z : ℝ => r*z) S G := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hv]
  let Q := brownianQuadraticFeature i (b-a)
  have hScale (z : ℝ × ℝ) : Q (r*z.1, r*z.2) = (b-a)*brownianQuadraticFeature i 1 z := by
    fin_cases i
    · change (r*z.1)^2-(b-a) = (b-a)*(z.1^2-1)
      rw [mul_pow, hr]
      ring
    · change (r*z.1)*(r*z.2) = (b-a)*(z.1*z.2)
      rw [← hr]
      ring
    · change (r*z.2)^2-(b-a) = (b-a)*(z.2^2-1)
      rw [mul_pow, hr]
      ring
  have hStd := std_quadraticFeature_moments i
  have hMap := hR.prod hR
  have hQ : MemLp Q 2 (G.prod G) := by
    rw [← hMap.map_eq, memLp_map_measure_iff (measurable_brownianQuadraticFeature i _).aestronglyMeasurable
      hMap.measurable.aemeasurable]
    change MemLp (fun z : ℝ × ℝ => Q (r*z.1, r*z.2)) 2 (S.prod S)
    simp_rw [hScale]
    exact hStd.1.const_mul (b-a)
  have hInc := noiseIncrement_hasLaw hP hab
  refine ⟨(memLp_map_measure_iff (measurable_brownianQuadraticFeature i _).aestronglyMeasurable
    hInc.aemeasurable).mp (hInc.map_eq.symm ▸ hQ), ?_, ?_⟩
  · have hCopy : (∫ ω, Q (noiseIncrement P a b ω) ∂P.law) = ∫ z, Q z ∂G.prod G :=
      hInc.integral_comp (measurable_brownianQuadraticFeature i _).aestronglyMeasurable
    change (∫ ω, Q (noiseIncrement P a b ω) ∂P.law) = 0
    rw [hCopy]
    rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable
      (measurable_brownianQuadraticFeature i _).aestronglyMeasurable]
    change (∫ z : ℝ × ℝ, Q (r*z.1, r*z.2) ∂S.prod S) = 0
    have hZero : (∫ z, brownianQuadraticFeature i 1 z ∂S.prod S) = 0 := hStd.2
    simp only [hScale, integral_const_mul, hZero, mul_zero]
  · have hCopy : (∫ ω, (Q (noiseIncrement P a b ω))^2 ∂P.law) = ∫ z, (Q z)^2 ∂G.prod G :=
      hInc.integral_comp ((measurable_brownianQuadraticFeature i _).pow_const (2 : ℕ)).aestronglyMeasurable
    change (∫ ω, (Q (noiseIncrement P a b ω))^2 ∂P.law) = _
    rw [hCopy]
    rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable
      ((measurable_brownianQuadraticFeature i _).pow_const (2 : ℕ)).aestronglyMeasurable]
    change (∫ z : ℝ × ℝ, (Q (r*z.1, r*z.2))^2 ∂S.prod S) = _
    simp only [hScale, mul_pow, integral_const_mul, brownianQuadraticVariance]
    rfl

end SineBetaMom

end
