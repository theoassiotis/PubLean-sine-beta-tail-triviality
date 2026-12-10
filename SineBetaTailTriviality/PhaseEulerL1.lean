module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import OrbitalBeta.Foundations.GaussianFourthMoment
public import SineBetaMom.BrownianPredictableRotationMesh
public import SineBetaMom.PhaseEuler
public import SineBetaMom.PhaseEulerUniform
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaMom

/-- A centered planar Gaussian increment with independent coordinates of
variance `v`, on the canonical product space. -/
noncomputable def phaseEulerGaussianLaw (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 v).prod (gaussianReal 0 v)

instance (v : ℝ≥0) : IsProbabilityMeasure (phaseEulerGaussianLaw v) := by
  unfold phaseEulerGaussianLaw
  infer_instance

/-- The Euler increment with the unmodified Sineβ phase noise coefficients.
The parameter `drift` is the full deterministic drift increment for this step. -/
noncomputable def phaseEulerL1Step (drift x : ℝ) (z : ℝ × ℝ) : ℝ :=
  x + drift + (Real.cos x - 1) * z.1 + Real.sin x * z.2

/-- Both states use the same drift and the same fresh planar increment. -/
noncomputable def phaseEulerL1PairStep (drift : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (phaseEulerL1Step drift p.1.1 p.2, phaseEulerL1Step drift p.1.2 p.2)

theorem continuous_phaseEulerL1PairStep (drift : ℝ) :
    Continuous (phaseEulerL1PairStep drift) := by
  unfold phaseEulerL1PairStep phaseEulerL1Step
  fun_prop

/-- The deterministic terminal value of the finite Euler recursion on a
vector of drift increments and a vector of planar noise increments. -/
noncomputable def phaseEulerDeterministicFold (x₀ : ℝ) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ × ℝ) → ℝ
  | 0, _, _ => x₀
  | n+1, drift, z =>
    phaseEulerL1Step (drift (Fin.last n))
      (phaseEulerDeterministicFold x₀ (fun i : Fin n => drift i.castSucc) (fun i => z i.castSucc))
      (z (Fin.last n))

/-- The deterministic Euler recursion is continuous jointly in its starting
position and the complete finite input vector, for any fixed drifts. -/
theorem continuous_phaseEulerDeterministicFold_with_start {n : ℕ} (drift : Fin n → ℝ) :
    Continuous (fun p : ℝ × (Fin n → ℝ × ℝ) => phaseEulerDeterministicFold p.1 drift p.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    let d (i : Fin n) := drift i.castSucc
    let initialPart (p : ℝ × (Fin (n+1) → ℝ × ℝ)) :=
      (p.1, fun i : Fin n => p.2 i.castSucc)
    have hPrefix : Continuous initialPart :=
      continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    have hLast : Continuous (fun p : ℝ × (Fin (n+1) → ℝ × ℝ) => p.2 (Fin.last n)) :=
      (continuous_apply (Fin.last n)).comp continuous_snd
    have hStep : Continuous (fun p : ℝ × (ℝ × ℝ) => phaseEulerL1Step (drift (Fin.last n)) p.1 p.2) := by
      unfold phaseEulerL1Step
      fun_prop
    exact hStep.comp (((ih d).comp hPrefix).prodMk hLast)

theorem continuous_phaseEulerDeterministicFold {n : ℕ} (x₀ : ℝ) (drift : Fin n → ℝ) :
    Continuous (phaseEulerDeterministicFold x₀ drift) :=
  (continuous_phaseEulerDeterministicFold_with_start drift).comp (continuous_const.prodMk continuous_id)

/-- The fold agrees with any trajectory satisfying its specified steps. -/
theorem phaseEulerDeterministicFold_eq_of_steps (x₀ : ℝ) {n : ℕ}
    (drift : Fin n → ℝ) (z : Fin n → ℝ × ℝ) {X : ℕ → ℝ} (h0 : X 0 = x₀)
    (hStep : ∀ i : Fin n, X (i.val + 1) = phaseEulerL1Step (drift i) (X i.val) (z i)) :
    phaseEulerDeterministicFold x₀ drift z = X n := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [phaseEulerDeterministicFold,
      ih (fun i : Fin n => drift i.castSucc) (fun i : Fin n => z i.castSucc)
        (fun i => hStep i.castSucc)]
    exact (hStep (Fin.last n)).symm

/-- The zero-start phase terminal map on a variable deterministic grid.
Each drift is exactly the spectral-clock increment on its cell. -/
noncomputable def phaseEulerDeterministicTerminal (β spectral : ℝ) (t : ℕ → ℝ)
    {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  phaseEulerDeterministicFold 0
    (fun i => phaseEulerSpectral β spectral (t (i.val+1)) - phaseEulerSpectral β spectral (t i.val)) z

theorem continuous_phaseEulerDeterministicTerminal (β spectral : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    Continuous (phaseEulerDeterministicTerminal β spectral t (n := n)) :=
  continuous_phaseEulerDeterministicFold 0 _

/-- The same terminal map with the pinned project's uniform mesh. -/
noncomputable def phaseEulerDeterministicUniformTerminal (β spectral a b : ℝ) {n : ℕ}
    (z : Fin n → ℝ × ℝ) : ℝ :=
  phaseEulerDeterministicTerminal β spectral (phaseEulerUniformGrid a b n) z

theorem continuous_phaseEulerDeterministicUniformTerminal (β spectral a b : ℝ) (n : ℕ) :
    Continuous (phaseEulerDeterministicUniformTerminal β spectral a b (n := n)) :=
  continuous_phaseEulerDeterministicTerminal β spectral (phaseEulerUniformGrid a b n) n

/-- Evaluation on the actual increments exactly gives the checked zero-start
Euler path at the terminal grid index, for parameter `δ = 0`. -/
theorem phaseEulerDeterministicTerminal_eq_phaseEulerGrid (P : PhaseModel) (β spectral : ℝ)
    (t : ℕ → ℝ) (n : ℕ) (ω : P.Sample) :
    phaseEulerDeterministicTerminal β spectral t
      (fun i : Fin n => noiseIncrement P (t i.val) (t (i.val+1)) ω) =
      phaseEulerGrid P β 0 spectral t (fun _ => 0) n ω := by
  unfold phaseEulerDeterministicTerminal
  refine phaseEulerDeterministicFold_eq_of_steps 0 _ _
    (X := fun k => phaseEulerGrid P β 0 spectral t (fun _ => 0) k ω) rfl ?_
  intro i
  simp [phaseEulerGrid, phaseEulerStep, phaseEulerL1Step]
  ring

/-- The uniform grid terminal map also agrees with the checked Euler
interpolant at the right endpoint when the grid has positive rank. -/
theorem phaseEulerDeterministicUniformTerminal_eq_phaseEulerUniform (P : PhaseModel)
    (β spectral : ℝ) {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) (ω : P.Sample) :
    phaseEulerDeterministicUniformTerminal β spectral a b (fun i : Fin n =>
      noiseIncrement P (phaseEulerUniformGrid a b n i.val) (phaseEulerUniformGrid a b n (i.val+1)) ω) =
      phaseEulerUniform P β 0 spectral a b n (fun _ => 0) b ω := by
  unfold phaseEulerDeterministicUniformTerminal phaseEulerUniform
  rw [phaseEulerDeterministicTerminal_eq_phaseEulerGrid]
  have h := phaseEulerInterpolated_at_grid (P := P) (β := β) (δ := 0) (spectral := spectral)
    (monotone_phaseEulerUniformGrid hab n) (fun _ => 0) (le_rfl : n ≤ n) ω
  rw [phaseEulerUniformGrid_last a b hn] at h
  exact h.symm

/-- The sharp Euclidean Lipschitz bound of `x ↦ (cos x - 1, sin x)`,
written in squared coordinates. -/
theorem phaseEuler_coefficient_sq_le (x y : ℝ) :
    (Real.cos x - Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 ≤ (x - y) ^ 2 := by
  calc
    _ = 4 * Real.sin ((x - y) / 2) ^ 2 *
        (Real.sin ((x + y) / 2) ^ 2 + Real.cos ((x + y) / 2) ^ 2) := by
      rw [Real.cos_sub_cos, Real.sin_sub_sin]
      ring
    _ = 4 * Real.sin ((x - y) / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    _ ≤ _ := by
      have h := Real.abs_sin_le_abs (x := (x - y) / 2)
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simp only [sq_abs] at hSq
      nlinarith only [hSq]

/-- The fourth power controls the contribution from the negative branch of
the absolute value. -/
theorem abs_one_add_le_add_fourth (u : ℝ) : |1 + u| ≤ 1 + u + 2 * u ^ 4 := by
  by_cases h : 0 ≤ 1 + u
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_neg (lt_of_not_ge h)]
    have hU : 1 ≤ -u := by linarith
    have hPow : -u ≤ (-u) ^ 4 := by
      calc
        _ = (-u) * 1 := (mul_one _).symm
        _ ≤ (-u) * (-u) ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hU) (zero_le_one.trans hU)
        _ = _ := by ring
    rw [show (-u) ^ 4 = u ^ 4 by ring] at hPow
    linarith

private theorem phaseEulerGaussian_linear_hasLaw (v : ℝ≥0) (a b : ℝ) :
    HasLaw (fun z : ℝ × ℝ => a * z.1 + b * z.2)
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (a ^ 2 + b ^ 2)))) (phaseEulerGaussianLaw v) := by
  let G := gaussianReal 0 v
  have hFst : HasLaw Prod.fst G (G.prod G) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hSnd : HasLaw Prod.snd G (G.prod G) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hI : IndepFun (fun z : ℝ × ℝ => a * z.1) (fun z : ℝ × ℝ => b * z.2) (G.prod G) :=
    indepFun_prod (X := fun x : ℝ => a * x) (Y := fun y : ℝ => b * y) (by fun_prop) (by fun_prop)
  refine ⟨(by fun_prop : Measurable (fun z : ℝ × ℝ => a * z.1 + b * z.2)).aemeasurable, ?_⟩
  have hMap := gaussianReal_add_gaussianReal_of_indepFun hI
    (gaussianReal_const_mul hFst a) (gaussianReal_const_mul hSnd b)
  change (G.prod G).map (fun z : ℝ × ℝ => a * z.1 + b * z.2) = _
  rw [show (fun z : ℝ × ℝ => a * z.1 + b * z.2) =
    (fun z : ℝ × ℝ => a * z.1) + (fun z : ℝ × ℝ => b * z.2) from rfl, hMap]
  simp only [mul_zero, add_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

private theorem integrable_abs_one_add_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => |1 + x|) (gaussianReal 0 v) := by
  have hId : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact ((integrable_const (1 : ℝ)).add hId).abs

/-- The scalar Gaussian section bound. In particular there is no term
linear in the variance, as the term linear in the increment has mean zero. -/
theorem integral_abs_one_add_gaussianReal_le (v : ℝ≥0) :
    (∫ x : ℝ, |1 + x| ∂gaussianReal 0 v) ≤ 1 + 6 * (v : ℝ) ^ 2 := by
  have hId : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hPow : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow' (p := 4)
    simpa only [id_eq, Real.norm_eq_abs, (show Even (4 : ℕ) by decide).pow_abs] using h
  have hAdd : Integrable (fun x : ℝ => 1 + x) (gaussianReal 0 v) := (integrable_const _).add hId
  have hFourth : Integrable (fun x : ℝ => 2 * x ^ 4) (gaussianReal 0 v) := hPow.const_mul 2
  calc
    _ ≤ ∫ x : ℝ, 1 + x + 2 * x ^ 4 ∂gaussianReal 0 v :=
      integral_mono (integrable_abs_one_add_gaussianReal v) (hAdd.add hFourth) abs_one_add_le_add_fourth
    _ = _ := by
      rw [integral_add hAdd hFourth,
        integral_add (integrable_const _) hId, integral_const, integral_id_gaussianReal,
        integral_const_mul, OrbitalBeta.Foundations.integral_pow_four_gaussianReal_zero]
      simp
      ring

private theorem phaseEuler_divided_coefficient_sq_le (x y : ℝ) :
    ((Real.cos x - Real.cos y) / (x - y)) ^ 2 +
      ((Real.sin x - Real.sin y) / (x - y)) ^ 2 ≤ 1 := by
  by_cases hxy : x = y
  · subst y
    norm_num
  · rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]
    exact phaseEuler_coefficient_sq_le x y

/-- The Euler differences are multiplied by `1` plus the divided noise
coefficient dotted with the fresh increment. The same formula holds at equality. -/
theorem phaseEulerL1Step_sub (drift x y : ℝ) (z : ℝ × ℝ) :
    phaseEulerL1Step drift x z - phaseEulerL1Step drift y z =
      (x - y) * (1 + (((Real.cos x - Real.cos y) / (x - y)) * z.1 +
        ((Real.sin x - Real.sin y) / (x - y)) * z.2)) := by
  by_cases hxy : x = y
  · subst y
    simp
  · unfold phaseEulerL1Step
    field_simp [sub_ne_zero.mpr hxy]
    ring

/-- One-step estimate with the preceding pair held fixed. -/
theorem lintegral_phaseEulerL1PairStep_section_le (v : ℝ≥0) (drift : ℝ) (p : ℝ × ℝ) :
    (∫⁻ z, ENNReal.ofReal |(phaseEulerL1PairStep drift (p,z)).1 -
      (phaseEulerL1PairStep drift (p,z)).2| ∂phaseEulerGaussianLaw v) ≤
      ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) * ENNReal.ofReal |p.1 - p.2| := by
  let a := (Real.cos p.1 - Real.cos p.2) / (p.1 - p.2)
  let b := (Real.sin p.1 - Real.sin p.2) / (p.1 - p.2)
  let w := Real.toNNReal ((v : ℝ) * (a ^ 2 + b ^ 2))
  let U (z : ℝ × ℝ) := a * z.1 + b * z.2
  let f (t : ℝ) := ENNReal.ofReal |1 + t|
  have hU : Measurable U := by unfold U; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hLaw : HasLaw U (gaussianReal 0 w) (phaseEulerGaussianLaw v) :=
    phaseEulerGaussian_linear_hasLaw v a b
  have hCoeff : a ^ 2 + b ^ 2 ≤ 1 := phaseEuler_divided_coefficient_sq_le p.1 p.2
  have hwv : (w : ℝ) ≤ (v : ℝ) := by
    change (Real.toNNReal ((v : ℝ) * (a ^ 2 + b ^ 2)) : ℝ) ≤ v
    rw [Real.coe_toNNReal _ (by positivity)]
    exact mul_le_of_le_one_right v.coe_nonneg hCoeff
  have hBound : (∫⁻ z, f (U z) ∂phaseEulerGaussianLaw v) ≤
      ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) := by
    rw [← lintegral_map hf hU, hLaw.map_eq]
    change (∫⁻ t, ENNReal.ofReal |1 + t| ∂gaussianReal 0 w) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_abs_one_add_gaussianReal w)
      (ae_of_all _ fun _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hSq := pow_le_pow_left₀ w.coe_nonneg hwv 2
    exact (integral_abs_one_add_gaussianReal_le w).trans (by linarith only [hSq])
  have hFactor (z : ℝ × ℝ) :
      (phaseEulerL1PairStep drift (p,z)).1 - (phaseEulerL1PairStep drift (p,z)).2 =
        (p.1 - p.2) * (1 + U z) := phaseEulerL1Step_sub drift _ _ z
  calc
    _ = ENNReal.ofReal |p.1 - p.2| * (∫⁻ z, f (U z) ∂phaseEulerGaussianLaw v) := by
      simp_rw [hFactor, abs_mul, ENNReal.ofReal_mul (abs_nonneg (p.1 - p.2))]
      exact lintegral_const_mul _ (hf.comp hU)
    _ ≤ _ := by
      rw [mul_comm (ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2))]
      exact mul_le_mul_of_nonneg_left hBound bot_le

/-- One-step (L^1) estimate for an arbitrary preceding pair law and
independent fresh increment. The estimate also applies to a restricted law. -/
theorem lintegral_phaseEulerL1PairStep_le (μ : Measure (ℝ × ℝ)) (v : ℝ≥0) (drift : ℝ) :
    (∫⁻ p, ENNReal.ofReal |(phaseEulerL1PairStep drift p).1 - (phaseEulerL1PairStep drift p).2|
      ∂μ.prod (phaseEulerGaussianLaw v)) ≤
      ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) * (∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂μ) := by
  let F := phaseEulerL1PairStep drift
  have hF : Continuous F := continuous_phaseEulerL1PairStep drift
  have hM : Measurable (fun p => ENNReal.ofReal |(F p).1 - (F p).2|) :=
    (hF.fst.sub hF.snd).abs.measurable.ennreal_ofReal
  rw [lintegral_prod _ hM.aemeasurable]
  refine (lintegral_mono (g := fun p => ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) *
    ENNReal.ofReal |p.1 - p.2|) (lintegral_phaseEulerL1PairStep_section_le v drift)).trans_eq ?_
  exact lintegral_const_mul _
    ((by fun_prop : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|)).ennreal_ofReal)

                                                                      
                                                    
theorem lintegral_phaseEulerL1Step_of_fresh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : ℝ≥0) (drift : ℝ) {X Z : Ω → ℝ × ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (hFresh : μ.map (fun ω => (X ω, Z ω)) = (μ.map X).prod (phaseEulerGaussianLaw v)) :
    (∫⁻ ω, ENNReal.ofReal |(phaseEulerL1PairStep drift (X ω,Z ω)).1 -
      (phaseEulerL1PairStep drift (X ω,Z ω)).2| ∂μ) ≤
      ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) * (∫⁻ ω, ENNReal.ofReal |(X ω).1 - (X ω).2| ∂μ) := by
  have hC := continuous_phaseEulerL1PairStep drift
  have hResponse : Measurable (fun p => ENNReal.ofReal
      |(phaseEulerL1PairStep drift p).1 - (phaseEulerL1PairStep drift p).2|) :=
    (hC.fst.sub hC.snd).abs.measurable.ennreal_ofReal
  have hDiff : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |p.1 - p.2|) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|)).ennreal_ofReal
  rw [← lintegral_map hResponse (hX.prodMk hZ), hFresh]
  exact (lintegral_phaseEulerL1PairStep_le (μ.map X) v drift).trans_eq (by rw [lintegral_map hDiff hX])

/-- Iteration on a mesh, allowing different step variances and common drift
increments on each step. Only the exact product law at the current past
pair is needed, not a Gaussian path on an enlarged probability space. -/
theorem lintegral_phaseEulerL1_iterate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : ℕ → ℝ≥0) (drift : ℕ → ℝ) (X Z : ℕ → Ω → ℝ × ℝ)
    (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (hFresh : ∀ i, μ.map (fun ω => (X i ω, Z i ω)) = (μ.map (X i)).prod (phaseEulerGaussianLaw (v i)))
    (hStep : ∀ i, X (i+1) =ᵐ[μ] (fun ω => phaseEulerL1PairStep (drift i) (X i ω,Z i ω))) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal |(X n ω).1 - (X n ω).2| ∂μ) ≤
      (∏ i ∈ Finset.range n, ENNReal.ofReal (1 + 6 * (v i : ℝ) ^ 2)) *
        (∫⁻ ω, ENNReal.ofReal |(X 0 ω).1 - (X 0 ω).2| ∂μ) := by
  induction n with
  | zero => simp
  | succ i ih =>
    have hLocal := lintegral_phaseEulerL1Step_of_fresh μ (v i) (drift i) (hX i) (hZ i) (hFresh i)
    have hRec := lintegral_congr_ae ((hStep i).mono fun ω h => congrArg
      (fun p : ℝ × ℝ => ENNReal.ofReal |p.1 - p.2|) h)
    rw [hRec, Finset.prod_range_succ]
    exact hLocal.trans ((mul_le_mul_of_nonneg_left ih bot_le).trans_eq (by ac_rfl))

/-- On a uniform grid, every difference remains integrable and its (L^1)
norm grows by at most `(1 + 6*v^2)^n`. The initial phases separately need
not be integrable. -/
theorem integral_phaseEulerL1_iterate_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : ℝ≥0) (drift : ℕ → ℝ) (X Z : ℕ → Ω → ℝ × ℝ)
    (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (hFresh : ∀ i, μ.map (fun ω => (X i ω, Z i ω)) = (μ.map (X i)).prod (phaseEulerGaussianLaw v))
    (hStep : ∀ i, X (i+1) =ᵐ[μ] (fun ω => phaseEulerL1PairStep (drift i) (X i ω,Z i ω)))
    (hInitial : Integrable (fun ω => (X 0 ω).1 - (X 0 ω).2) μ) (n : ℕ) :
    Integrable (fun ω => (X n ω).1 - (X n ω).2) μ ∧
      (∫ ω, |(X n ω).1 - (X n ω).2| ∂μ) ≤
        (1 + 6 * (v : ℝ) ^ 2) ^ n * (∫ ω, |(X 0 ω).1 - (X 0 ω).2| ∂μ) := by
  have hIter : (∫⁻ ω, ENNReal.ofReal |(X n ω).1 - (X n ω).2| ∂μ) ≤
      ENNReal.ofReal (1 + 6 * (v : ℝ) ^ 2) ^ n *
        (∫⁻ ω, ENNReal.ofReal |(X 0 ω).1 - (X 0 ω).2| ∂μ) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      lintegral_phaseEulerL1_iterate μ (fun _ => v) drift X Z hX hZ hFresh hStep n
  have hInitialTop : (∫⁻ ω, ENNReal.ofReal |(X 0 ω).1 - (X 0 ω).2| ∂μ) < ⊤ := by
    simpa only [Real.enorm_eq_ofReal_abs] using hasFiniteIntegral_iff_enorm.mp hInitial.2
  have hTop := hIter.trans_lt (ENNReal.mul_lt_top (by finiteness) hInitialTop)
  have hNext : Integrable (fun ω => (X n ω).1 - (X n ω).2) μ :=
    ⟨((hX n).fst.sub (hX n).snd).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (by simpa only [← Real.enorm_eq_ofReal_abs] using hTop)⟩
  refine ⟨hNext, ?_⟩
  have hF : 0 ≤ 1 + 6 * (v : ℝ) ^ 2 := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hNext.abs (ae_of_all _ fun _ => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hInitial.abs (ae_of_all _ fun _ => abs_nonneg _),
    ← ENNReal.ofReal_pow hF, ← ENNReal.ofReal_mul (pow_nonneg hF n)] at hIter
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hF n)
    (integral_nonneg fun _ => abs_nonneg _))).mp hIter

/-- The same estimate when each fresh increment is a predictable planar
rotation or reflection of the Brownian noise in the phase model. -/
theorem integral_phaseEulerL1_predictableRotation_iterate_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {t : ℕ → ℝ} (ht : Monotone t)
    (v : ℝ≥0) (hWidth : ∀ i, t (i+1) - t i = (v : ℝ))
    (reflected : Bool) (drift : ℕ → ℝ) (X : ℕ → P.Sample → ℝ × ℝ)
    (c s : ℕ → P.Sample → ℝ)
    (hX : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (X i))
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω ^ 2 + s i ω ^ 2 = 1)
    (hStep : ∀ i, X (i+1) =ᵐ[P.law] fun ω => phaseEulerL1PairStep (drift i)
      (X i ω, brownianPlanarOrthogonal reflected (c i ω) (s i ω) (noiseIncrement P (t i) (t (i+1)) ω)))
    (hInitial : Integrable (fun ω => (X 0 ω).1 - (X 0 ω).2) P.law) (n : ℕ) :
    Integrable (fun ω => (X n ω).1 - (X n ω).2) P.law ∧
      (∫ ω, |(X n ω).1 - (X n ω).2| ∂P.law) ≤
        (1 + 6 * (v : ℝ) ^ 2) ^ n * (∫ ω, |(X 0 ω).1 - (X 0 ω).2| ∂P.law) := by
  let Z (i : ℕ) (ω : P.Sample) :=
    brownianPlanarOrthogonal reflected (c i ω) (s i ω) (noiseIncrement P (t i) (t (i+1)) ω)
  have hFresh (i : ℕ) : MeasurePreserving (fun ω => (X i ω, Z i ω)) P.law
      ((P.law.map (X i)).prod (phaseEulerGaussianLaw v)) := by
    simpa only [Z, phaseEulerGaussianLaw, hWidth i, Real.toNNReal_coe] using
      measurePreserving_noiseIncrement_predictableRotation_pair hNoise (ht (Nat.le_succ i))
        reflected (hX i) (hc i) (hs i) (hUnit i)
  exact integral_phaseEulerL1_iterate_le P.law v drift X Z
    (fun i => (hFresh i).measurable.fst) (fun i => (hFresh i).measurable.snd)
    (fun i => (hFresh i).map_eq) hStep hInitial n

/-- Application to the pinned moments project's Euler grid at parameter
`δ = 0`. The two starts may be arbitrary measurable functions of the same past. -/
theorem integral_phaseEulerGrid_difference_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β spectral : ℝ) {t : ℕ → ℝ} (ht : Monotone t)
    (v : ℝ≥0) (hWidth : ∀ i, t (i+1) - t i = (v : ℝ)) {x y : P.Sample → ℝ}
    (hx : @Measurable P.Sample ℝ (noisePast P (t 0)) _ x)
    (hy : @Measurable P.Sample ℝ (noisePast P (t 0)) _ y)
    (hDiff : Integrable (fun ω => x ω - y ω) P.law) (n : ℕ) :
    Integrable (fun ω => phaseEulerGrid P β 0 spectral t x n ω -
      phaseEulerGrid P β 0 spectral t y n ω) P.law ∧
    (∫ ω, |phaseEulerGrid P β 0 spectral t x n ω -
      phaseEulerGrid P β 0 spectral t y n ω| ∂P.law) ≤
      (1 + 6 * (v : ℝ) ^ 2) ^ n * (∫ ω, |x ω - y ω| ∂P.law) := by
  let X (i : ℕ) (ω : P.Sample) :=
    (phaseEulerGrid P β 0 spectral t x i ω, phaseEulerGrid P β 0 spectral t y i ω)
  let drift (i : ℕ) := phaseEulerSpectral β spectral (t (i+1)) - phaseEulerSpectral β spectral (t i)
  have hX (i : ℕ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (X i) :=
    (measurable_phaseEulerGrid_past ht hx i).prodMk (measurable_phaseEulerGrid_past ht hy i)
  apply integral_phaseEulerL1_predictableRotation_iterate_le hNoise ht v hWidth false drift X
    (fun _ _ => 1) (fun _ _ => 0) hX (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => ae_of_all _ fun _ => by norm_num) _ hDiff n
  intro i
  refine ae_of_all _ fun ω => Prod.ext ?_ ?_ <;>
    simp [X, drift, phaseEulerGrid, phaseEulerL1PairStep, phaseEulerL1Step,
      phaseEulerStep, brownianPlanarOrthogonal] <;> ring

/-- For a fixed total time, the accumulated (L^1) factor tends to one as
the mesh is refined. -/
theorem tendsto_phaseEulerL1Factor (T : ℝ) :
    Tendsto (fun n : ℕ => (1 + 6 * (T / (n : ℝ)) ^ 2) ^ n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (6 * (T / (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have hZero : Tendsto (fun n : ℕ => (6 * T^2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply hZero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
    field_simp [hnR]
  simpa only [Real.exp_zero] using Real.tendsto_one_add_pow_exp_of_tendsto h

end SineBetaTailTriviality

end
