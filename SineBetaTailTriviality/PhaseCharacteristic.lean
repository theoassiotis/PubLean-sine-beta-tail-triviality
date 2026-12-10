module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import SineBetaMom.PhaseNoiseMoments
public import SineBetaMom.BrownianCylinderLaw
public import SineBetaMom.PhaseFiniteUniquenessEstimates
public import SineBetaTailTriviality.PhaseRotation
public import SineBetaTailTriviality.PhaseOscillation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SineBetaMom.PhaseEulerRiemann
import Mathlib.Tactic

/-! Quantitative extraction of a characteristic function from a bounded-bracket
complex exponential identity. All expectations use the original marked law. -/

@[expose] public section

namespace SineBetaTailTriviality

open SineBetaMom

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

noncomputable section

def phaseUnit (m : ℝ) : ℂ := Complex.exp (Complex.I * (m : ℂ))

def phaseCompensated (m v : ℝ) : ℂ := phaseUnit m * (Real.exp (v / 2) : ℂ)

theorem norm_phaseUnit (m : ℝ) : ‖phaseUnit m‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp]

theorem phaseCompensated_eq_exp (m v : ℝ) :
    phaseCompensated m v = Complex.exp (Complex.I * (m : ℂ) + (v : ℂ) / 2) := by
  rw [Complex.exp_add]
  simp [phaseCompensated, phaseUnit, Complex.ofReal_exp]

theorem phaseUnit_add (a b : ℝ) : phaseUnit (a + b) = phaseUnit a * phaseUnit b := by
  simp only [phaseUnit, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phaseUnit_integral_gaussian (v : ℝ≥0) (a : ℝ) :
    (∫ x : ℝ, phaseUnit (a * x) ∂gaussianReal 0 v) =
      (Real.exp (-(v : ℝ) * a ^ 2 / 2) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) a
  rw [charFun_apply_real] at h
  convert h using 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [phaseUnit, Complex.ofReal_mul]
      congr 1
      ring
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- One planar Gaussian increment has the exact complex compensation factor. -/
theorem phaseCompensated_integral_planarGaussian (v : ℝ≥0) (a b : ℝ) :
    (∫ p : ℝ × ℝ, phaseCompensated (a * p.1 + b * p.2)
      ((v : ℝ) * (a ^ 2 + b ^ 2)) ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) = 1 := by
  simp only [phaseCompensated, phaseUnit_add]
  rw [integral_mul_const, integral_prod_mul (fun x => phaseUnit (a * x))
    (fun y => phaseUnit (b * y)), phaseUnit_integral_gaussian,
    phaseUnit_integral_gaussian]
  norm_cast
  rw [← Real.exp_add, ← Real.exp_add]
  rw [← Real.exp_zero]
  congr 1
  ring

/-- A predictable complex mark and predictable planar coefficients may be
retained when integrating the compensated next Gaussian increment. The sole
moment hypothesis is integrability of the marked compensated expression. -/
theorem phase_marked_compensation_of_independent_planarGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : ℝ≥0) (F : Ω → ℂ) (A D : Ω → ℝ × ℝ)
    (hF : Measurable F) (hA : Measurable A) (hD : Measurable D)
    (hInd : IndepFun (fun ω => (F ω, A ω)) D P)
    (hLaw : P.map D = (gaussianReal 0 v).prod (gaussianReal 0 v))
    (hInt : Integrable (fun ω => F ω * phaseCompensated
      ((A ω).1 * (D ω).1 + (A ω).2 * (D ω).2)
      ((v : ℝ) * ((A ω).1 ^ 2 + (A ω).2 ^ 2))) P) :
    (∫ ω, F ω * phaseCompensated
      ((A ω).1 * (D ω).1 + (A ω).2 * (D ω).2)
      ((v : ℝ) * ((A ω).1 ^ 2 + (A ω).2 ^ 2)) ∂P) = ∫ ω, F ω ∂P := by
  let U (ω : Ω) := (F ω, A ω)
  let J (ω : Ω) := (U ω, D ω)
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let f (p : (ℂ × (ℝ × ℝ)) × (ℝ × ℝ)) : ℂ :=
    p.1.1 * phaseCompensated (p.1.2.1 * p.2.1 + p.1.2.2 * p.2.2)
      ((v : ℝ) * (p.1.2.1 ^ 2 + p.1.2.2 ^ 2))
  have hU : Measurable U := hF.prodMk hA
  have hJ : Measurable J := hU.prodMk hD
  have hf : Measurable f := by unfold f phaseCompensated phaseUnit; fun_prop
  have hJoint : P.map J = (P.map U).prod G := by
    rw [hInd.map_prod_eq_prod_map_map hU.aemeasurable hD.aemeasurable, hLaw]
  have hfi : Integrable f ((P.map U).prod G) := by
    rw [← hJoint]
    exact (integrable_map_measure hf.aestronglyMeasurable hJ.aemeasurable).mpr hInt
  calc
    _ = ∫ p, f p ∂P.map J :=
      (integral_map hJ.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(P.map U).prod G := by rw [hJoint]
    _ = ∫ u, ∫ d, f (u, d) ∂G ∂P.map U := integral_prod _ hfi
    _ = ∫ u : ℂ × (ℝ × ℝ), u.1 ∂P.map U := by
      congr 1
      funext u
      simp only [f, G]
      rw [integral_const_mul, phaseCompensated_integral_planarGaussian, mul_one]
    _ = _ := integral_map hU.aemeasurable measurable_fst.aestronglyMeasurable

theorem phaseCompensated_add (m₁ m₂ v₁ v₂ : ℝ) :
    phaseCompensated (m₁ + m₂) (v₁ + v₂) =
      phaseCompensated m₁ v₁ * phaseCompensated m₂ v₂ := by
  simp only [phaseCompensated, phaseUnit_add, add_div, Real.exp_add, Complex.ofReal_mul]
  ring

def phaseMeshSum {Ω : Type*} (A D : ℕ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ((A i ω).1 * (D i ω).1 + (A i ω).2 * (D i ω).2)

def phaseMeshBracket {Ω : Type*} (v : ℕ → ℝ≥0) (A : ℕ → Ω → ℝ × ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (v i : ℝ) * ((A i ω).1 ^ 2 + (A i ω).2 ^ 2)

/-- The exact compensated identity on every finite predictable Gaussian mesh.
The independence hypothesis is the usual past-versus-next-increment condition;
integrability of each marked prefix is sufficient. -/
theorem phase_compensated_mesh_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (A D : ℕ → Ω → ℝ × ℝ) (v : ℕ → ℝ≥0)
    (hZ : Measurable Z) (hA : ∀ i, Measurable (A i)) (hD : ∀ i, Measurable (D i))
    (hLaw : ∀ i, P.map (D i) = (gaussianReal 0 (v i)).prod (gaussianReal 0 (v i)))
    (hInd : ∀ n, IndepFun (fun ω =>
      (Z ω * phaseCompensated (phaseMeshSum A D n ω) (phaseMeshBracket v A n ω), A n ω)) (D n) P)
    (hInt : ∀ n, Integrable (fun ω =>
      Z ω * phaseCompensated (phaseMeshSum A D n ω) (phaseMeshBracket v A n ω)) P) :
    ∀ n, (∫ ω, Z ω * phaseCompensated (phaseMeshSum A D n ω)
      (phaseMeshBracket v A n ω) ∂P) = ∫ ω, Z ω ∂P := by
  have hm (n : ℕ) : Measurable (fun ω => phaseMeshSum A D n ω) := by
    unfold phaseMeshSum
    fun_prop
  have hq (n : ℕ) : Measurable (fun ω => phaseMeshBracket v A n ω) := by
    unfold phaseMeshBracket
    fun_prop
  have hSplit (n : ℕ) (ω : Ω) :
      Z ω * phaseCompensated (phaseMeshSum A D (n+1) ω) (phaseMeshBracket v A (n+1) ω) =
      (Z ω * phaseCompensated (phaseMeshSum A D n ω) (phaseMeshBracket v A n ω)) *
        phaseCompensated ((A n ω).1 * (D n ω).1 + (A n ω).2 * (D n ω).2)
          ((v n : ℝ) * ((A n ω).1 ^ 2 + (A n ω).2 ^ 2)) := by
    simp only [phaseMeshSum, phaseMeshBracket, Finset.sum_range_succ, phaseCompensated_add,
      mul_assoc]
  intro n
  induction n with
  | zero => simp [phaseMeshSum, phaseMeshBracket, phaseCompensated, phaseUnit]
  | succ n ih =>
    have hF : Measurable (fun ω =>
        Z ω * phaseCompensated (phaseMeshSum A D n ω) (phaseMeshBracket v A n ω)) := by
      unfold phaseCompensated phaseUnit
      fun_prop
    have hI := phase_marked_compensation_of_independent_planarGaussian (v n) _ (A n) (D n)
      hF (hA n) (hD n) (hInd n) (hLaw n)
      ((hInt (n+1)).congr (Eventually.of_forall (hSplit n)))
    calc
      _ = ∫ ω, (Z ω * phaseCompensated (phaseMeshSum A D n ω)
          (phaseMeshBracket v A n ω)) * phaseCompensated
            ((A n ω).1 * (D n ω).1 + (A n ω).2 * (D n ω).2)
            ((v n : ℝ) * ((A n ω).1 ^ 2 + (A n ω).2 ^ 2)) ∂P :=
        integral_congr_ae (Eventually.of_forall (hSplit n))
      _ = _ := hI.trans ih

/-- Actual phase-model Brownian increments satisfy the marked one-step identity. -/
theorem phase_marked_compensation_noiseIncrement
    {P : SineBetaMom.PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : SineBetaMom.IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (F : P.Sample → ℂ) (A : P.Sample → ℝ × ℝ)
    (hF : @Measurable P.Sample ℂ (SineBetaMom.noisePast P a) _ F)
    (hA : @Measurable P.Sample (ℝ × ℝ) (SineBetaMom.noisePast P a) _ A)
    (hInt : Integrable (fun ω => F ω * phaseCompensated
      ((A ω).1 * (SineBetaMom.noiseIncrement P a b ω).1 +
        (A ω).2 * (SineBetaMom.noiseIncrement P a b ω).2)
      ((b-a) * ((A ω).1 ^ 2 + (A ω).2 ^ 2))) P.law) :
    (∫ ω, F ω * phaseCompensated
      ((A ω).1 * (SineBetaMom.noiseIncrement P a b ω).1 +
        (A ω).2 * (SineBetaMom.noiseIncrement P a b ω).2)
      ((b-a) * ((A ω).1 ^ 2 + (A ω).2 ^ 2)) ∂P.law) = ∫ ω, F ω ∂P.law := by
  have h := phase_marked_compensation_of_independent_planarGaussian
    (Real.toNNReal (b-a)) F A (SineBetaMom.noiseIncrement P a b)
    (hF.mono (SineBetaMom.noisePast_le_space hNoise a) le_rfl)
    (hA.mono (SineBetaMom.noisePast_le_space hNoise a) le_rfl)
    ((hNoise.1 b).sub (hNoise.1 a))
    (SineBetaMom.indepFun_noiseIncrement_of_adapted hNoise hab (hF.prodMk hA))
    (SineBetaMom.noiseIncrement_hasLaw hNoise hab).map_eq
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
    h (by simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using hInt)

/-- Exact marked identity for the actual phase noise on a deterministic mesh,
with arbitrary coefficients measurable in the raw past at the left endpoint. -/
theorem phase_noise_mesh_compensated_identity
    {P : SineBetaMom.PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : SineBetaMom.IsBrownianNoise P) (τ : ℕ → ℝ) (hτ : Monotone τ)
    (Z : P.Sample → ℂ) (A : ℕ → P.Sample → ℝ × ℝ)
    (hZ : @Measurable P.Sample ℂ (SineBetaMom.noisePast P (τ 0)) _ Z)
    (hA : ∀ i, @Measurable P.Sample (ℝ × ℝ) (SineBetaMom.noisePast P (τ i)) _ (A i))
    (hInt : ∀ n, Integrable (fun ω => Z ω * phaseCompensated
      (phaseMeshSum A (fun i => SineBetaMom.noiseIncrement P (τ i) (τ (i+1))) n ω)
      (phaseMeshBracket (fun i => Real.toNNReal (τ (i+1)-τ i)) A n ω)) P.law) :
    ∀ n, (∫ ω, Z ω * phaseCompensated
      (phaseMeshSum A (fun i => SineBetaMom.noiseIncrement P (τ i) (τ (i+1))) n ω)
      (phaseMeshBracket (fun i => Real.toNNReal (τ (i+1)-τ i)) A n ω) ∂P.law) =
        ∫ ω, Z ω ∂P.law := by
  let D i := SineBetaMom.noiseIncrement P (τ i) (τ (i+1))
  let v i := Real.toNNReal (τ (i+1)-τ i)
  have hAp (n i : ℕ) (hi : i ≤ n) :
      @Measurable P.Sample (ℝ × ℝ) (SineBetaMom.noisePast P (τ n)) _ (A i) :=
    (hA i).mono (SineBetaMom.monotone_noisePast P (hτ hi)) le_rfl
  have hDp (n i : ℕ) (hi : i < n) :
      @Measurable P.Sample (ℝ × ℝ) (SineBetaMom.noisePast P (τ n)) _ (D i) :=
    SineBetaMom.measurable_noiseIncrement_past P (hτ (Nat.le_succ i))
      (hτ (Nat.succ_le_of_lt hi))
  have hm (n : ℕ) : @Measurable P.Sample ℝ (SineBetaMom.noisePast P (τ n)) _
      (fun ω => phaseMeshSum A D n ω) := by
    let : MeasurableSpace P.Sample := SineBetaMom.noisePast P (τ n)
    unfold phaseMeshSum
    apply Finset.measurable_sum
    intro i hi
    have hAi := hAp n i (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hDi := hDp n i (Finset.mem_range.mp hi)
    exact (hAi.fst.mul hDi.fst).add (hAi.snd.mul hDi.snd)
  have hq (n : ℕ) : @Measurable P.Sample ℝ (SineBetaMom.noisePast P (τ n)) _
      (fun ω => phaseMeshBracket v A n ω) := by
    let : MeasurableSpace P.Sample := SineBetaMom.noisePast P (τ n)
    unfold phaseMeshBracket
    apply Finset.measurable_sum
    intro i hi
    have hAi := hAp n i (Nat.le_of_lt (Finset.mem_range.mp hi))
    exact ((hAi.fst.pow_const 2).add (hAi.snd.pow_const 2)).const_mul _
  apply phase_compensated_mesh_identity Z A D v
    (hZ.mono (SineBetaMom.noisePast_le_space hNoise (τ 0)) le_rfl)
    (fun i => (hA i).mono (SineBetaMom.noisePast_le_space hNoise (τ i)) le_rfl)
    (fun i => (hNoise.1 (τ (i+1))).sub (hNoise.1 (τ i)))
    (fun i => (SineBetaMom.noiseIncrement_hasLaw hNoise (hτ (Nat.le_succ i))).map_eq)
    _ hInt
  intro n
  apply SineBetaMom.indepFun_noiseIncrement_of_adapted hNoise (hτ (Nat.le_succ n))
  have hZn := hZ.mono (SineBetaMom.monotone_noisePast P (hτ (Nat.zero_le n))) le_rfl
  have hMark : @Measurable P.Sample ℂ (SineBetaMom.noisePast P (τ n)) _
      (fun ω => Z ω * phaseCompensated (phaseMeshSum A D n ω) (phaseMeshBracket v A n ω)) := by
    unfold phaseCompensated phaseUnit
    fun_prop
  exact hMark.prodMk (hA n)

theorem phase_marked_compensated_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Z : Ω → ℂ) (M Q : Ω → ℝ) (B : ℝ)
    (hZ : Measurable Z) (hM : Measurable M) (hQ : Measurable Q)
    (hZb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1) (hQb : ∀ᵐ ω ∂P, Q ω ≤ B) :
    Integrable (fun ω => Z ω * phaseCompensated (M ω) (Q ω)) P := by
  have hm : Measurable (fun ω => Z ω * phaseCompensated (M ω) (Q ω)) := by
    unfold phaseCompensated phaseUnit
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (Real.exp (B / 2))
  filter_upwards [hZb, hQb] with ω hz hqω
  change ‖Z ω * phaseCompensated (M ω) (Q ω)‖ ≤ Real.exp (B / 2)
  simp only [phaseCompensated, norm_mul, norm_phaseUnit, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans
    (Real.exp_le_exp.mpr (by linarith))

theorem phaseMeshBracket_le_of_bound {Ω : Type*} (v : ℕ → ℝ≥0)
    (A : ℕ → Ω → ℝ × ℝ) (C : ℕ → ℝ) (n : ℕ) (ω : Ω)
    (hA : ∀ i < n, ‖A i ω‖ ≤ C i) :
    phaseMeshBracket v A n ω ≤ ∑ i ∈ Finset.range n, (v i : ℝ) * (2 * C i ^ 2) := by
  unfold phaseMeshBracket
  apply Finset.sum_le_sum
  intro i hi
  have h₁ : (A i ω).1 ^ 2 ≤ C i ^ 2 := sq_le_sq.mpr <|
    ((norm_fst_le (A i ω)).trans (hA i (Finset.mem_range.mp hi))).trans (le_abs_self _)
  have h₂ : (A i ω).2 ^ 2 ≤ C i ^ 2 := sq_le_sq.mpr <|
    ((norm_snd_le (A i ω)).trans (hA i (Finset.mem_range.mp hi))).trans (le_abs_self _)
  exact mul_le_mul_of_nonneg_left (by linarith) (v i).coe_nonneg

/-- Uniform deterministic amplitude bounds supply all prefix moment hypotheses
in the exact actual-noise mesh identity. -/
theorem phase_noise_mesh_compensated_identity_of_bound
    {P : SineBetaMom.PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : SineBetaMom.IsBrownianNoise P) (τ : ℕ → ℝ) (hτ : Monotone τ)
    (Z : P.Sample → ℂ) (A : ℕ → P.Sample → ℝ × ℝ) (C : ℕ → ℝ)
    (hZ : @Measurable P.Sample ℂ (SineBetaMom.noisePast P (τ 0)) _ Z)
    (hA : ∀ i, @Measurable P.Sample (ℝ × ℝ) (SineBetaMom.noisePast P (τ i)) _ (A i))
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1)
    (hAb : ∀ i, ∀ᵐ ω ∂P.law, ‖A i ω‖ ≤ C i) :
    ∀ n, (∫ ω, Z ω * phaseCompensated
      (phaseMeshSum A (fun i => SineBetaMom.noiseIncrement P (τ i) (τ (i+1))) n ω)
      (phaseMeshBracket (fun i => Real.toNNReal (τ (i+1)-τ i)) A n ω) ∂P.law) =
        ∫ ω, Z ω ∂P.law := by
  apply phase_noise_mesh_compensated_identity hNoise τ hτ Z A hZ hA
  intro n
  let v i := Real.toNNReal (τ (i+1)-τ i)
  have hZm := hZ.mono (SineBetaMom.noisePast_le_space hNoise (τ 0)) le_rfl
  have hAm (i) := (hA i).mono (SineBetaMom.noisePast_le_space hNoise (τ i)) le_rfl
  have hDm (i) := (hNoise.1 (τ (i+1))).sub (hNoise.1 (τ i))
  apply phase_marked_compensated_integrable Z _ _
    (∑ i ∈ Finset.range n, (v i : ℝ) * (2 * C i ^ 2)) hZm
  · unfold phaseMeshSum
    apply Finset.measurable_sum
    intro i _
    exact ((hAm i).fst.mul (hDm i).fst).add ((hAm i).snd.mul (hDm i).snd)
  · unfold phaseMeshBracket
    fun_prop
  · exact hZb
  · filter_upwards [ae_all_iff.mpr hAb] with ω hω
    exact phaseMeshBracket_le_of_bound v A C n ω (fun i _ => hω i)

/-- Bounded-bracket compensated mesh identities pass to probability limits of
both the scalar martingale and its bracket. The initial mark is retained. -/
theorem phase_compensated_identity_of_mesh_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (M Q : ℕ → Ω → ℝ) (m q : Ω → ℝ) (B : ℝ)
    (hZ : Measurable Z) (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hZb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1) (hQb : ∀ n, ∀ᵐ ω ∂P, Q n ω ≤ B)
    (hMt : TendstoInMeasure P M atTop m) (hQt : TendstoInMeasure P Q atTop q)
    (hIdentity : ∀ n, (∫ ω, Z ω * phaseCompensated (M n ω) (Q n ω) ∂P) = ∫ ω, Z ω ∂P) :
    (∫ ω, Z ω * phaseCompensated (m ω) (q ω) ∂P) = ∫ ω, Z ω ∂P := by
  obtain ⟨φ, hφ, hMφ⟩ := hMt.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQψ⟩ := (hQt.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hCont : Continuous (fun p : ℝ × ℝ => phaseCompensated p.1 p.2) := by
    unfold phaseCompensated phaseUnit
    fun_prop
  have hLimit : Tendsto (fun n => ∫ ω, Z ω *
      phaseCompensated (M (φ (ψ n)) ω) (Q (φ (ψ n)) ω) ∂P) atTop
      (𝓝 (∫ ω, Z ω * phaseCompensated (m ω) (q ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (B / 2))
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold phaseCompensated phaseUnit
      fun_prop
    · exact integrable_const _
    · intro n
      filter_upwards [hZb, hQb (φ (ψ n))] with ω hz hqω
      simp only [phaseCompensated, norm_mul, norm_phaseUnit, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans
        (Real.exp_le_exp.mpr (by linarith))
    · filter_upwards [hMφ, hQψ] with ω hm hq
      exact (hCont.tendsto (m ω, q ω) |>.comp
        ((hm.comp hψ.tendsto_atTop).prodMk_nhds hq)).const_mul (Z ω)
  have hConstant : Tendsto (fun n => ∫ ω, Z ω *
      phaseCompensated (M (φ (ψ n)) ω) (Q (φ (ψ n)) ω) ∂P) atTop
      (𝓝 (∫ ω, Z ω ∂P)) := by
    simpa only [hIdentity] using (tendsto_const_nhds (x := ∫ ω, Z ω ∂P) (f := atTop))
  exact tendsto_nhds_unique hLimit hConstant

theorem phase_uniformBracket_eq_riemann {P : PhaseModel} (F : ℝ → P.Sample → ℝ × ℝ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : P.Sample) :
    phaseMeshBracket (fun i => Real.toNNReal
      (phaseEulerUniformGrid a b n (i+1)-phaseEulerUniformGrid a b n i))
      (fun i => F (phaseEulerUniformGrid a b n i)) n ω =
      phaseEulerRiemannSum a b n (fun t => (F t ω).1 ^ 2 + (F t ω).2 ^ 2) := by
  unfold phaseMeshBracket phaseEulerRiemannSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)))]

/-- The actual continuous-coefficient Brownian integral has the exact marked
exponential identity. The supplied limit may be any checked version of the
uniform scalar integral. -/
theorem phase_continuousCoefficient_compensated_identity
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    (F : ℝ → P.Sample → ℝ × ℝ)
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    (C : ℝ) (hBound : ∀ t ω, ‖F t ω‖ ≤ C) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc a b))
    (M : P.Sample → ℝ)
    (hMt : TendstoInMeasure P.law (brownianAdaptedUniformSum P F a b) atTop M)
    (Z : P.Sample → ℂ) (hZ : @Measurable P.Sample ℂ (noisePast P a) _ Z)
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1) :
    (∫ ω, Z ω * phaseCompensated (M ω)
      (∫ t in Icc a b, (F t ω).1 ^ 2 + (F t ω).2 ^ 2) ∂P.law) = ∫ ω, Z ω ∂P.law := by
  let Q (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum a b n
    (fun t => (F t ω).1 ^ 2 + (F t ω).2 ^ 2)
  have hFm (t) := (hF t).mono (noisePast_le_space hN t) le_rfl
  have hQm (n) : Measurable (Q n) := by
    unfold Q phaseEulerRiemannSum
    fun_prop
  have hSq (t : ℝ) (ω : P.Sample) : (F t ω).1 ^ 2 + (F t ω).2 ^ 2 ≤ 2*C^2 := by
    have h₁ : (F t ω).1 ^ 2 ≤ C ^ 2 := sq_le_sq.mpr <|
      ((norm_fst_le (F t ω)).trans (hBound t ω)).trans (le_abs_self _)
    have h₂ : (F t ω).2 ^ 2 ≤ C ^ 2 := sq_le_sq.mpr <|
      ((norm_snd_le (F t ω)).trans (hBound t ω)).trans (le_abs_self _)
    linarith
  have hQb (n) : ∀ᵐ ω ∂P.law, Q n ω ≤ (2*C^2)*(b-a) :=
    Eventually.of_forall fun ω => (le_abs_self _).trans <|
      abs_phaseEulerRiemannSum_le hab (by positivity) n (fun t _ => by
        rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hSq t ω)
  have hQt : TendstoInMeasure P.law Q atTop
      (fun ω => ∫ t in Icc a b, (F t ω).1 ^ 2 + (F t ω).2 ^ 2) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hQm n).aestronglyMeasurable)
    filter_upwards [hCont] with ω hω
    exact tendsto_phaseEulerRiemannSum hab ((hω.fst.pow 2).add (hω.snd.pow 2))
  apply phase_compensated_identity_of_mesh_limit Z (brownianAdaptedUniformSum P F a b)
    Q M _ ((2*C^2)*(b-a)) (hZ.mono (noisePast_le_space hN a) le_rfl)
    (fun n => (measurable_brownianAdaptedUniformSum_past hF hab n).mono
      (noisePast_le_space hN b) le_rfl) hQm hZb hQb hMt hQt
  intro n
  have h := phase_noise_mesh_compensated_identity_of_bound hN
    (phaseEulerUniformGrid a b n) (monotone_phaseEulerUniformGrid hab n) Z
    (fun i => F (phaseEulerUniformGrid a b n i)) (fun _ => C)
    (by rw [phaseEulerUniformGrid_zero]; exact hZ)
    (fun i => hF _) hZb (fun i => Eventually.of_forall (hBound _)) n
  simpa only [phase_uniformBracket_eq_riemann F hab, phaseMeshSum, brownianAdaptedUniformSum,
    Q] using h

/-- The scalar coefficient for a linear combination of the original and the
rotated planar driver. -/
def phaseMixedCoefficient (u v : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  (u.1 + v.1*Real.cos x - v.2*Real.sin x,
    u.2 + v.1*Real.sin x + v.2*Real.cos x)

theorem phaseMixedCoefficient_energy (u v : ℝ × ℝ) (x : ℝ) :
    (phaseMixedCoefficient u v x).1 ^ 2 + (phaseMixedCoefficient u v x).2 ^ 2 =
      (u.1^2+u.2^2+v.1^2+v.2^2) +
        2*(u.1*v.1+u.2*v.2)*Real.cos x + 2*(u.2*v.1-u.1*v.2)*Real.sin x := by
  unfold phaseMixedCoefficient
  have h := Real.sin_sq_add_cos_sq x
  linear_combination (v.1^2+v.2^2)*h

theorem norm_phaseMixedCoefficient_le (u v : ℝ × ℝ) (x : ℝ) :
    ‖phaseMixedCoefficient u v x‖ ≤ |u.1|+|u.2|+|v.1|+|v.2| := by
  have hc := Real.abs_cos_le_one x
  have hs := Real.abs_sin_le_one x
  rw [phaseMixedCoefficient, Prod.norm_def, max_le_iff]
  constructor
  · change |u.1 + v.1*Real.cos x - v.2*Real.sin x| ≤ _
    have h₁ := abs_sub (u.1+v.1*Real.cos x) (v.2*Real.sin x)
    have h₂ := abs_add_le u.1 (v.1*Real.cos x)
    rw [abs_mul] at h₁ h₂
    nlinarith [abs_nonneg u.2, abs_nonneg v.1, abs_nonneg v.2]
  · change |u.2 + v.1*Real.sin x + v.2*Real.cos x| ≤ _
    have h₁ := abs_add_le (u.2+v.1*Real.sin x) (v.2*Real.cos x)
    have h₂ := abs_add_le u.2 (v.1*Real.sin x)
    rw [abs_mul] at h₁ h₂
    nlinarith [abs_nonneg u.1, abs_nonneg v.1, abs_nonneg v.2]

def sinePhaseMixedCoefficient (P : PhaseModel) (anchor : ℝ) (u v : ℝ × ℝ)
    (t : ℝ) (ω : P.Sample) : ℝ × ℝ :=
  phaseMixedCoefficient u v (P.phase anchor t ω)

def sinePhaseMixedIncrement {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (anchor : ℝ) {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ) (ω : P.Sample) : ℝ :=
  u.1*(noiseIncrement P a b ω).1 + u.2*(noiseIncrement P a b ω).2 +
    v.1*(sinePhaseRotatedIncrement hN hS anchor hab ω).1 +
    v.2*(sinePhaseRotatedIncrement hN hS anchor hab ω).2

theorem sinePhaseMixedUniformSum_eq {P : PhaseModel} (anchor : ℝ) (u v : ℝ × ℝ)
    (a b : ℝ) {n : ℕ} (hn : 0 < n) (ω : P.Sample) :
    brownianAdaptedUniformSum P (sinePhaseMixedCoefficient P anchor u v) a b n ω =
      u.1*(noiseIncrement P a b ω).1 + u.2*(noiseIncrement P a b ω).2 +
      v.1*brownianAdaptedUniformSum P (sinePhaseRotationRow P anchor false) a b n ω +
      v.2*brownianAdaptedUniformSum P (sinePhaseRotationRow P anchor true) a b n ω := by
  let t := phaseEulerUniformGrid a b n
  have hTel₁ : (∑ i ∈ Finset.range n, (noiseIncrement P (t i) (t (i+1)) ω).1) =
      (noiseIncrement P a b ω).1 := by
    simp only [noiseIncrement, Prod.fst_sub]
    rw [Finset.sum_range_sub (fun j => (P.noise (t j) ω).1), show t n = b from phaseEulerUniformGrid_last a b hn,
      show t 0 = a from phaseEulerUniformGrid_zero a b n]
  have hTel₂ : (∑ i ∈ Finset.range n, (noiseIncrement P (t i) (t (i+1)) ω).2) =
      (noiseIncrement P a b ω).2 := by
    simp only [noiseIncrement, Prod.snd_sub]
    rw [Finset.sum_range_sub (fun j => (P.noise (t j) ω).2), show t n = b from phaseEulerUniformGrid_last a b hn,
      show t 0 = a from phaseEulerUniformGrid_zero a b n]
  rw [← hTel₁, ← hTel₂]
  unfold brownianAdaptedUniformSum
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sinePhaseMixedCoefficient, phaseMixedCoefficient, sinePhaseRotationRow,
    Bool.false_eq_true, ite_false, ite_true]
  dsimp only [t]
  ring

theorem tendstoInMeasure_sinePhaseMixedUniformSum {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (anchor : ℝ)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ) :
    TendstoInMeasure P.law
      (brownianAdaptedUniformSum P (sinePhaseMixedCoefficient P anchor u v) a b)
      atTop (sinePhaseMixedIncrement hN hS anchor hab u v) := by
  let X := brownianAdaptedUniformSum P (sinePhaseRotationRow P anchor false) a b
  let Y := brownianAdaptedUniformSum P (sinePhaseRotationRow P anchor true) a b
  have hXm (n) : Measurable (X n) :=
    (measurable_brownianAdaptedUniformSum_past
      (measurable_sinePhaseRotationRow_past hS anchor false) hab n).mono
        (noisePast_le_space hN b) le_rfl
  have hYm (n) : Measurable (Y n) :=
    (measurable_brownianAdaptedUniformSum_past
      (measurable_sinePhaseRotationRow_past hS anchor true) hab n).mono
        (noisePast_le_space hN b) le_rfl
  have hXt := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (sinePhaseRotatedCoordinate_spec hN hS anchor false hab).2.2
  have hYt := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (sinePhaseRotatedCoordinate_spec hN hS anchor true hab).2.2
  have hV := tendstoInMeasure_map_continuous_real_pair
    (fun n => (hXm n).aemeasurable) (fun n => (hYm n).aemeasurable) hXt hYt
    (φ := fun p => v.1*p.1+v.2*p.2) (by fun_prop)
  let N (ω : P.Sample) := u.1*(noiseIncrement P a b ω).1+u.2*(noiseIncrement P a b ω).2
  have hNm : Measurable N := by
    have hi := (hN.1 b).sub (hN.1 a)
    exact (hi.fst.const_mul _).add (hi.snd.const_mul _)
  have hNt : TendstoInMeasure P.law (fun _ : ℕ => N) atTop N :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hNm.aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hVm (n) : Measurable (fun ω => v.1*X n ω+v.2*Y n ω) :=
    ((hXm n).const_mul _).add ((hYm n).const_mul _)
  have hT := tendstoInMeasure_map_continuous_real_pair
    (fun _ => hNm.aemeasurable) (fun n => (hVm n).aemeasurable) hNt hV
    (φ := fun p => p.1+p.2) (by fun_prop)
  have he : ∀ᶠ n : ℕ in atTop, (fun ω => N ω+(v.1*X n ω+v.2*Y n ω)) =ᵐ[P.law]
      brownianAdaptedUniformSum P (sinePhaseMixedCoefficient P anchor u v) a b n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall fun ω => by
      rw [sinePhaseMixedUniformSum_eq anchor u v a b hn]
      dsimp only [N, X, Y]
      ring
  have hT' := hT.congr' he EventuallyEq.rfl
  convert hT' using 1
  funext ω
  simp only [sinePhaseMixedIncrement, sinePhaseRotatedIncrement, N]
  ring

theorem sinePhaseMixed_compensated_identity {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (anchor : ℝ)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ)
    (Z : P.Sample → ℂ) (hZ : @Measurable P.Sample ℂ (noisePast P a) _ Z)
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1) :
    (∫ ω, Z ω * phaseCompensated (sinePhaseMixedIncrement hN hS anchor hab u v ω)
      (∫ t in Icc a b, (sinePhaseMixedCoefficient P anchor u v t ω).1 ^ 2 +
        (sinePhaseMixedCoefficient P anchor u v t ω).2 ^ 2) ∂P.law) = ∫ ω, Z ω ∂P.law := by
  apply phase_continuousCoefficient_compensated_identity hN
    (sinePhaseMixedCoefficient P anchor u v)
    (fun t => by
      have hm := (hS anchor).1 t
      unfold sinePhaseMixedCoefficient phaseMixedCoefficient
      fun_prop)
    (|u.1|+|u.2|+|v.1|+|v.2|) (fun t ω => norm_phaseMixedCoefficient_le u v _)
    hab _ _ (tendstoInMeasure_sinePhaseMixedUniformSum hN hS anchor hab u v) Z hZ hZb
  filter_upwards [(hS anchor).2.1] with ω hω
  have hPhase := hω.1
  apply Continuous.continuousOn
  unfold sinePhaseMixedCoefficient phaseMixedCoefficient
  fun_prop

theorem phase_exp_half_lipschitz {u v B q : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    |Real.exp ((u - q) / 2) - Real.exp ((v - q) / 2)| ≤
      (Real.exp ((B - q) / 2) / 2) * |u - v| := by
  have hderiv (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp ((x - q) / 2))
      (Real.exp ((x - q) / 2) / 2) x := by
    simpa only [id_eq, div_eq_mul_inv, mul_one, one_mul] using
      (((hasDerivAt_id x).sub_const q).div_const 2).exp
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_hx : x ∈ Iic B) => (hderiv x).hasDerivWithinAt)
    (fun x (hx : x ∈ Iic B) => show ‖Real.exp ((x - q) / 2) / 2‖ ≤
      Real.exp ((B - q) / 2) / 2 from by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
          have hx' : x ≤ B := hx
          linarith)) (by norm_num))
    (convex_Iic B) hv hu
  simpa only [Real.norm_eq_abs] using h

theorem phase_compensation_error_bound {z : ℂ} {m v q B : ℝ}
    (hz : ‖z‖ ≤ 1) (hv : v ≤ B) (hq : q ≤ B) :
    ‖z * phaseUnit m - (Real.exp (-q / 2) : ℂ) * (z * phaseCompensated m v)‖ ≤
      (Real.exp ((B - q) / 2) / 2) * |v - q| := by
  have he : Real.exp (-q / 2) * Real.exp (v / 2) = Real.exp ((v - q) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfactor : z * phaseUnit m - (Real.exp (-q / 2) : ℂ) *
      (z * phaseCompensated m v) =
      z * phaseUnit m * ((1 - Real.exp ((v - q) / 2) : ℝ) : ℂ) := by
    simp only [phaseCompensated, Complex.ofReal_sub, Complex.ofReal_one]
    rw [← he, Complex.ofReal_mul]
    ring
  rw [hfactor, norm_mul, norm_mul, norm_phaseUnit, mul_one, Complex.norm_real]
  calc
    ‖z‖ * |1 - Real.exp ((v - q) / 2)| ≤ |1 - Real.exp ((v - q) / 2)| :=
      mul_le_of_le_one_left (abs_nonneg _) hz
    _ ≤ _ := by
      have h := phase_exp_half_lipschitz (q := q) hv hq
      simpa only [sub_self, zero_div, Real.exp_zero, abs_sub_comm] using h

/-- A marked terminal complex exponential identity gives the quantitative
Gaussian characteristic-function estimate. Only an upper bracket bound is
needed; absolute integrability of the bracket error is explicit. -/
theorem phase_characteristic_error_of_compensated_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (M Q : Ω → ℝ) (q B : ℝ)
    (hZ : Measurable Z) (hM : Measurable M) (hQ : Measurable Q)
    (hZb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1) (hQb : ∀ᵐ ω ∂P, Q ω ≤ B) (hq : q ≤ B)
    (hL1 : Integrable (fun ω => |Q ω - q|) P)
    (hIdentity : (∫ ω, Z ω * phaseCompensated (M ω) (Q ω) ∂P) = ∫ ω, Z ω ∂P) :
    ‖(∫ ω, Z ω * phaseUnit (M ω) ∂P) -
        (Real.exp (-q / 2) : ℂ) * (∫ ω, Z ω ∂P)‖ ≤
      (Real.exp ((B - q) / 2) / 2) * ∫ ω, |Q ω - q| ∂P := by
  have hUnit : Measurable (fun ω => phaseUnit (M ω)) := by
    unfold phaseUnit
    fun_prop
  have hComp : Measurable (fun ω => phaseCompensated (M ω) (Q ω)) := by
    unfold phaseCompensated
    fun_prop
  have hZi : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable 1 hZb
  have hAi : Integrable (fun ω => Z ω * phaseUnit (M ω)) P :=
    Integrable.of_bound (hZ.mul hUnit).aestronglyMeasurable 1
      (hZb.mono fun ω hω => by simpa only [norm_mul, norm_phaseUnit, mul_one] using hω)
  have hGi : Integrable (fun ω => Z ω * phaseCompensated (M ω) (Q ω)) P := by
    apply Integrable.of_bound (hZ.mul hComp).aestronglyMeasurable (Real.exp (B / 2))
    filter_upwards [hZb, hQb] with ω hz hqω
    change ‖Z ω * phaseCompensated (M ω) (Q ω)‖ ≤ Real.exp (B / 2)
    simp only [phaseCompensated, norm_mul, norm_phaseUnit, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos (Q ω / 2)).le hz).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hDiff := hAi.sub (hGi.const_mul (Real.exp (-q / 2) : ℂ))
  rw [← hIdentity, ← integral_const_mul, ← integral_sub hAi (hGi.const_mul _)]
  calc
    _ ≤ ∫ ω, ‖Z ω * phaseUnit (M ω) - (Real.exp (-q / 2) : ℂ) *
        (Z ω * phaseCompensated (M ω) (Q ω))‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (Real.exp ((B - q) / 2) / 2) * |Q ω - q| ∂P :=
      integral_mono_ae hDiff.norm (hL1.const_mul _)
        (by filter_upwards [hZb, hQb] with ω hz hv
            exact phase_compensation_error_bound hz hv hq)
    _ = _ := integral_const_mul _ _

theorem phase_characteristic_error_of_compensated_identity_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (M Q : Ω → ℝ) (q B : ℝ)
    (hZ : Measurable Z) (hM : Measurable M) (hQ : AEMeasurable Q P)
    (hZb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1) (hQb : ∀ᵐ ω ∂P, Q ω ≤ B) (hq : q ≤ B)
    (hL1 : Integrable (fun ω => |Q ω - q|) P)
    (hIdentity : (∫ ω, Z ω * phaseCompensated (M ω) (Q ω) ∂P) = ∫ ω, Z ω ∂P) :
    ‖(∫ ω, Z ω * phaseUnit (M ω) ∂P) -
        (Real.exp (-q / 2) : ℂ) * (∫ ω, Z ω ∂P)‖ ≤
      (Real.exp ((B - q) / 2) / 2) * ∫ ω, |Q ω - q| ∂P := by
  let Q' := hQ.mk Q
  have hEq : Q =ᵐ[P] Q' := hQ.ae_eq_mk
  have hBound : ∀ᵐ ω ∂P, Q' ω ≤ B := by
    filter_upwards [hEq, hQb] with ω he hb
    rwa [← he]
  have hL1' : Integrable (fun ω => |Q' ω - q|) P :=
    hL1.congr (hEq.mono fun ω he => by dsimp only; rw [he])
  have hIdentity' : (∫ ω, Z ω * phaseCompensated (M ω) (Q' ω) ∂P) = ∫ ω, Z ω ∂P := by
    rw [← hIdentity]
    apply integral_congr_ae
    exact hEq.mono fun ω he => by dsimp only; rw [he]
  have h := phase_characteristic_error_of_compensated_identity Z M Q' q B hZ hM
    hQ.measurable_mk hZb hBound hq hL1' hIdentity'
  have hAbs : (∫ ω, |Q' ω - q| ∂P) = ∫ ω, |Q ω - q| ∂P :=
    integral_congr_ae (hEq.mono fun ω he => by dsimp only; rw [he])
  rwa [hAbs] at h

/-- The same estimate in the literal exponential notation of the martingale
contract. A bounded nonnegative bracket supplies its own integrability. -/
theorem phase_characteristic_error_of_exponential_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (M Q : Ω → ℝ) (q B : ℝ)
    (hZ : Measurable Z) (hM : Measurable M) (hQ : Measurable Q)
    (hZb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1)
    (hQb : ∀ᵐ ω ∂P, Q ω ∈ Icc 0 B) (hq : q ≤ B)
    (hIdentity : (∫ ω, Z ω * Complex.exp
      (Complex.I * (M ω : ℂ) + (Q ω : ℂ) / 2) ∂P) = ∫ ω, Z ω ∂P) :
    ‖(∫ ω, Z ω * Complex.exp (Complex.I * (M ω : ℂ)) ∂P) -
        (Real.exp (-q / 2) : ℂ) * (∫ ω, Z ω ∂P)‖ ≤
      (Real.exp ((B - q) / 2) / 2) * ∫ ω, |Q ω - q| ∂P := by
  have hL1 : Integrable (fun ω => |Q ω - q|) P := by
    apply Integrable.of_bound
      (continuous_abs.measurable.comp (hQ.sub_const q)).aestronglyMeasurable (|B| + |q|)
    filter_upwards [hQb] with ω hω
    change ‖|Q ω - q|‖ ≤ |B| + |q|
    rw [Real.norm_eq_abs, abs_abs]
    have hQabs : |Q ω| ≤ |B| := by
      rw [abs_of_nonneg hω.1]
      exact hω.2.trans (le_abs_self B)
    exact (abs_sub _ _).trans (by linarith)
  apply phase_characteristic_error_of_compensated_identity Z M Q q B hZ hM hQ hZb
    (hQb.mono fun _ h => h.2) hq hL1
  simpa only [phaseCompensated_eq_exp] using hIdentity

/-- L¹ convergence of the bracket to a deterministic variance gives marked
Gaussian characteristic-function convergence, uniformly over bounded initial
marks (the marks themselves may vary with the parameter). -/
theorem phase_characteristic_tendsto_of_compensated_identity
    {Ω R : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (l : Filter R) (Z : R → Ω → ℂ) (M Q : R → Ω → ℝ) (q B : ℝ)
    (hZ : ∀ r, Measurable (Z r)) (hM : ∀ r, Measurable (M r))
    (hQ : ∀ r, Measurable (Q r)) (hZb : ∀ r, ∀ᵐ ω ∂P, ‖Z r ω‖ ≤ 1)
    (hQb : ∀ r, ∀ᵐ ω ∂P, Q r ω ≤ B) (hq : q ≤ B)
    (hL1 : ∀ r, Integrable (fun ω => |Q r ω - q|) P)
    (hIdentity : ∀ r, (∫ ω, Z r ω * phaseCompensated (M r ω) (Q r ω) ∂P) =
      ∫ ω, Z r ω ∂P)
    (hError : Tendsto (fun r => ∫ ω, |Q r ω - q| ∂P) l (𝓝 0)) :
    Tendsto (fun r => (∫ ω, Z r ω * phaseUnit (M r ω) ∂P) -
      (Real.exp (-q / 2) : ℂ) * (∫ ω, Z r ω ∂P)) l (𝓝 0) := by
  apply squeeze_zero_norm (fun r => phase_characteristic_error_of_compensated_identity
    (Z r) (M r) (Q r) q B (hZ r) (hM r) (hQ r) (hZb r) (hQb r) hq (hL1 r)
      (hIdentity r))
  simpa only [mul_zero] using hError.const_mul (Real.exp ((B - q) / 2) / 2)

theorem aemeasurable_phase_timeIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (f : ℝ → Ω → ℝ) (hf : ∀ t, Measurable (f t)) {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => f t ω) (Icc a b)) :
    AEMeasurable (fun ω => ∫ t in Icc a b, f t ω) P := by
  have hm (n : ℕ) : Measurable (fun ω => phaseEulerRiemannSum a b n (fun t => f t ω)) := by
    unfold phaseEulerRiemannSum
    fun_prop
  have ht : TendstoInMeasure P (fun n ω => phaseEulerRiemannSum a b n (fun t => f t ω))
      atTop (fun ω => ∫ t in Icc a b, f t ω) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
      (hc.mono fun _ h => tendsto_phaseEulerRiemannSum hab h)
  exact ht.aemeasurable (fun n => (hm n).aemeasurable)

def sinePhaseMixedBracket (P : PhaseModel) (anchor : ℝ) (u v : ℝ × ℝ)
    (a b : ℝ) (ω : P.Sample) : ℝ :=
  ∫ t in Icc a b, (sinePhaseMixedCoefficient P anchor u v t ω).1 ^ 2 +
    (sinePhaseMixedCoefficient P anchor u v t ω).2 ^ 2

def phaseMixedVariance (u v : ℝ × ℝ) (a b : ℝ) : ℝ :=
  (u.1^2+u.2^2+v.1^2+v.2^2)*(b-a)

def phaseMixedBracketBound (u v : ℝ × ℝ) (a b : ℝ) : ℝ :=
  2*(|u.1|+|u.2|+|v.1|+|v.2|)^2*(b-a)

theorem sinePhaseMixedBracket_nonneg (P : PhaseModel) (anchor : ℝ) (u v : ℝ × ℝ)
    (a b : ℝ) (ω : P.Sample) : 0 ≤ sinePhaseMixedBracket P anchor u v a b ω :=
  integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sinePhaseMixedBracket_le (P : PhaseModel) (anchor : ℝ) (u v : ℝ × ℝ)
    {a b : ℝ} (hab : a ≤ b) (ω : P.Sample) :
    sinePhaseMixedBracket P anchor u v a b ω ≤ phaseMixedBracketBound u v a b := by
  let L := |u.1|+|u.2|+|v.1|+|v.2|
  have hE (t : ℝ) : ‖(sinePhaseMixedCoefficient P anchor u v t ω).1 ^ 2 +
      (sinePhaseMixedCoefficient P anchor u v t ω).2 ^ 2‖ ≤ 2*L^2 := by
    have hb := norm_phaseMixedCoefficient_le u v (P.phase anchor t ω)
    have h₁ : (sinePhaseMixedCoefficient P anchor u v t ω).1 ^ 2 ≤ L^2 :=
      sq_le_sq.mpr (((norm_fst_le _).trans hb).trans (le_abs_self _))
    have h₂ : (sinePhaseMixedCoefficient P anchor u v t ω).2 ^ 2 ≤ L^2 :=
      sq_le_sq.mpr (((norm_snd_le _).trans hb).trans (le_abs_self _))
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Icc a b)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun t _ => hE t)
  rw [Real.volume_real_Icc_of_le hab] at h
  exact (le_abs_self _).trans h

theorem phaseMixedVariance_le_bound (u v : ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) :
    phaseMixedVariance u v a b ≤ phaseMixedBracketBound u v a b := by
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
  have h₁ := sq_abs u.1
  have h₂ := sq_abs u.2
  have h₃ := sq_abs v.1
  have h₄ := sq_abs v.2
  nlinarith [mul_nonneg (abs_nonneg u.1) (abs_nonneg u.2),
    mul_nonneg (abs_nonneg u.1) (abs_nonneg v.1),
    mul_nonneg (abs_nonneg u.1) (abs_nonneg v.2),
    mul_nonneg (abs_nonneg u.2) (abs_nonneg v.1),
    mul_nonneg (abs_nonneg u.2) (abs_nonneg v.2),
    mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]

theorem aemeasurable_sinePhaseMixedBracket {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (anchor : ℝ) (u v : ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) :
    AEMeasurable (sinePhaseMixedBracket P anchor u v a b) P.law := by
  unfold sinePhaseMixedBracket
  refine aemeasurable_phase_timeIntegral (fun t ω =>
    (sinePhaseMixedCoefficient P anchor u v t ω).1 ^ 2 +
      (sinePhaseMixedCoefficient P anchor u v t ω).2 ^ 2) ?_ hab ?_
  · intro t
    have hp := ((hS anchor).1 t).mono (noisePast_le_space hN t) le_rfl
    unfold sinePhaseMixedCoefficient phaseMixedCoefficient
    fun_prop
  · filter_upwards [(hS anchor).2.1] with ω hω
    have hp := hω.1
    apply Continuous.continuousOn
    unfold sinePhaseMixedCoefficient phaseMixedCoefficient
    fun_prop

/-- The actual mixed original/rotated increment obeys the marked Gaussian
characteristic estimate with its exact bracket. The constant is independent
of the chosen bounded raw-past mark. -/
theorem sinePhaseMixed_characteristic_error {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (anchor : ℝ)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ)
    (Z : P.Sample → ℂ) (hZ : @Measurable P.Sample ℂ (noisePast P a) _ Z)
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1) :
    ‖(∫ ω, Z ω * phaseUnit (sinePhaseMixedIncrement hN hS anchor hab u v ω) ∂P.law) -
      (Real.exp (-phaseMixedVariance u v a b / 2) : ℂ) * (∫ ω, Z ω ∂P.law)‖ ≤
      (Real.exp ((phaseMixedBracketBound u v a b-phaseMixedVariance u v a b)/2)/2) *
        ∫ ω, |sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b| ∂P.law := by
  have hQ := aemeasurable_sinePhaseMixedBracket hN hS anchor u v hab
  have hM : Measurable (sinePhaseMixedIncrement hN hS anchor hab u v) := by
    have hi := (hN.1 b).sub (hN.1 a)
    have hr := (measurable_sinePhaseRotatedIncrement_past hN hS anchor hab).mono
      (noisePast_le_space hN b) le_rfl
    unfold sinePhaseMixedIncrement
    exact (((hi.fst.const_mul _).add (hi.snd.const_mul _)).add
      (hr.fst.const_mul _)).add (hr.snd.const_mul _)
  apply phase_characteristic_error_of_compensated_identity_ae Z _ _ _ _
    (hZ.mono (noisePast_le_space hN a) le_rfl) hM hQ hZb
    (Eventually.of_forall (sinePhaseMixedBracket_le P anchor u v hab))
    (phaseMixedVariance_le_bound u v hab) _ (sinePhaseMixed_compensated_identity hN hS anchor hab u v Z hZ hZb)
  have ha : AEStronglyMeasurable (fun ω =>
      |sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b|) P.law :=
    (continuous_abs.measurable.comp_aemeasurable (hQ.sub aemeasurable_const)).aestronglyMeasurable
  apply Integrable.of_bound ha
    (|phaseMixedBracketBound u v a b|+|phaseMixedVariance u v a b|)
  exact Eventually.of_forall fun ω => by
      change ‖|sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b|‖ ≤ _
      rw [Real.norm_eq_abs, abs_abs]
      have hb := sinePhaseMixedBracket_le P anchor u v hab ω
      have hn := sinePhaseMixedBracket_nonneg P anchor u v a b ω
      have ha := abs_sub (sinePhaseMixedBracket P anchor u v a b ω) (phaseMixedVariance u v a b)
      rw [abs_of_nonneg hn] at ha
      exact ha.trans (by linarith [le_abs_self (phaseMixedBracketBound u v a b)])

/-- Exact bracket cancellation: only the sine and cosine phase integrals
remain after subtracting the deterministic mixed variance. -/
theorem ae_sinePhaseMixedBracket_sub_variance {P : PhaseModel} {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) (anchor : ℝ) (u v : ℝ × ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ω ∂P.law,
      sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b =
        2*(u.1*v.1+u.2*v.2)*(∫ t in Icc a b, Real.cos (P.phase anchor t ω)) +
        2*(u.2*v.1-u.1*v.2)*(∫ t in Icc a b, Real.sin (P.phase anchor t ω)) := by
  filter_upwards [(hS anchor).2.1] with ω hω
  have hp := hω.1
  have hc : IntegrableOn (fun t => Real.cos (P.phase anchor t ω)) (Icc a b) volume :=
    (Real.continuous_cos.comp hp).continuousOn.integrableOn_compact isCompact_Icc
  have hs : IntegrableOn (fun t => Real.sin (P.phase anchor t ω)) (Icc a b) volume :=
    (Real.continuous_sin.comp hp).continuousOn.integrableOn_compact isCompact_Icc
  have h₀ : IntegrableOn (fun _ : ℝ => u.1^2+u.2^2+v.1^2+v.2^2) (Icc a b) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  unfold sinePhaseMixedBracket sinePhaseMixedCoefficient
  simp_rw [phaseMixedCoefficient_energy]
  have hc' := hc.const_mul (2*(u.1*v.1+u.2*v.2))
  have hs' := hs.const_mul (2*(u.2*v.1-u.1*v.2))
  have hAdd₁ : (∫ t in Icc a b,
      u.1^2+u.2^2+v.1^2+v.2^2 + 2*(u.1*v.1+u.2*v.2)*Real.cos (P.phase anchor t ω) +
        2*(u.2*v.1-u.1*v.2)*Real.sin (P.phase anchor t ω)) =
      (∫ t in Icc a b, u.1^2+u.2^2+v.1^2+v.2^2 +
        2*(u.1*v.1+u.2*v.2)*Real.cos (P.phase anchor t ω)) +
      (∫ t in Icc a b, 2*(u.2*v.1-u.1*v.2)*Real.sin (P.phase anchor t ω)) := by
    simpa only [Pi.add_apply] using integral_add (h₀.add hc') hs'
  have hAdd₂ : (∫ t in Icc a b, u.1^2+u.2^2+v.1^2+v.2^2 +
        2*(u.1*v.1+u.2*v.2)*Real.cos (P.phase anchor t ω)) =
      (∫ _t in Icc a b, u.1^2+u.2^2+v.1^2+v.2^2) +
        (∫ t in Icc a b, 2*(u.1*v.1+u.2*v.2)*Real.cos (P.phase anchor t ω)) := by
    simpa only [Pi.add_apply] using integral_add h₀ hc'
  rw [hAdd₁, hAdd₂, integral_const_mul, integral_const_mul,
    setIntegral_const, Real.volume_real_Icc_of_le hab]
  simp only [smul_eq_mul, phaseMixedVariance]
  ring

def phaseMixedOscillationConstant (u v : ℝ × ℝ) : ℝ :=
  |2*(u.1*v.1+u.2*v.2)|+|2*(u.2*v.1-u.1*v.2)|

theorem ae_abs_sinePhaseMixedBracket_sub_variance_le_oscillation
    {P : PhaseModel} {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (anchor : ℝ) (u v : ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ω ∂P.law,
      |sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b| ≤
        phaseMixedOscillationConstant u v * ‖phaseOscillatoryIntegral (P.phase anchor) a b ω‖ := by
  filter_upwards [(hS anchor).2.1, ae_sinePhaseMixedBracket_sub_variance hS anchor u v hab]
    with ω hω hEq
  have hp := hω.1
  have hi : IntegrableOn (fun t => oscillationUnit (P.phase anchor t ω)) (Icc a b) volume :=
    (continuous_oscillationUnit.comp hp).continuousOn.integrableOn_compact isCompact_Icc
  have hInt : (∫ t in Icc a b, oscillationUnit (P.phase anchor t ω)) =
      phaseOscillatoryIntegral (P.phase anchor) a b ω := by
    rw [phaseOscillatoryIntegral, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hc : (∫ t in Icc a b, Real.cos (P.phase anchor t ω)) =
      (phaseOscillatoryIntegral (P.phase anchor) a b ω).re := by
    have h := integral_re hi
    change (∫ t in Icc a b, (oscillationUnit (P.phase anchor t ω)).re) =
      (∫ t in Icc a b, oscillationUnit (P.phase anchor t ω)).re at h
    rw [hInt] at h
    simpa only [oscillationUnit, Complex.exp_ofReal_mul_I_re] using h
  have hs : (∫ t in Icc a b, Real.sin (P.phase anchor t ω)) =
      (phaseOscillatoryIntegral (P.phase anchor) a b ω).im := by
    have h := integral_im hi
    change (∫ t in Icc a b, (oscillationUnit (P.phase anchor t ω)).im) =
      (∫ t in Icc a b, oscillationUnit (P.phase anchor t ω)).im at h
    rw [hInt] at h
    simpa only [oscillationUnit, Complex.exp_ofReal_mul_I_im] using h
  rw [hEq, hc, hs]
  have hRe := Complex.abs_re_le_norm (phaseOscillatoryIntegral (P.phase anchor) a b ω)
  have hIm := Complex.abs_im_le_norm (phaseOscillatoryIntegral (P.phase anchor) a b ω)
  calc
    _ ≤ |2*(u.1*v.1+u.2*v.2)| * |(phaseOscillatoryIntegral (P.phase anchor) a b ω).re| +
        |2*(u.2*v.1-u.1*v.2)| * |(phaseOscillatoryIntegral (P.phase anchor) a b ω).im| := by
      simpa only [abs_mul] using abs_add_le
        (2*(u.1*v.1+u.2*v.2)*(phaseOscillatoryIntegral (P.phase anchor) a b ω).re)
        (2*(u.2*v.1-u.1*v.2)*(phaseOscillatoryIntegral (P.phase anchor) a b ω).im)
    _ ≤ _ := by
      unfold phaseMixedOscillationConstant
      nlinarith [abs_nonneg (2*(u.1*v.1+u.2*v.2)), abs_nonneg (2*(u.2*v.1-u.1*v.2))]

theorem sinePhaseMixed_characteristic_error_oscillation {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (anchor : ℝ)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ)
    (Z : P.Sample → ℂ) (hZ : @Measurable P.Sample ℂ (noisePast P a) _ Z)
    (hZb : ∀ᵐ ω ∂P.law, ‖Z ω‖ ≤ 1) :
    ‖(∫ ω, Z ω * phaseUnit (sinePhaseMixedIncrement hN hS anchor hab u v ω) ∂P.law) -
      (Real.exp (-phaseMixedVariance u v a b / 2) : ℂ) * (∫ ω, Z ω ∂P.law)‖ ≤
      (Real.exp ((phaseMixedBracketBound u v a b-phaseMixedVariance u v a b)/2)/2) *
        (phaseMixedOscillationConstant u v *
          ∫ ω, ‖phaseOscillatoryIntegral (P.phase anchor) a b ω‖ ∂P.law) := by
  apply (sinePhaseMixed_characteristic_error hN hS anchor hab u v Z hZ hZb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hQ := aemeasurable_sinePhaseMixedBracket hN hS anchor u v hab
  have ha : AEStronglyMeasurable (fun ω =>
      |sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b|) P.law :=
    (continuous_abs.measurable.comp_aemeasurable (hQ.sub aemeasurable_const)).aestronglyMeasurable
  have hL1 : Integrable (fun ω =>
      |sinePhaseMixedBracket P anchor u v a b ω-phaseMixedVariance u v a b|) P.law := by
    apply Integrable.of_bound ha (|phaseMixedBracketBound u v a b|+|phaseMixedVariance u v a b|)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      have hb := sinePhaseMixedBracket_le P anchor u v hab ω
      have hn := sinePhaseMixedBracket_nonneg P anchor u v a b ω
      have hh := abs_sub (sinePhaseMixedBracket P anchor u v a b ω) (phaseMixedVariance u v a b)
      rw [abs_of_nonneg hn] at hh
      exact hh.trans (by linarith [le_abs_self (phaseMixedBracketBound u v a b)])
  have ho : Integrable (fun ω => ‖phaseOscillatoryIntegral (P.phase anchor) a b ω‖) P.law :=
    Integrable.of_bound (aestronglyMeasurable_sinePhaseOscillatoryIntegral hN hS anchor a b).norm
      |b-a| (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_phaseOscillatoryIntegral_le _ _ _ _)
  calc
    _ ≤ ∫ ω, phaseMixedOscillationConstant u v *
        ‖phaseOscillatoryIntegral (P.phase anchor) a b ω‖ ∂P.law :=
      integral_mono_ae hL1 (ho.const_mul _)
        (ae_abs_sinePhaseMixedBracket_sub_variance_le_oscillation hS anchor u v hab)
    _ = _ := integral_const_mul _ _

/-- Uniform marked decoupling on one actual interval. The bounded raw-past
mark is allowed to depend on the diverging anchor parameter. -/
theorem sinePhaseMixed_characteristic_tendsto {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ × ℝ)
    (Z : ℝ → P.Sample → ℂ)
    (hZ : ∀ r, @Measurable P.Sample ℂ (noisePast P a) _ (Z r))
    (hZb : ∀ r, ∀ᵐ ω ∂P.law, ‖Z r ω‖ ≤ 1) :
    Tendsto (fun r =>
      (∫ ω, Z r ω * phaseUnit (sinePhaseMixedIncrement hN hS r hab u v ω) ∂P.law) -
        (Real.exp (-phaseMixedVariance u v a b / 2) : ℂ) * (∫ ω, Z r ω ∂P.law)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun r =>
    sinePhaseMixed_characteristic_error_oscillation hN hS r hab u v (Z r) (hZ r) (hZb r))
  simpa only [mul_zero] using
    ((sinePhase_oscillatoryIntegral_tendsto_L1_zero hN hβ hS hab).const_mul
      (phaseMixedOscillationConstant u v)).const_mul
        (Real.exp ((phaseMixedBracketBound u v a b-phaseMixedVariance u v a b)/2)/2)

end

end SineBetaTailTriviality

end
