module

public import SineBetaMom.CJGaussianPhysicalMesh
public import SineBetaMom.BrownianNoiseExistenceScalar
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Every continuous Brownian-time observable converges uniformly after the
finite Jacobi clock is replaced by the limiting physical clock on a compact prefix. -/
theorem tendstoUniformlyOn_comp_cjGaussianPhysicalMeshTime {E : Type*} [UniformSpace E]
    {f : ℝ≥0 → E} (hf : Continuous f) {β T : ℝ} (hβ : 0 < β) (hT : T < 1) :
    TendstoUniformlyOn (fun n s => f (cjGaussianPhysicalMeshTime β n s))
      (fun s => f (hyperbolicPhysicalTime β s).toNNReal) atTop (Icc 0 T) := by
  let A := Icc (0:ℝ≥0) (cjGaussianPhysicalMeshBound β T)
  have hF : ∀ n s, s ∈ Icc (0:ℝ) T → cjGaussianPhysicalMeshTime β n s ∈ A := by
    intro n s hs
    exact ⟨zero_le, cjGaussianPhysicalMeshTime_le_compact hβ (hs.1.trans hs.2) hT n hs.2⟩
  have hG (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : (hyperbolicPhysicalTime β s).toNNReal ∈ A :=
    ⟨zero_le, hyperbolicPhysicalTime_toNNReal_le_compact hβ hT hs⟩
  have hUC : UniformContinuousOn f A := isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually (Eventually.of_forall hF) hG hUC
    (tendstoUniformlyOn_cjGaussianPhysicalMeshTime hβ hT)

/-- The supremum over the physical prefix of the absolute error of a
continuous real observable evaluated at the two clocks. -/
noncomputable def cjGaussianPhysicalMeshPathError (β : ℝ) (n : ℕ) (T : ℝ)
    (w : OneSidedRealPath) : ℝ :=
  sSup (range (fun s : Icc (0:ℝ) T =>
    |w (cjGaussianPhysicalMeshTime β n s) - w (hyperbolicPhysicalTime β s).toNNReal|))

private theorem bddAbove_cjGaussianPhysicalMeshPathError {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    (n : ℕ) (w : OneSidedRealPath) : BddAbove (range (fun s : Icc (0:ℝ) T =>
      |w (cjGaussianPhysicalMeshTime β n s) - w (hyperbolicPhysicalTime β s).toNNReal|)) := by
  let A := Icc (0:ℝ≥0) (cjGaussianPhysicalMeshBound β T)
  obtain ⟨a,ha,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le : (0:ℝ≥0) ≤ cjGaussianPhysicalMeshBound β T))
    (w.continuous.abs.continuousOn)
  refine ⟨2*|w a|, ?_⟩
  rintro r ⟨s,rfl⟩
  have hS := s.property
  have h1 : cjGaussianPhysicalMeshTime β n s ∈ A :=
    ⟨zero_le, cjGaussianPhysicalMeshTime_le_compact hβ (hS.1.trans hS.2) hT n hS.2⟩
  have h2 : (hyperbolicPhysicalTime β s).toNNReal ∈ A :=
    ⟨zero_le, hyperbolicPhysicalTime_toNNReal_le_compact hβ hT hS⟩
  have h1' : |w (cjGaussianPhysicalMeshTime β n s)| ≤ |w a| := hMax h1
  have h2' : |w (hyperbolicPhysicalTime β s).toNNReal| ≤ |w a| := hMax h2
  exact (abs_sub _ _).trans (by linarith)

theorem le_cjGaussianPhysicalMeshPathError {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    (n : ℕ) (w : OneSidedRealPath) {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    |w (cjGaussianPhysicalMeshTime β n s) - w (hyperbolicPhysicalTime β s).toNNReal| ≤
      cjGaussianPhysicalMeshPathError β n T w :=
  le_csSup (bddAbove_cjGaussianPhysicalMeshPathError hβ hT n w) ⟨⟨s,hs⟩, rfl⟩

theorem cjGaussianPhysicalMeshPathError_nonneg {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (n : ℕ) (w : OneSidedRealPath) : 0 ≤ cjGaussianPhysicalMeshPathError β n T w :=
  (abs_nonneg _).trans (le_cjGaussianPhysicalMeshPathError hβ hT n w ⟨le_rfl,hT₀⟩)

/-- The exact supremum error is measurable as a function of the continuous
observable. The strict superlevel set is an open union of evaluation events. -/
theorem measurable_cjGaussianPhysicalMeshPathError {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (n : ℕ) : Measurable (cjGaussianPhysicalMeshPathError β n T) := by
  apply measurable_of_Ioi
  intro a
  let v (s : Icc (0:ℝ) T) (w : OneSidedRealPath) :=
    |w (cjGaussianPhysicalMeshTime β n s) - w (hyperbolicPhysicalTime β s).toNNReal|
  have hNonempty : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT₀⟩⟩
  have hEq : cjGaussianPhysicalMeshPathError β n T ⁻¹' Ioi a = ⋃ s, {w | a < v s w} := by
    ext w
    simp only [mem_preimage, mem_Ioi, cjGaussianPhysicalMeshPathError, mem_iUnion, mem_ofPred_eq]
    rw [lt_csSup_iff (bddAbove_cjGaussianPhysicalMeshPathError hβ hT n w) (range_nonempty _)]
    simp only [mem_range, exists_exists_eq_and, v]
  rw [hEq]
  refine (isOpen_iUnion fun s => isOpen_lt continuous_const ?_).measurableSet
  exact ((continuous_eval_const (cjGaussianPhysicalMeshTime β n s)).sub
    (continuous_eval_const ((hyperbolicPhysicalTime β s).toNNReal))).abs

theorem tendsto_cjGaussianPhysicalMeshPathError {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (w : OneSidedRealPath) :
    Tendsto (fun n => cjGaussianPhysicalMeshPathError β n T w) atTop (𝓝 0) := by
  have hU := tendstoUniformlyOn_comp_cjGaussianPhysicalMeshTime w.continuous hβ hT
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cjGaussianPhysicalMeshPathError_nonneg hβ hT₀ hT n w)]
  have h : cjGaussianPhysicalMeshPathError β n T w ≤ ε/2 := by
    let v (s : Icc (0:ℝ) T) :=
      |w (cjGaussianPhysicalMeshTime β n s) - w (hyperbolicPhysicalTime β s).toNNReal|
    let s₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT₀⟩
    have hNonempty : (range v).Nonempty := ⟨v s₀, mem_range_self s₀⟩
    change sSup (range v) ≤ ε/2
    apply csSup_le hNonempty
    rintro r ⟨s,rfl⟩
    have hu := (hn s s.property).le
    rw [dist_comm, Real.dist_eq] at hu
    exact hu
  linarith

/-- A measurable continuous random observable has a measurable uniform
physical-clock error converging to zero almost surely and in probability. -/
theorem tendstoInMeasure_cjGaussianPhysicalMeshPathError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → OneSidedRealPath} (hX : AEMeasurable X μ)
    {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T) (hT : T < 1) :
    TendstoInMeasure μ (fun n ω => cjGaussianPhysicalMeshPathError β n T (X ω)) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((measurable_cjGaussianPhysicalMeshPathError hβ hT₀ hT n).comp_aemeasurable hX).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => tendsto_cjGaussianPhysicalMeshPathError hβ hT₀ hT (X ω)

end SineBetaMom

end
