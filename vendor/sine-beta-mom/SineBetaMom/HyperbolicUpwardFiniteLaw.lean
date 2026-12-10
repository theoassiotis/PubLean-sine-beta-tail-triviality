module

public import SineBetaMom.BrownianWeightedIntegralContinuousExistence
public import SineBetaMom.BrownianTiltPathLimit
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- Joint finite-dimensional noise laws on the closed horizon. The source
variables are ordered horizontally then vertically, matching the planar driver. -/
def HyperbolicPlanarFiniteLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μB μW : Measure OneSidedRealPath) (T : ℝ≥0) (W B : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ m (t : Fin m → ℝ≥0), (∀ i, t i ≤ T) →
    HasLaw (fun ω i => (W (t i) ω,B (t i) ω))
      ((μB.prod μW).map (fun p i => (p.2 (t i),p.1 (t i)))) ν

/-- The upward source height, evaluated at a time and a vertical noise value. -/
noncomputable def hyperbolicUpwardHeight (δ : ℝ) (t : ℝ) (vertical : ℝ) : ℝ :=
  Real.exp (vertical+(δ+1/2)*t)

/-- Uniform left-endpoint sum for the upward horizontal integral started at zero. -/
noncomputable def hyperbolicUpwardUniformSum {Ω : Type*} (δ : ℝ)
    (W B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  brownianUniformWeightedSum W (fun u => hyperbolicUpwardHeight δ u (B u.toNNReal ω)) 0 t n ω

theorem hyperbolicUpwardUniformSum_eq_sum_range {Ω : Type*} (δ : ℝ)
    (W B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    let s := phaseEulerUniformGrid 0 (t:ℝ) n
    hyperbolicUpwardUniformSum δ W B t n ω =
      ∑ j ∈ Finset.range n, hyperbolicUpwardHeight δ (s j) (B (s j).toNNReal ω) *
        (W (s (j+1)).toNNReal ω-W (s j).toNNReal ω) :=
  brownianUniformWeightedSum_eq_sum_range W _ _ _ _ _

theorem hyperbolicUpwardHeight_eq_height (δ : ℝ) (t : ℝ≥0) (p : OneSidedRealPath) :
    hyperbolicUpwardHeight δ t (p t) =
      hyperbolicHeight (-δ-1+1/2) (extendOneSidedPath p) t := by
  simp only [hyperbolicUpwardHeight,hyperbolicHeight,extendOneSidedPath,Real.toNNReal_coe]
  congr 1
  ring

private theorem measurable_hyperbolicBrownianRow {J : Type*} (t : J → ℝ≥0) :
    Measurable (fun (p : OneSidedRealPath × OneSidedRealPath) i => (p.2 (t i),p.1 (t i))) :=
  Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval (t i)).comp measurable_snd).prodMk
      ((ContinuousMap.measurable_eval (t i)).comp measurable_fst)

private theorem hyperbolicPlanarFiniteLaw_fintype {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μB μW : Measure OneSidedRealPath}
    {W B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (h : HyperbolicPlanarFiniteLaw ν μB μW T W B) {J : Type*} [Fintype J]
    (s : J → ℝ≥0) (hs : ∀ j, s j ≤ T) :
    HasLaw (fun ω i => (W (s i) ω,B (s i) ω))
      ((μB.prod μW).map (fun p i => (p.2 (s i),p.1 (s i)))) ν := by
  classical
  let e := Fintype.equivFin J
  let R (v : Fin (Fintype.card J) → ℝ × ℝ) (j : J) := v (e j)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
  let t := s ∘ e.symm
  have hL := h (Fintype.card J) t (fun i => hs (e.symm i))
  have hAe := hR.comp_aemeasurable hL.aemeasurable
  have hMap := congrArg (Measure.map R) hL.map_eq
  rw [hR.aemeasurable.map_map_of_aemeasurable hL.aemeasurable,
    Measure.map_map hR (measurable_hyperbolicBrownianRow t)] at hMap
  exact ⟨by simpa only [Function.comp_def,R,t,Equiv.symm_apply_apply] using hAe,
    by simpa only [Function.comp_def,R,t,Equiv.symm_apply_apply] using hMap⟩

/-- Limits in probability on two probability spaces have the same law if
each pair of approximating observations has the same law. -/
theorem hasLaw_of_tendstoInMeasure_eq_varying_reference
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {Xn : ℕ → Ω → E} {Yn : ℕ → Ω' → E} {X : Ω → E} {Y : Ω' → E}
    (hN : ∀ n, HasLaw (Xn n) (μ.map (Yn n)) ν) (hM : ∀ n, AEMeasurable (Yn n) μ)
    (hX : TendstoInMeasure ν Xn atTop X) (hY : TendstoInMeasure μ Yn atTop Y) :
    HasLaw X (μ.map Y) ν := by
  have hν := hX.tendstoInDistribution (fun n => (hN n).aemeasurable)
  have hμ := hY.tendstoInDistribution hM
  let A (n : ℕ) : ProbabilityMeasure E := ⟨ν.map (Xn n),inferInstance⟩
  let B (n : ℕ) : ProbabilityMeasure E := ⟨μ.map (Yn n),inferInstance⟩
  have hEq : A = B := funext fun n => Subtype.ext (hN n).map_eq
  have hT := hν.tendsto
  change Tendsto A atTop _ at hT
  rw [hEq] at hT
  have hLast := tendsto_nhds_unique hT hμ.tendsto
  exact ⟨hν.aemeasurable_limit,congrArg (fun ρ : ProbabilityMeasure E => (ρ : Measure E)) hLast⟩

private theorem tendstoInMeasure_const_obs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (f : Ω → ℝ) : TendstoInMeasure ν (fun _ : ℕ => f) atTop f := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [hε.not_ge]

private theorem hasLaw_hyperbolicUpwardUniformSum_row {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μB μW : Measure OneSidedRealPath}
    {W B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (h : HyperbolicPlanarFiniteLaw ν μB μW T W B) (δ : ℝ)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : ∀ i, t i ≤ T) (n : ℕ) :
    HasLaw (fun ω i => (hyperbolicUpwardUniformSum δ W B (t i) n ω,
      hyperbolicUpwardHeight δ (t i) (B (t i) ω)))
      ((μB.prod μW).map (fun p i =>
        (hyperbolicUpwardUniformSum δ (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.2 u)
          (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.1 u) (t i) n p,
          hyperbolicUpwardHeight δ (t i) (p.1 (t i))))) ν := by
  let J := Fin m ⊕ (Fin m × Fin (n+1))
  let τ (i : Fin m) := phaseEulerUniformGrid 0 (t i : ℝ) n
  let s : J → ℝ≥0 := Sum.elim t (fun ij => (τ ij.1 ij.2.val).toNNReal)
  have hGrid (i : Fin m) (j : Fin (n+1)) : (τ i j.val).toNNReal ≤ t i := by
    by_cases hn : 0 < n
    · simpa only [Real.toNNReal_coe] using Real.toNNReal_mono
        (phaseEulerUniformGrid_mem_Icc (NNReal.coe_nonneg (t i)) hn (Nat.le_of_lt_succ j.isLt)).2
    · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
      simp [τ,phaseEulerUniformGrid,hz]
  have hS (j : J) : s j ≤ T := by
    cases j with
    | inl i => exact ht i
    | inr ij => exact (hGrid ij.1 ij.2).trans (ht ij.1)
  let A (ω : Ω) (j : J) := (W (s j) ω,B (s j) ω)
  let R (p : OneSidedRealPath × OneSidedRealPath) (j : J) := (p.2 (s j),p.1 (s j))
  let D (v : J → ℝ × ℝ) (i : Fin m) : ℝ × ℝ :=
    ((∑ j : Fin n, hyperbolicUpwardHeight δ (τ i j.val) (v (Sum.inr (i,j.castSucc))).2 *
      ((v (Sum.inr (i,j.succ))).1-(v (Sum.inr (i,j.castSucc))).1)),
      hyperbolicUpwardHeight δ (t i) (v (Sum.inl i)).2)
  have hExp (r : ℝ) (j : J) : Measurable (fun v : J → ℝ × ℝ =>
      hyperbolicUpwardHeight δ r (v j).2) :=
    Real.continuous_exp.measurable.comp (((measurable_pi_apply j).snd).add_const _)
  have hD : Measurable D := by
    apply Measurable.of_eval
    intro i
    refine (Finset.measurable_sum _ fun j _ => ?_).prodMk (hExp _ _)
    exact (hExp _ _).mul (((measurable_pi_apply _).fst).sub ((measurable_pi_apply _).fst))
  have hDA (ω : Ω) (i : Fin m) : D (A ω) i =
      (hyperbolicUpwardUniformSum δ W B (t i) n ω,hyperbolicUpwardHeight δ (t i) (B (t i) ω)) := rfl
  have hDR (p : OneSidedRealPath × OneSidedRealPath) (i : Fin m) : D (R p) i =
      (hyperbolicUpwardUniformSum δ (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.2 u)
          (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.1 u) (t i) n p,
          hyperbolicUpwardHeight δ (t i) (p.1 (t i))) := rfl
  have hA : HasLaw A ((μB.prod μW).map R) ν := hyperbolicPlanarFiniteLaw_fintype h s hS
  have hEq := congrArg (Measure.map D) hA.map_eq
  rw [hD.aemeasurable.map_map_of_aemeasurable hA.aemeasurable,
    Measure.map_map hD (measurable_hyperbolicBrownianRow s)] at hEq
  have hDAEq : D ∘ A = fun ω i =>
      (hyperbolicUpwardUniformSum δ W B (t i) n ω,hyperbolicUpwardHeight δ (t i) (B (t i) ω)) :=
    funext fun ω => funext (hDA ω)
  have hDREq : D ∘ R = fun p i =>
      (hyperbolicUpwardUniformSum δ (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.2 u)
        (fun u (p : OneSidedRealPath × OneSidedRealPath) => p.1 u) (t i) n p,
        hyperbolicUpwardHeight δ (t i) (p.1 (t i))) :=
    funext fun p => funext (hDR p)
  change ν.map (D ∘ A) = (μB.prod μW).map (D ∘ R) at hEq
  exact ⟨hDAEq ▸ hD.comp_aemeasurable hA.aemeasurable, hDAEq ▸ hDREq ▸ hEq⟩

/-- On any probability space, joint Brownian noise laws and horizontal
left-sum limits from zero determine the same finite geometry laws as
the upward variance-clock construction. No path continuity is imposed
on the input noise or horizontal observations. -/
theorem hasLaw_hyperbolicUpwardGeometry_finite
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) {T : ℝ≥0} {W B X : ℝ≥0 → Ω → ℝ}
    (hNoise : HyperbolicPlanarFiniteLaw ν μB μW T W B)
    (hX0 : ∀ᵐ ω ∂ν, X 0 ω = 0)
    (hLeft : ∀ t ≤ T, TendstoInMeasure ν (hyperbolicUpwardUniformSum δ W B t) atTop
      (fun ω => X t ω-X 0 ω))
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    HasLaw (fun ω i => (X (t i) ω,hyperbolicUpwardHeight δ (t i) (B (t i) ω)))
      ((μB.prod μW).map (fun p i => (hyperbolicHorizontalClockPath (-δ-1) p.1 p.2 (t i),
        hyperbolicUpwardHeight δ (t i) (p.1 (t i))))) ν := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let d := -δ-1
  let g (p : OneSidedRealPath × ℝ) := hyperbolicUpwardHeight δ p.2 (p.1 p.2.toNNReal)
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
    continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
  have hG : Measurable g :=
    (Real.continuous_exp.comp (hEval.add (continuous_snd.const_mul (δ+1/2)))).measurable
  have hC (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    Real.continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).add
      (continuous_id.const_mul (δ+1/2)))
  obtain ⟨Z,hZ,hZ0,hZLeft,hClock⟩ := exists_brownianUniformWeightedContinuousProcess (η := μB) hW hW hG hC
  let U (u : ℝ≥0) (n : ℕ) (p : OneSidedRealPath × OneSidedRealPath) :=
    hyperbolicUpwardUniformSum δ (fun v (p : OneSidedRealPath × OneSidedRealPath) => p.2 v)
      (fun v (p : OneSidedRealPath × OneSidedRealPath) => p.1 v) u n p
  let V (u : ℝ≥0) (p : OneSidedRealPath × OneSidedRealPath) := hyperbolicUpwardHeight δ u (p.1 u)
  have hU (u : ℝ≥0) : TendstoInMeasure (μB.prod μW) (U u) atTop (fun p => Z p u) := by
    have hL : TendstoInMeasure (μB.prod μW) (U u) atTop (fun p => Z p u-Z p 0) := by
      simpa only [NNReal.coe_zero,U,hyperbolicUpwardUniformSum,g,brownianUniformWeightedSum_eq_sum_range]
        using hZLeft 0 u zero_le
    exact hL.congr_right (hZ0.mono fun p hp => sub_eq_self.mpr hp)
  have hUM (u : ℝ≥0) (n : ℕ) : Measurable (U u n) := by
    simp only [U,hyperbolicUpwardUniformSum_eq_sum_range]
    exact Finset.measurable_sum _ fun j _ =>
      (hG.comp (measurable_fst.prodMk measurable_const)).mul
        (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
          ((ContinuousMap.measurable_eval _).comp measurable_snd))
  have hVM (u : ℝ≥0) : Measurable (V u) :=
    Real.continuous_exp.measurable.comp
      (((ContinuousMap.measurable_eval u).comp measurable_fst).add_const _)
  have hXLim (u : ℝ≥0) (hu : u ≤ T) :
      TendstoInMeasure ν (hyperbolicUpwardUniformSum δ W B u) atTop (X u) :=
    (hLeft u hu).congr_right (hX0.mono fun ω hω => sub_eq_self.mpr hω)
  have hVecL :
      TendstoInMeasure ν (fun n ω i => (hyperbolicUpwardUniformSum δ W B (t i) n ω,
        hyperbolicUpwardHeight δ (t i) (B (t i) ω))) atTop
        (fun ω i => (X (t i) ω,hyperbolicUpwardHeight δ (t i) (B (t i) ω))) :=
    tendstoInMeasure_pi_fintype fun i =>
      tendstoInMeasure_prodMk (hXLim (t i) (ht i)) (tendstoInMeasure_const_obs _)
  have hVecR : TendstoInMeasure (μB.prod μW) (fun n p i => (U (t i) n p,V (t i) p))
      atTop (fun p i => (Z p (t i),V (t i) p)) :=
    tendstoInMeasure_pi_fintype fun i =>
      tendstoInMeasure_prodMk (hU (t i)) (tendstoInMeasure_const_obs _)
  have hLaw := hasLaw_of_tendstoInMeasure_eq_varying_reference
    (fun n => hasLaw_hyperbolicUpwardUniformSum_row hNoise δ t ht n)
    (fun n => (Measurable.of_eval fun i => (hUM (t i) n).prodMk (hVM (t i))).aemeasurable)
    hVecL hVecR
  have hWgt (p : OneSidedRealPath) :
      hyperbolicHeight (d+1/2) (extendOneSidedPath p) = fun u => g (p,u) := by
    funext u
    simp only [g,d,hyperbolicHeight,hyperbolicUpwardHeight,extendOneSidedPath]
    congr 1
    ring
  have hClockEq (p : OneSidedRealPath × OneSidedRealPath) :
      hyperbolicHorizontalClockPath d p.1 p.2 =
        brownianWeightedClockPath (fun u => g (p.1,u)) (hC p.1) p.2 := by
    ext u
    simp only [hyperbolicHorizontalClockPath,brownianWeightedClockPath_apply,hWgt]
  let R (p : OneSidedRealPath × OneSidedRealPath) (i : Fin m) :=
    (p.2 (t i),hyperbolicUpwardHeight δ (t i) (p.1 (t i)))
  have hR : Measurable R := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval (t i)).comp measurable_snd).prodMk (hVM (t i))
  have hZpair : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => (p.1,Z p)) :=
    measurable_fst.prodMk hZ
  have hZclock : Measurable (fun p : OneSidedRealPath × OneSidedRealPath =>
      (p.1,hyperbolicHorizontalClockPath d p.1 p.2)) := by
    simp_rw [hClockEq]
    exact measurable_fst.prodMk (measurable_brownianWeightedClockPath hG hC)
  simp_rw [← hClockEq] at hClock
  have hQ := congrArg (Measure.map R) hClock
  rw [Measure.map_map hR hZpair,Measure.map_map hR hZclock] at hQ
  exact ⟨hLaw.aemeasurable,hLaw.map_eq.trans hQ⟩

end SineBetaMom

end
