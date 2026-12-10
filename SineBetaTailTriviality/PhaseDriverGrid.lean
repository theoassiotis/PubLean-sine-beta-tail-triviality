module

public import SineBetaTailTriviality.PhaseFourier
public import SineBetaTailTriviality.PhaseCharacteristic
public import SineBetaTailTriviality.PhaseGridGaussian
import Mathlib.Tactic

/-! The finite-grid stochastic input for the qualitative correlation-decay
route in arXiv:2610.10849v1, pp. 16–17. On the fixed late grid, apply the
marked one-interval characteristic bound successively. For a nonzero circle
mode, add the early mixed increment and send the early start to negative
infinity. The zero mode uses the exact independent-copy Brownian law. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace

namespace SineBetaTailTriviality

section ActualPhaseGrid

open SineBetaMom

variable {P : PhaseModel} [IsProbabilityMeasure P.law]
variable (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)

private theorem measurable_sinePhaseMixedIncrement_grid_past {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (r : ℝ) (u v : ℝ × ℝ) :
    @Measurable P.Sample ℝ (noisePast P c) _ (sinePhaseMixedIncrement hN hS r hab u v) := by
  have hOrig := measurable_noiseIncrement_past P hab hbc
  have hRot := (measurable_sinePhaseRotatedIncrement_past hN hS r hab).mono
    (monotone_noisePast P hbc) le_rfl
  exact (((hOrig.fst.const_mul _).add (hOrig.snd.const_mul _)).add
    (hRot.fst.const_mul _)).add (hRot.snd.const_mul _)

/-- The marked Gaussian limit on each actual phase-driver interval gives the
Gaussian test on any fixed monotone grid. The marks are advanced within the
checked raw-noise past. -/
theorem tendsto_sinePhaseMixed_grid_gaussian_error
    (hβ : 0 < β)
    (t : ℕ → ℝ) (ht : Monotone t) (u v : ℕ → ℝ × ℝ) (n : ℕ)
    (Z : ℝ → P.Sample → ℂ) (hZ : ∀ r, @Measurable P.Sample ℂ (noisePast P (t 0)) _ (Z r))
    (hZb : ∀ r, ∀ᵐ ω ∂P.law, ‖Z r ω‖ ≤ 1) :
    Tendsto (fun r => (∫ ω, phasePrefixMark (Z r)
        (fun k => sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k)) n ω ∂P.law) -
      (Real.exp (-(∑ k ∈ Finset.range n, phaseMixedVariance (u k) (v k) (t k) (t (k+1))) / 2) : ℂ) *
      ∫ ω, Z r ω ∂P.law) atTop (𝓝 0) := by
  let U (k : ℕ) (r : ℝ) := sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k)
  apply tendsto_marked_phase_grid_gaussian_error
    (ρ := fun _ => (⟨P.law, inferInstance⟩ : ProbabilityMeasure P.Sample)) Z U
    (fun k => phaseMixedVariance (u k) (v k) (t k) (t (k+1))) n
  intro k _
  have hPast (r : ℝ) : @Measurable P.Sample ℂ (noisePast P (t k)) _
      (phasePrefixMark (Z r) (fun i => U i r) k) := by
    apply @measurable_phasePrefixMark P.Sample (noisePast P (t k)) _ _ k
    · exact (hZ r).mono (monotone_noisePast P (ht (Nat.zero_le k))) le_rfl
    · exact fun i hi => measurable_sinePhaseMixedIncrement_grid_past hN hS
        (ht (Nat.le_succ i)) (ht (Nat.succ_le_of_lt hi)) r (u i) (v i)
  have hBound (r : ℝ) : ∀ᵐ ω ∂P.law, ‖phasePrefixMark (Z r) (fun i => U i r) k ω‖ ≤ 1 := by
    simpa only [norm_phasePrefixMark] using hZb r
  simpa only [phaseUnit, U, Nat.succ_eq_add_one, ProbabilityMeasure.coe_mk] using
    sinePhaseMixed_characteristic_tendsto hN hβ hS
    (ht (Nat.le_succ k)) (u k) (v k) (fun r => phasePrefixMark (Z r) (fun i => U i r) k)
    hPast hBound

/-- The mode with no anchor factor has exactly the summed Gaussian variance. -/
theorem tendsto_integral_sinePhaseMixed_grid
    (hβ : 0 < β)
    (t : ℕ → ℝ) (ht : Monotone t) (u v : ℕ → ℝ × ℝ) (n : ℕ) :
    Tendsto (fun r => ∫ ω, Complex.exp (Complex.I * ((∑ k ∈ Finset.range n,
      sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k) ω : ℝ) : ℂ)) ∂P.law)
      atTop (𝓝 (Real.exp (-(∑ k ∈ Finset.range n, phaseMixedVariance (u k) (v k) (t k) (t (k+1))) / 2) : ℂ)) := by
  let c : ℂ := Real.exp (-(∑ k ∈ Finset.range n, phaseMixedVariance (u k) (v k) (t k) (t (k+1))) / 2)
  have h := tendsto_sinePhaseMixed_grid_gaussian_error hN hS hβ t ht u v n
    (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ => Eventually.of_forall fun _ => by simp)
  have he : (∫ _ : P.Sample, (1 : ℂ) ∂P.law) = 1 := by simp
  simp only [phasePrefixMark, one_mul, he, mul_one] at h
  simpa only [c, sub_add_cancel, zero_add] using h.add_const c

private theorem sum_sinePhaseCenteredIncrement (P : PhaseModel) (β r : ℝ)
    (t : ℕ → ℝ) (n : ℕ) (ω : P.Sample) :
    (∑ k ∈ Finset.range n, sinePhaseCenteredIncrement P β r (t k) (t (k + 1)) ω) =
      sinePhaseCenteredIncrement P β r (t 0) (t n) ω := by
  let F (k : ℕ) := P.phase r (t k) ω - r * Real.exp (β * t k / 4)
  calc
    _ = ∑ k ∈ Finset.range n, (F (k + 1) - F k) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [F, sinePhaseCenteredIncrement]
      ring
    _ = F n - F 0 := Finset.sum_range_sub F n
    _ = _ := by dsimp [F, sinePhaseCenteredIncrement]; ring

/-- For a nonzero integer anchor mode, prepend an early interval, rewrite
the centered anchor by the rotated-minus-original first coordinate, and
let the early window increase. The late grid remains fixed throughout. -/
theorem tendsto_integral_sinePhaseAnchor_mixed_grid_zero (hβ : 0 < β)
    (t : ℕ → ℝ) (ht : Monotone t) (u v : ℕ → ℝ × ℝ) (n : ℕ) (m : ℤ) (hm : m ≠ 0) :
    Tendsto (fun r => ∫ ω, phaseUnit ((m : ℝ) * P.phase r (t n) ω) *
      phaseUnit (∑ k ∈ Finset.range n,
        sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k) ω) ∂P.law)
      atTop (𝓝 0) := by
  let s (S : ℝ) : ℕ → ℝ
    | 0 => min (-S) (t 0)
    | k + 1 => t k
  have hs (S : ℝ) : Monotone (s S) := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact min_le_right _ _
    | succ k => exact ht (Nat.le_succ k)
  let u' : ℕ → ℝ × ℝ
    | 0 => (-(m : ℝ), 0)
    | k + 1 => ((u k).1 - (m : ℝ), (u k).2)
  let v' : ℕ → ℝ × ℝ
    | 0 => ((m : ℝ), 0)
    | k + 1 => ((v k).1 + (m : ℝ), (v k).2)
  let V (S : ℝ) (k : ℕ) := phaseMixedVariance (u' k) (v' k) (s S k) (s S (k + 1))
  let U (S : ℝ) (k : ℕ) (r : ℝ) :=
    sinePhaseMixedIncrement hN hS r (hs S (Nat.le_succ k)) (u' k) (v' k)
  let W (r : ℝ) (k : ℕ) : P.Sample → ℝ
    | ω => match k with
      | 0 => 0
      | j + 1 => sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ j)) (u j) (v j) ω
  let Z (S r : ℝ) (ω : P.Sample) := phaseUnit ((m : ℝ) *
    (P.phase r (s S 0) ω + r * (Real.exp (β * t n / 4) - Real.exp (β * s S 0 / 4))))
  let M (S r : ℝ) := ∫ ω, Z S r ω ∂P.law
  have hZnorm (S r : ℝ) (ω : P.Sample) : ‖Z S r ω‖ = 1 := norm_phaseUnit _
  have hVnonneg (S : ℝ) (k : ℕ) : 0 ≤ V S k := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hs S (Nat.le_succ k)))
  apply tendsto_zero_of_phase_damping (-t 0) m hm
    (fun S => ∑ k ∈ Finset.range (n + 1), V S k) M
  · intro S hSbig
    have hMin : min (-S) (t 0) = -S := min_eq_left (by linarith)
    have hEarly : V S 0 = 2 * (m : ℝ) ^ 2 * (S - (-t 0)) := by
      simp [V, phaseMixedVariance, s, u', v', hMin]
      ring
    rw [← hEarly]
    exact Finset.single_le_sum (f := V S) (a := 0)
      (fun k _ => hVnonneg S k) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  · intro S _
    apply Eventually.of_forall
    intro r
    simpa [M, measureReal_def] using norm_integral_le_of_norm_le_const
      (ae_of_all P.law (fun ω => (hZnorm S r ω).le))
  · intro S _
    have hZpast (r : ℝ) : @Measurable P.Sample ℂ (noisePast P (s S 0)) _ (Z S r) := by
      have hphase := (hS r).1 (s S 0)
      exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ((hphase.add_const _).const_mul _))))
    have hGrid := tendsto_sinePhaseMixed_grid_gaussian_error hN hS hβ (s S) (hs S) u' v' (n + 1)
      (Z S) hZpast (fun r => ae_of_all P.law fun ω => (hZnorm S r ω).le)
    apply hGrid.congr'
    apply Eventually.of_forall
    intro r
    have hId : (∫ ω, phaseUnit ((m : ℝ) * P.phase r (t n) ω) *
        phaseUnit (∑ k ∈ Finset.range n,
          sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k) ω) ∂P.law) =
        ∫ ω, phasePrefixMark (Z S r) (fun k => U S k r) (n + 1) ω ∂P.law := by
      apply integral_congr_ae
      have hStep (k : ℕ) : ∀ᵐ ω ∂P.law, U S k r ω =
          (m : ℝ) * sinePhaseCenteredIncrement P β r (s S k) (s S (k + 1)) ω + W r k ω := by
        filter_upwards [ae_sinePhaseCenteredIncrement_eq_rotated_sub_original
          (r := r) hN hS (hs S (Nat.le_succ k))] with ω hω
        rw [hω]
        cases k <;> simp only [U, W, s, u', v', sinePhaseMixedIncrement, zero_mul, add_zero] <;> ring
      filter_upwards [ae_all_iff.mpr hStep] with ω hω
      have hLate : (∑ k ∈ Finset.range (n + 1), W r k ω) =
          ∑ k ∈ Finset.range n, sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k) ω := by
        rw [Finset.sum_range_succ']
        simp [W]
      have hSum : (∑ k ∈ Finset.range (n + 1), U S k r ω) =
          (m : ℝ) * sinePhaseCenteredIncrement P β r (s S 0) (t n) ω +
          ∑ k ∈ Finset.range n, sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (u k) (v k) ω := by
        simp_rw [hω, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sinePhaseCenteredIncrement, hLate]
        rfl
      change phaseUnit ((m : ℝ) * P.phase r (t n) ω) * phaseUnit _ =
        Z S r ω * phaseUnit (∑ k ∈ Finset.range (n + 1), U S k r ω)
      rw [hSum]
      simp only [Z, ← phaseUnit_add]
      congr 1
      dsimp [sinePhaseCenteredIncrement]
      ring
    exact congrArg (fun z : ℂ => z - (Real.exp (-(∑ k ∈ Finset.range (n + 1), V S k) / 2) : ℂ) * M S r)
      hId.symm

end ActualPhaseGrid

section DriverLaw

open SineBetaMom

/-- The original and rotated planar increments on the same finite grid. -/
abbrev PhaseGridDriverSpace (n : ℕ) := (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)

def phaseOriginalGrid (P : PhaseModel) (t : ℕ → ℝ) (n : ℕ) (ω : P.Sample)
    (i : Fin n) : ℝ × ℝ :=
  noiseIncrement P (t i) (t (i + 1)) ω

theorem measurable_phaseOriginalGrid {P : PhaseModel} (hN : IsBrownianNoise P)
    (t : ℕ → ℝ) (n : ℕ) : Measurable (phaseOriginalGrid P t n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (hN.1 (t (i + 1))).sub (hN.1 (t i))

noncomputable def phaseRotatedGrid {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (r : ℝ) (ω : P.Sample) (i : Fin n) : ℝ × ℝ :=
  sinePhaseRotatedIncrement hN hS r (ht (Nat.le_succ i.val)) ω

theorem measurable_phaseRotatedGrid {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (r : ℝ) : Measurable (phaseRotatedGrid hN hS t ht n r) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_sinePhaseRotatedIncrement_past hN hS r (ht (Nat.le_succ i.val))).mono
    (noisePast_le_space hN (t (i + 1))) le_rfl

noncomputable def phaseOriginalGridLaw (P : PhaseModel) [IsProbabilityMeasure P.law]
    (t : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (Fin n → ℝ × ℝ) :=
  ProbabilityMeasure.map (⟨P.law, inferInstance⟩ : ProbabilityMeasure P.Sample) (phaseOriginalGrid P t n)

/-- The finite original driver law is the same for any two models satisfying
the checked Brownian-noise contract. -/
theorem phaseOriginalGridLaw_eq {P Q : PhaseModel} [IsProbabilityMeasure P.law]
    [IsProbabilityMeasure Q.law] (hP : IsBrownianNoise P) (hQ : IsBrownianNoise Q)
    (t : ℕ → ℝ) (n : ℕ) : phaseOriginalGridLaw P t n = phaseOriginalGridLaw Q t n := by
  let times (i : Fin (n + 1)) := t i
  let increments (x : Fin (n + 1) → ℝ × ℝ) (i : Fin n) := x i.succ - x i.castSucc
  have hMeas : Measurable increments := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply i.succ).sub (measurable_pi_apply i.castSucc)
  have hObs {R : PhaseModel} (hR : IsBrownianNoise R) :
      Measurable (fun (ω : R.Sample) (i : Fin (n + 1)) => R.noise (times i) ω) :=
    measurable_pi_iff.mpr fun i => hR.1 (times i)
  have h := congrArg (Measure.map increments) (brownianNoise_finiteLaw_eq hP hQ times)
  rw [Measure.map_map hMeas (hObs hP), Measure.map_map hMeas (hObs hQ)] at h
  exact ProbabilityMeasure.toMeasure_injective h

private abbrev EuclideanGrid (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 4)

private noncomputable def gridToEuclidean {n : ℕ} (x : PhaseGridDriverSpace n) : EuclideanGrid n :=
  WithLp.toLp 2 (fun (i, j) => ![(x.1 i).1, (x.1 i).2, (x.2 i).1, (x.2 i).2] j)

private def gridFromEuclidean {n : ℕ} (x : EuclideanGrid n) : PhaseGridDriverSpace n :=
  (fun i => (x (i, 0), x (i, 1)), fun i => (x (i, 2), x (i, 3)))

private theorem continuous_gridToEuclidean (n : ℕ) : Continuous (@gridToEuclidean n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 4 => ℝ)).comp
  apply continuous_pi
  rintro ⟨i, j⟩
  fin_cases j
  · exact ((continuous_apply i).comp continuous_fst).fst
  · exact ((continuous_apply i).comp continuous_fst).snd
  · exact ((continuous_apply i).comp continuous_snd).fst
  · exact ((continuous_apply i).comp continuous_snd).snd

private theorem continuous_gridFromEuclidean (n : ℕ) : Continuous (@gridFromEuclidean n) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · exact (PiLp.continuous_apply 2 _ (i, 0)).prodMk (PiLp.continuous_apply 2 _ (i, 1))
  · exact (PiLp.continuous_apply 2 _ (i, 2)).prodMk (PiLp.continuous_apply 2 _ (i, 3))

private theorem gridFromEuclidean_gridToEuclidean {n : ℕ} (x : PhaseGridDriverSpace n) :
    gridFromEuclidean (gridToEuclidean x) = x := rfl

private def gridOriginalWeight {n : ℕ} (ξ : EuclideanGrid n) (i : ℕ) : ℝ × ℝ :=
  if h : i < n then (ξ (⟨i, h⟩, 0), ξ (⟨i, h⟩, 1)) else 0

private def gridRotatedWeight {n : ℕ} (ξ : EuclideanGrid n) (i : ℕ) : ℝ × ℝ :=
  if h : i < n then (ξ (⟨i, h⟩, 2), ξ (⟨i, h⟩, 3)) else 0

private theorem inner_gridToEuclidean {n : ℕ} (ξ : EuclideanGrid n) (x : PhaseGridDriverSpace n) :
    ⟪gridToEuclidean x, ξ⟫ = ∑ i : Fin n, (
      (gridOriginalWeight ξ (i : ℕ)).1 * (x.1 i).1 + (gridOriginalWeight ξ (i : ℕ)).2 * (x.1 i).2 +
      (gridRotatedWeight ξ (i : ℕ)).1 * (x.2 i).1 + (gridRotatedWeight ξ (i : ℕ)).2 * (x.2 i).2) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [gridToEuclidean, PiLp.toLp_apply, Fin.sum_univ_four, gridOriginalWeight, gridRotatedWeight, i.isLt]

private theorem inner_gridToEuclidean_sum {n : ℕ} (ξ : EuclideanGrid n) (a b : ℕ → ℝ × ℝ) :
    ⟪gridToEuclidean (fun i : Fin n => a i, fun i : Fin n => b i), ξ⟫ = ∑ i ∈ Finset.range n, (
      (gridOriginalWeight ξ i).1 * (a i).1 + (gridOriginalWeight ξ i).2 * (a i).2 +
      (gridRotatedWeight ξ i).1 * (b i).1 + (gridRotatedWeight ξ i).2 * (b i).2) := by
  rw [inner_gridToEuclidean, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [dite_eq_left (Finset.mem_range.mp hi)]

private theorem phaseDriverCharacter_eq_phaseUnit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u x : E) : phaseDriverCharacter u x = phaseUnit ⟪x, u⟫ := by
  simp only [phaseDriverCharacter, phaseUnit, mul_comm]

private theorem charFun_euclidean_independent_original_grids {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) (ξ : EuclideanGrid n) :
    charFun (ProbabilityMeasure.map ((phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n))
      gridToEuclidean) ξ = (Real.exp (-(∑ k ∈ Finset.range n,
      phaseMixedVariance (gridOriginalWeight ξ k) (gridRotatedWeight ξ k) (t k) (t (k + 1))) / 2) : ℂ) := by
  let f := phaseOriginalGrid P t n
  let G (z : P.Sample × P.Sample) := gridToEuclidean (f z.1, f z.2)
  have hf : Measurable f := measurable_phaseOriginalGrid hN t n
  have hm : Measurable (@gridToEuclidean n) := (continuous_gridToEuclidean n).measurable
  have hG : Measurable G := hm.comp (hf.prodMap hf)
  change (∫ z, phaseDriverCharacter ξ z ∂(ProbabilityMeasure.map
    ((phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n)) gridToEuclidean).toMeasure) = _
  have hLaw : (phaseOriginalGridLaw P t n).toMeasure = P.law.map f := rfl
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, hLaw]
  rw [Measure.map_prod_map _ _ hf hf, Measure.map_map hm (hf.prodMap hf)]
  change (∫ z, phaseDriverCharacter ξ z ∂(P.law.prod P.law).map G) = _
  rw [integral_map hG.aemeasurable (continuous_phaseDriverCharacter ξ).aestronglyMeasurable]
  have hTest (z : P.Sample × P.Sample) : phaseDriverCharacter ξ (G z) = phaseUnit
      (brownianGridLinearForm P t (gridOriginalWeight ξ) n z.1 +
        brownianGridLinearForm P t (gridRotatedWeight ξ) n z.2) := by
    rw [phaseDriverCharacter_eq_phaseUnit]
    congr 1
    change ⟪gridToEuclidean (fun i : Fin n => noiseIncrement P (t i) (t (i + 1)) z.1,
      fun i : Fin n => noiseIncrement P (t i) (t (i + 1)) z.2), ξ⟫ = _
    apply (inner_gridToEuclidean_sum ξ (fun k => noiseIncrement P (t k) (t (k + 1)) z.1)
      (fun k => noiseIncrement P (t k) (t (k + 1)) z.2)).trans
    unfold brownianGridLinearForm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hTest]
  rw [integral_phaseUnit_brownianGridLinearForm_two_copies_eq hN t ht]
  have hVariance (k : ℕ) : (t (k + 1) - t k) * ((gridOriginalWeight ξ k).1 ^ 2 +
      (gridOriginalWeight ξ k).2 ^ 2 + (gridRotatedWeight ξ k).1 ^ 2 + (gridRotatedWeight ξ k).2 ^ 2) =
      phaseMixedVariance (gridOriginalWeight ξ k) (gridRotatedWeight ξ k) (t k) (t (k + 1)) := by
    unfold phaseMixedVariance
    ring
  simp_rw [hVariance]

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- On a fixed finite grid, the native original and rotated driver arrays
converge to two independent original arrays. The terminal-time anchor modulo
`2π` converges to an independent Haar phase. -/
theorem tendsto_phase_driver_grid_haar_prod {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) :
    Tendsto (fun r => ProbabilityMeasure.map (⟨P.law, inferInstance⟩ : ProbabilityMeasure P.Sample)
      (fun ω => ((P.phase r (t n) ω : AddCircle (2 * Real.pi)),
        (phaseOriginalGrid P t n ω, phaseRotatedGrid hN hS t ht n r ω)))) atTop
      (𝓝 ((phaseHaarProbability (T := 2 * Real.pi)).prod
        ((phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n)))) := by
  let ρ : ProbabilityMeasure P.Sample := ⟨P.law, inferInstance⟩
  let A (r : ℝ) := P.phase r (t n)
  let Y (r : ℝ) (ω : P.Sample) : PhaseGridDriverSpace n :=
    (phaseOriginalGrid P t n ω, phaseRotatedGrid hN hS t ht n r ω)
  let X (r : ℝ) (ω : P.Sample) := gridToEuclidean (Y r ω)
  let ν := (phaseOriginalGridLaw P t n).prod (phaseOriginalGridLaw P t n)
  let νE := ProbabilityMeasure.map ν gridToEuclidean
  have hA (r : ℝ) : Measurable (A r) := ((hS r).1 (t n)).mono (noisePast_le_space hN _) le_rfl
  have hY (r : ℝ) : Measurable (Y r) :=
    (measurable_phaseOriginalGrid hN t n).prodMk (measurable_phaseRotatedGrid hN hS t ht n r)
  have hX (r : ℝ) : Measurable (X r) := (continuous_gridToEuclidean n).measurable.comp (hY r)
  have hMixed (m : ℤ) (ξ : EuclideanGrid n) :
      Tendsto (fun r => ∫ ω, phaseUnit ((m : ℝ) * A r ω) * phaseDriverCharacter ξ (X r ω) ∂P.law)
        atTop (𝓝 (if m = 0 then charFun νE ξ else 0)) := by
    have hTest (r : ℝ) (ω : P.Sample) : phaseDriverCharacter ξ (X r ω) = phaseUnit (∑ k ∈ Finset.range n,
        sinePhaseMixedIncrement hN hS r (ht (Nat.le_succ k)) (gridOriginalWeight ξ k) (gridRotatedWeight ξ k) ω) := by
      rw [phaseDriverCharacter_eq_phaseUnit]
      congr 1
      change ⟪gridToEuclidean (fun i : Fin n => noiseIncrement P (t i) (t (i + 1)) ω,
        fun i : Fin n => sinePhaseRotatedIncrement hN hS r (ht (Nat.le_succ i.val)) ω), ξ⟫ = _
      exact inner_gridToEuclidean_sum ξ (fun k => noiseIncrement P (t k) (t (k + 1)) ω)
        (fun k => sinePhaseRotatedIncrement hN hS r (ht (Nat.le_succ k)) ω)
    simp_rw [hTest]
    by_cases hm : m = 0
    · subst m
      have hv := charFun_euclidean_independent_original_grids hN t ht n ξ
      change charFun νE ξ = _ at hv
      rw [ite_eq_left rfl, hv]
      simpa [phaseUnit, A] using tendsto_integral_sinePhaseMixed_grid hN hS hβ t ht
        (gridOriginalWeight ξ) (gridRotatedWeight ξ) n
    · rw [ite_eq_right hm]
      exact tendsto_integral_sinePhaseAnchor_mixed_grid_zero hN hS hβ t ht
        (gridOriginalWeight ξ) (gridRotatedWeight ξ) n m hm
  have hWeak := tendsto_phase_driver_haar_prod_of_real_mixed_modes (ρ := fun _ => ρ) A X
    (fun r => (hA r).aemeasurable) (fun r => (hX r).aemeasurable) νE
    (by simpa only [ρ, ProbabilityMeasure.coe_mk, phaseUnit] using hMixed)
  let f : AddCircle (2 * Real.pi) × EuclideanGrid n → AddCircle (2 * Real.pi) × PhaseGridDriverSpace n :=
    Prod.map id gridFromEuclidean
  have hf : Continuous f := continuous_id.prodMap (continuous_gridFromEuclidean n)
  have hBack (z : PhaseGridDriverSpace n) : gridFromEuclidean (gridToEuclidean z) = z :=
    gridFromEuclidean_gridToEuclidean z
  have hν : ProbabilityMeasure.map νE gridFromEuclidean = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [νE, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_gridFromEuclidean n).measurable (continuous_gridToEuclidean n).measurable,
      show gridFromEuclidean ∘ gridToEuclidean = @id (PhaseGridDriverSpace n) from funext hBack, Measure.map_id]
  have hLimit : ProbabilityMeasure.map ((phaseHaarProbability (T := 2 * Real.pi)).prod νE) f =
      (phaseHaarProbability (T := 2 * Real.pi)).prod ν := by
    change ProbabilityMeasure.map ((phaseHaarProbability (T := 2 * Real.pi)).prod νE)
      (Prod.map id gridFromEuclidean) = _
    rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (continuous_gridFromEuclidean n).measurable, hν]
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hMaps (r : ℝ) : ProbabilityMeasure.map (ProbabilityMeasure.map ρ
      (fun ω => ((A r ω : AddCircle (2 * Real.pi)), X r ω))) f =
        ProbabilityMeasure.map ρ (fun ω => ((A r ω : AddCircle (2 * Real.pi)), Y r ω)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hJoint : Measurable (fun ω => ((A r ω : AddCircle (2 * Real.pi)), X r ω)) :=
      (AddCircle.measurable_mk'.comp (hA r)).prodMk (hX r)
    apply (Measure.map_map hf.measurable hJoint).trans
    congr 1
  have h := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hWeak
  simpa only [Function.comp_def, hMaps, hLimit, A, Y, ρ, ν] using h

end DriverLaw

end SineBetaTailTriviality

end
