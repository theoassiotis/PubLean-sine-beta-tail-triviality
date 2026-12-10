module

public import SineBetaMom.PhaseNoiseMoments
public import SineBetaMom.BrownianCylinderLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory ProbabilityTheory
open Filter

namespace SineBetaMom

/-- The two Gaussian coordinates of one increment contribute their
variances independently, with the coefficients evaluated in the raw past. -/
theorem adapted_noiseIncrement_sq {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) {F H : P.Sample → ℝ}
    (hF : @Measurable P.Sample ℝ (noisePast P a) inferInstance F)
    (hH : @Measurable P.Sample ℝ (noisePast P a) inferInstance H)
    (hFL2 : MemLp F 2 P.law) (hHL2 : MemLp H 2 P.law) :
    MemLp (fun ω => F ω * (noiseIncrement P a b ω).1 + H ω * (noiseIncrement P a b ω).2) 2 P.law ∧
      (∫ ω, (F ω * (noiseIncrement P a b ω).1 + H ω * (noiseIncrement P a b ω).2)^2 ∂P.law) =
        (b-a) * (∫ ω, F ω^2 + H ω^2 ∂P.law) := by
  let I := noiseIncrement P a b
  let X : P.Sample → ℝ := Prod.fst ∘ I
  let Y : P.Sample → ℝ := Prod.snd ∘ I
  let Z (ω : P.Sample) := F ω * X ω + H ω * Y ω
  have hI : Measurable I := (hNoise.1 b).sub (hNoise.1 a)
  obtain ⟨hLawX, hLawY⟩ := noiseIncrement_coordinate_hasLaw hNoise hab
  have hLX : MemLp X 2 P.law := hLawX.memLp (memLp_id_gaussianReal 2)
  have hLY : MemLp Y 2 P.law := hLawY.memLp (memLp_id_gaussianReal 2)
  have hIntX : (∫ ω, X ω^2 ∂P.law) = b-a := by
    rw [← variance_of_integral_eq_zero hLawX.aemeasurable
      (hLawX.integral_eq.trans integral_id_gaussianReal), hLawX.variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  have hIntY : (∫ ω, Y ω^2 ∂P.law) = b-a := by
    rw [← variance_of_integral_eq_zero hLawY.aemeasurable
      (hLawY.integral_eq.trans integral_id_gaussianReal), hLawY.variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  have hCross : (∫ ω, X ω * Y ω ∂P.law) = 0 := by
    have hCrossMeas : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := measurable_fst.mul measurable_snd
    have h := (noiseIncrement_hasLaw hNoise hab).integral_comp hCrossMeas.aestronglyMeasurable
    change (∫ ω, X ω * Y ω ∂P.law) = _ at h
    rw [h]
    have hProd := integral_prod_mul (μ := gaussianReal 0 (Real.toNNReal (b-a)))
      (ν := gaussianReal 0 (Real.toNNReal (b-a))) (fun x : ℝ => x) (fun x : ℝ => x)
    rw [hProd, integral_id_gaussianReal, mul_zero]
  have hWeighted (f : P.Sample → ℝ) (g : ℝ × ℝ → ℝ)
      (hf : @Measurable P.Sample ℝ (noisePast P a) inferInstance f) (hg : Measurable g)
      (hfInt : Integrable f P.law) (hgInt : Integrable (g ∘ I) P.law) :
      Integrable (fun ω => f ω * g (I ω)) P.law ∧
        (∫ ω, f ω * g (I ω) ∂P.law) = (∫ ω, f ω ∂P.law) * ∫ ω, g (I ω) ∂P.law := by
    have hIndep := (indepFun_noiseIncrement_of_adapted hNoise hab hf).comp measurable_id hg
    exact ⟨hIndep.integrable_mul hfInt hgInt,
      hIndep.integral_fun_mul_eq_mul_integral hfInt.aestronglyMeasurable hgInt.aestronglyMeasurable⟩
  have h1 := hWeighted (fun ω => F ω^2) (fun z => z.1^2) (hF.pow_const 2)
    (measurable_fst.pow_const 2) hFL2.integrable_sq hLX.integrable_sq
  have h2 := hWeighted (fun ω => H ω^2) (fun z => z.2^2) (hH.pow_const 2)
    (measurable_snd.pow_const 2) hHL2.integrable_sq hLY.integrable_sq
  have h3 := hWeighted (fun ω => F ω * H ω) (fun z => z.1 * z.2) (hF.mul hH)
    (measurable_fst.mul measurable_snd) (hFL2.integrable_mul hHL2) (hLX.integrable_mul hLY)
  have hMeasZ : Measurable Z :=
    ((hF.mono (noisePast_le_space hNoise a) le_rfl).mul hI.fst).add
      ((hH.mono (noisePast_le_space hNoise a) le_rfl).mul hI.snd)
  have hSq : (fun ω => Z ω^2) =
      fun ω => F ω^2 * X ω^2 + H ω^2 * Y ω^2 + 2 * ((F ω * H ω) * (X ω * Y ω)) := by
    funext ω
    dsimp only [Z]
    ring
  change MemLp Z 2 P.law ∧ (∫ ω, Z ω^2 ∂P.law) = _
  refine ⟨(memLp_two_iff_integrable_sq hMeasZ.aestronglyMeasurable).mpr ?_, ?_⟩
  · rw [hSq]
    exact (h1.1.add h2.1).add (h3.1.const_mul 2)
  · let U (ω : P.Sample) := F ω^2 * (I ω).1^2
    let V (ω : P.Sample) := H ω^2 * (I ω).2^2
    let W (ω : P.Sample) := (F ω * H ω) * ((I ω).1 * (I ω).2)
    have hU : Integrable U P.law := h1.1
    have hV : Integrable V P.law := h2.1
    have hW : Integrable W P.law := h3.1
    rw [hSq]
    change (∫ ω, (U + V) ω + 2 * W ω ∂P.law) = _
    rw [integral_add (hU.add hV) (hW.const_mul 2),
      show (∫ ω, (U + V) ω ∂P.law) = _ from integral_add hU hV,
      integral_const_mul, show (∫ ω, U ω ∂P.law) = _ from h1.2,
      show (∫ ω, V ω ∂P.law) = _ from h2.2, show (∫ ω, W ω ∂P.law) = _ from h3.2]
    change (∫ ω, F ω^2 ∂P.law) * (∫ ω, X ω^2 ∂P.law) +
      (∫ ω, H ω^2 ∂P.law) * (∫ ω, Y ω^2 ∂P.law) +
      2 * ((∫ ω, F ω * H ω ∂P.law) * (∫ ω, X ω * Y ω ∂P.law)) = _
    rw [hIntX, hIntY, hCross, integral_add hFL2.integrable_sq hHL2.integrable_sq]
    ring

/-- The finite Itô isometry for any nondecreasing deterministic time
partition with two real adapted coefficients at each left endpoint. -/
theorem integral_adaptedNoiseSum_sq {P : PhaseModel} (hNoise : IsBrownianNoise P)
    (τ : ℕ → ℝ) (hτ : Monotone τ) (n : ℕ) (F H : ℕ → P.Sample → ℝ)
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) inferInstance (F j))
    (hH : ∀ j, @Measurable P.Sample ℝ (noisePast P (τ j)) inferInstance (H j))
    (hFL2 : ∀ j, MemLp (F j) 2 P.law) (hHL2 : ∀ j, MemLp (H j) 2 P.law) :
    (∫ ω, (∑ j ∈ Finset.range n,
      (F j ω * (noiseIncrement P (τ j) (τ (j+1)) ω).1 +
        H j ω * (noiseIncrement P (τ j) (τ (j+1)) ω).2))^2 ∂P.law) =
      ∑ j ∈ Finset.range n, (τ (j+1)-τ j) * (∫ ω, F j ω^2 + H j ω^2 ∂P.law) := by
  classical
  let D (j : ℕ) (ω : P.Sample) := F j ω * (noiseIncrement P (τ j) (τ (j+1)) ω).1 +
    H j ω * (noiseIncrement P (τ j) (τ (j+1)) ω).2
  have hStep (j : ℕ) := adapted_noiseIncrement_sq hNoise (hτ (Nat.le_succ j))
    (hF j) (hH j) (hFL2 j) (hHL2 j)
  have hL2 (j : ℕ) : MemLp (D j) 2 P.law := (hStep j).1
  have hPastMono : Monotone (noisePast P) := by
    intro a b hab
    unfold noisePast
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => iSup_le fun hta => ?_
    exact (measurable_noiseIncrement_past P hst (hta.trans hab)).comap_le
  have hOffDiag {i j : ℕ} (hij : i < j) : (∫ ω, D i ω * D j ω ∂P.law) = 0 := by
    have hDi : @Measurable _ _ (noisePast P (τ j)) _ (D i) := by
      have hInc := measurable_noiseIncrement_past P (hτ (Nat.le_succ i)) (hτ hij)
      have hFi := (hF i).mono (hPastMono (hτ hij.le)) le_rfl
      have hHi := (hH i).mono (hPastMono (hτ hij.le)) le_rfl
      exact (hFi.mul hInc.fst).add (hHi.mul hInc.snd)
    have hLeft := (adapted_mul_noiseIncrement hNoise (hτ (Nat.le_succ j))
      (hDi.mul (hF j)) ((hL2 i).integrable_mul (hFL2 j))).1
    have hRight := (adapted_mul_noiseIncrement hNoise (hτ (Nat.le_succ j))
      (hDi.mul (hH j)) ((hL2 i).integrable_mul (hHL2 j))).2
    have hEq (ω : P.Sample) : D i ω * D j ω =
        (D i ω * F j ω) * (noiseIncrement P (τ j) (τ (j+1)) ω).1 +
          (D i ω * H j ω) * (noiseIncrement P (τ j) (τ (j+1)) ω).2 := by
      dsimp only [D]
      ring
    simp_rw [hEq]
    change (∫ ω,
      (D i * F j) ω * (noiseIncrement P (τ j) (τ (j+1)) ω).1 +
        (D i * H j) ω * (noiseIncrement P (τ j) (τ (j+1)) ω).2 ∂P.law) = 0
    rw [integral_add hLeft.1 hRight.1, hLeft.2, hRight.2, add_zero]
  have hEntry (i j : ℕ) : (∫ ω, (D i * D j) ω ∂P.law) =
      if i = j then (τ (i+1)-τ i) * (∫ ω, F i ω^2 + H i ω^2 ∂P.law) else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne]
      exact hOffDiag hij
    · rw [ite_eq_left rfl]
      change (∫ ω, D i ω * D i ω ∂P.law) = _
      calc
        (∫ ω, D i ω * D i ω ∂P.law) = ∫ ω, D i ω^2 ∂P.law :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ => (pow_two _).symm)
        _ = _ := (hStep i).2
    · rw [ite_eq_right hji.ne', mul_comm (D i) (D j)]
      exact hOffDiag hji
  let V (i : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n, (D i * D j) ω
  have hV (i : ℕ) : Integrable (V i) P.law :=
    integrable_finsetSum _ fun j _ => (hL2 i).integrable_mul (hL2 j)
  have hSquare (ω : P.Sample) : (∑ i ∈ Finset.range n, D i ω)^2 =
      ∑ i ∈ Finset.range n, V i ω := by
    rw [pow_two, Finset.sum_mul_sum]
    rfl
  change (∫ ω, (∑ i ∈ Finset.range n, D i ω)^2 ∂P.law) = _
  simp_rw [hSquare]
  rw [integral_finsetSum _ (fun i _ => hV i)]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ ω, ∑ j ∈ Finset.range n, (D i * D j) ω ∂P.law) = _
  rw [integral_finsetSum _ (fun j _ => (hL2 i).integrable_mul (hL2 j))]
  simp_rw [hEntry]
  simp [hi]

/-- The exact phase left sums have variance at most four times the elapsed
time, uniformly in the mesh and spectral parameter. -/
theorem integral_phaseNoiseSum_sq_le {P : PhaseModel} {β δ spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    (∫ ω, (phaseNoiseSum P spectral a b n ω)^2 ∂P.law) ≤ 4*(b-a) := by
  let τ (j : ℕ) := a + (j : ℝ) * ((b-a) / (n : ℝ))
  let F (j : ℕ) (ω : P.Sample) := Real.cos (P.phase spectral (τ j) ω) - 1
  let H (j : ℕ) (ω : P.Sample) := Real.sin (P.phase spectral (τ j) ω)
  have hStep : 0 ≤ (b-a)/(n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hτ : Monotone τ := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hStep)
  have hF (j : ℕ) : @Measurable _ _ (noisePast P (τ j)) _ (F j) :=
    (Real.continuous_cos.measurable.comp ((hSDE spectral).1 (τ j))).sub_const _
  have hH (j : ℕ) : @Measurable _ _ (noisePast P (τ j)) _ (H j) :=
    Real.continuous_sin.measurable.comp ((hSDE spectral).1 (τ j))
  have hFL2 (j : ℕ) : MemLp (F j) 2 P.law := by
    apply MemLp.of_bound (((hF j).mono (noisePast_le_space hNoise (τ j)) le_rfl).aestronglyMeasurable) 2
    exact Eventually.of_forall fun ω => (abs_sub _ _).trans (by
      rw [abs_one]
      linarith [Real.abs_cos_le_one (P.phase spectral (τ j) ω)])
  have hHL2 (j : ℕ) : MemLp (H j) 2 P.law :=
    MemLp.of_bound (((hH j).mono (noisePast_le_space hNoise (τ j)) le_rfl).aestronglyMeasurable) 1
      (Eventually.of_forall fun _ => Real.abs_sin_le_one _)
  have hIso := integral_adaptedNoiseSum_sq hNoise τ hτ n F H hF hH hFL2 hHL2
  change (∫ ω, (phaseNoiseSum P spectral a b n ω)^2 ∂P.law) = _ at hIso
  rw [hIso]
  have hPoint (j : ℕ) (ω : P.Sample) : F j ω^2 + H j ω^2 ≤ 4 := by
    dsimp [F, H]
    nlinarith [Real.sin_sq_add_cos_sq (P.phase spectral (τ j) ω),
      Real.neg_one_le_cos (P.phase spectral (τ j) ω)]
  have hMean (j : ℕ) : (∫ ω, F j ω^2 + H j ω^2 ∂P.law) ≤ 4 := by
    calc
      _ ≤ ∫ _ω : P.Sample, (4 : ℝ) ∂P.law :=
        integral_mono ((hFL2 j).integrable_sq.add (hHL2 j).integrable_sq) (integrable_const _)
          (hPoint j)
      _ = 4 := by simp
  calc
    _ ≤ ∑ j ∈ Finset.range n, (τ (j+1)-τ j)*4 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hMean j) (sub_nonneg.mpr (hτ (Nat.le_succ j)))
    _ = 4*(τ n-τ 0) := by rw [← Finset.sum_mul, Finset.sum_range_sub]; ring
    _ ≤ 4*(b-a) := by
      have hStart : τ 0 = a := by simp [τ]
      have hEnd : τ n ≤ b := by
        rcases n.eq_zero_or_pos with rfl | hn
        · simpa [τ] using hab
        · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          dsimp [τ]
          field_simp [hnR]
          ring_nf
          rfl
      rw [hStart]
      gcongr

end SineBetaMom

end
