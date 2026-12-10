module

public import SineBetaMom.BrownianPredictableTiltStep
import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace SineBetaMom

/-- The product of the normalized exponential tilt factors on the first
`n` intervals of a deterministic Brownian mesh. -/
noncomputable def brownianPredictableTiltDensity (P : PhaseModel) (t : ℕ → ℝ)
    (θ : ℕ → P.Sample → ℝ × ℝ) (n : ℕ) (ω : P.Sample) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, gaussianPlanarTilt (Real.toNNReal (t (i+1) - t i))
    (θ i ω) (noiseIncrement P (t i) (t (i+1)) ω)

theorem measurable_brownianPredictableTiltDensity_past {P : PhaseModel} {t : ℕ → ℝ}
    (ht : Monotone t) {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i)) (n : ℕ) :
    @Measurable P.Sample ℝ≥0∞ (noisePast P (t n)) _ (brownianPredictableTiltDensity P t θ n) := by
  let _ : MeasurableSpace P.Sample := noisePast P (t n)
  unfold brownianPredictableTiltDensity
  apply Finset.measurable_prod
  intro i hi
  have hiN : i+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  apply measurable_gaussianPlanarTilt
  · exact (hθ i).mono (monotone_noisePast P (ht (Nat.le_of_lt (Finset.mem_range.mp hi)))) le_rfl
  · exact measurable_noiseIncrement_past P (ht (Nat.le_succ i)) (ht hiN)

/-- Recenter each increment by its new conditional mean under the tilt. -/
noncomputable def predictablyRecenteredNoiseOnMesh (P : PhaseModel) (t : ℕ → ℝ)
    (θ : ℕ → P.Sample → ℝ × ℝ) (n : ℕ) (ω : P.Sample) (i : Fin n) : ℝ × ℝ :=
  gaussianRecenter (Real.toNNReal (t (i.val+1)-t i.val)) (θ i.val ω)
    (noiseIncrement P (t i.val) (t (i.val+1)) ω)

private theorem measurePreserving_fin_snoc_tilt {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin (n+1) → Measure E) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (Fin n → E) × E => Fin.snoc p.1 p.2)
      ((Measure.pi fun i : Fin n => ν i.castSucc).prod (ν (Fin.last n))) (Measure.pi ν) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n)
  have h := measurePreserving_piFinSuccAbove ν (Fin.last n)
  simp only [Fin.succAbove_last] at h
  have h' := (MeasurePreserving.symm e h).comp (Measure.measurePreserving_swap
    (μ := Measure.pi fun i : Fin n => ν i.castSucc) (ν := ν (Fin.last n)))
  convert h' using 1
  funext p i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Under the product exponential tilt the recentered increments on each
finite deterministic mesh have the independent centered Gaussian product law. -/
theorem measurePreserving_predictablyRecenteredNoiseOnMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {t : ℕ → ℝ} (ht : Monotone t) {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i)) :
    ∀ n, MeasurePreserving (predictablyRecenteredNoiseOnMesh P t θ n)
      (P.law.withDensity (brownianPredictableTiltDensity P t θ n))
      (Measure.pi fun i : Fin n =>
        (gaussianReal 0 (Real.toNNReal (t (i.val+1)-t i.val))).prod
          (gaussianReal 0 (Real.toNNReal (t (i.val+1)-t i.val)))) := by
  let G (i : ℕ) := (gaussianReal 0 (Real.toNNReal (t (i+1)-t i))).prod
    (gaussianReal 0 (Real.toNNReal (t (i+1)-t i)))
  intro n
  change MeasurePreserving (predictablyRecenteredNoiseOnMesh P t θ n)
    (P.law.withDensity (brownianPredictableTiltDensity P t θ n))
    (Measure.pi fun i : Fin n => G i.val)
  induction n with
  | zero =>
    have hEmpty : predictablyRecenteredNoiseOnMesh P t θ 0 = fun _ => (0 : Fin 0 → ℝ × ℝ) := by
      funext ω i
      exact Fin.elim0 i
    have hDensity : brownianPredictableTiltDensity P t θ 0 = 1 := by
      funext ω
      simp [brownianPredictableTiltDensity]
    rw [hEmpty, hDensity, withDensity_one]
    refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Measure.pi_of_empty _ (0 : Fin 0 → ℝ × ℝ)]
  | succ n ih =>
    let X := predictablyRecenteredNoiseOnMesh P t θ n
    let W := brownianPredictableTiltDensity P t θ n
    let Z := noiseIncrement P (t n) (t (n+1))
    let v := Real.toNNReal (t (n+1) - t n)
    let Y (ω : P.Sample) := gaussianRecenter v (θ n ω) (Z ω)
    have hPast : @Measurable P.Sample (Fin n → ℝ × ℝ) (noisePast P (t n)) _ X := by
      apply @Measurable.of_eval P.Sample (Fin n) (fun _ => ℝ × ℝ) (noisePast P (t n)) _ X
      intro i
      have hLe : t i.val ≤ t n := ht (Nat.le_of_lt i.isLt)
      exact @measurable_gaussianRecenter P.Sample (noisePast P (t n)) _
        (θ i.val) (noiseIncrement P (t i.val) (t (i.val+1)))
        ((hθ i.val).mono (monotone_noisePast P hLe) le_rfl)
        (measurable_noiseIncrement_past P (ht (Nat.le_succ i.val))
          (ht (Nat.succ_le_of_lt i.isLt)))
    have hDensity : brownianPredictableTiltDensity P t θ (n+1) =
        fun ω => W ω * gaussianPlanarTilt v (θ n ω) (Z ω) := by
      funext ω
      unfold brownianPredictableTiltDensity
      rw [Finset.prod_range_succ]
      rfl
    have hPair : MeasurePreserving (fun ω => (X ω, Y ω))
        (P.law.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ n ω) (Z ω)))
        (((P.law.withDensity W).map X).prod (G n)) :=
      measurePreserving_noiseIncrement_predictableTilt_pair hP (ht (Nat.le_succ n))
        hPast (hθ n) (measurable_brownianPredictableTiltDensity_past ht hθ n)
    have hI : (P.law.withDensity W).map X = Measure.pi fun i : Fin n => G i.val := ih.map_eq
    rw [← hDensity, hI] at hPair
    have hJoin := (measurePreserving_fin_snoc_tilt (fun i : Fin (n+1) => G i.val)).comp hPair
    convert hJoin using 1
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [predictablyRecenteredNoiseOnMesh, Function.comp_apply, Y, v, Z]
    · simp [predictablyRecenteredNoiseOnMesh, Function.comp_apply, X]

/-- Each finite product tilt is a probability measure, even for unbounded
predictable coefficients. -/
theorem isProbabilityMeasure_brownianPredictableTilt
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {t : ℕ → ℝ} (ht : Monotone t) {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i)) (n : ℕ) :
    IsProbabilityMeasure (P.law.withDensity (brownianPredictableTiltDensity P t θ n)) := by
  have h := measurePreserving_predictablyRecenteredNoiseOnMesh hP ht hθ n
  have hUniv := congrArg (fun ρ : Measure (Fin n → ℝ × ℝ) => ρ univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ] at hUniv
  exact ⟨hUniv.trans (measure_univ)⟩

theorem lintegral_brownianPredictableTiltDensity_eq_one
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {t : ℕ → ℝ} (ht : Monotone t) {θ : ℕ → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i)) (n : ℕ) :
    ∫⁻ ω, brownianPredictableTiltDensity P t θ n ω ∂P.law = 1 := by
  let : IsProbabilityMeasure (P.law.withDensity (brownianPredictableTiltDensity P t θ n)) :=
    isProbabilityMeasure_brownianPredictableTilt hP ht hθ n
  have h := withDensity_apply (μ := P.law) (brownianPredictableTiltDensity P t θ n) MeasurableSet.univ
  rw [measure_univ, Measure.restrict_univ] at h
  exact h.symm

/-- A literal finite-grid version of the normalized discrete tilt and
the independent recentered Gaussian product law. -/
theorem brownianPredictableTilt_finiteMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {n : ℕ} {t : Fin (n+1) → ℝ} (ht : Monotone t) {θ : Fin n → P.Sample → ℝ × ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i.castSucc)) _ (θ i)) :
    let v (i : Fin n) := Real.toNNReal (t i.succ - t i.castSucc)
    let Z (i : Fin n) := noiseIncrement P (t i.castSucc) (t i.succ)
    let D (ω : P.Sample) := ∏ i : Fin n, gaussianPlanarTilt (v i) (θ i ω) (Z i ω)
    IsProbabilityMeasure (P.law.withDensity D) ∧
      MeasurePreserving (fun ω i => gaussianRecenter (v i) (θ i ω) (Z i ω))
        (P.law.withDensity D)
        (Measure.pi fun i : Fin n => (gaussianReal 0 (v i)).prod (gaussianReal 0 (v i))) := by
  intro v Z D
  let u (k : ℕ) := t ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  let Θ (k : ℕ) (ω : P.Sample) := if h : k < n then θ ⟨k,h⟩ ω else (0,0)
  have hu : Monotone u := fun _ _ hij => ht (min_le_min_right n hij)
  have huCast (i : Fin n) : u i.val = t i.castSucc := by
    unfold u
    congr 1
    exact Fin.ext (min_eq_left i.isLt.le)
  have huSucc (i : Fin n) : u (i.val+1) = t i.succ := by
    unfold u
    congr 1
    exact Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt))
  have hΘ (i : ℕ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P (u i)) _ (Θ i) := by
    by_cases hi : i < n
    · have hTime : u i = t (⟨i,hi⟩ : Fin n).castSucc := huCast ⟨i,hi⟩
      rw [hTime]
      simpa only [Θ, dite_eq_left hi] using hθ ⟨i,hi⟩
    · simpa only [Θ, dite_eq_right hi] using
        (show @Measurable P.Sample (ℝ × ℝ) (noisePast P (u i)) _ (fun _ => (0,0)) from measurable_const)
  have hD : brownianPredictableTiltDensity P u Θ n = D := by
    funext ω
    unfold brownianPredictableTiltDensity
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Θ, dite_eq_left i.isLt, huCast, huSucc, v, Z]
  have hLaw := measurePreserving_predictablyRecenteredNoiseOnMesh hP hu hΘ n
  have hProb := isProbabilityMeasure_brownianPredictableTilt hP hu hΘ n
  rw [hD] at hLaw hProb
  refine ⟨hProb, ?_⟩
  have hOut : predictablyRecenteredNoiseOnMesh P u Θ n =
      fun ω i => gaussianRecenter (v i) (θ i ω) (Z i ω) := by
    funext ω i
    simp only [predictablyRecenteredNoiseOnMesh, Θ, dite_eq_left i.isLt, huCast, huSucc, v, Z]
  rw [hOut] at hLaw
  convert hLaw using 1
  congr 1
  funext i
  rw [huCast, huSucc]

end SineBetaMom

end
