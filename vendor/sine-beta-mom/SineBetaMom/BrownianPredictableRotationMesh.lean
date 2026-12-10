module

public import SineBetaMom.BrownianPredictableRotation
public import SineBetaMom.BrownianCylinderLaw
import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Orthogonally rotating the next Brownian increment by raw-past
coefficients preserves its exact law jointly with every measurable
observation of the same past. -/
theorem measurePreserving_noiseIncrement_predictableRotation_pair
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) (reflected : Bool)
    {A : Type*} [MeasurableSpace A] {X : P.Sample → A} {c s : P.Sample → ℝ}
    (hX : @Measurable P.Sample A (noisePast P a) _ X)
    (hc : @Measurable P.Sample ℝ (noisePast P a) _ c)
    (hs : @Measurable P.Sample ℝ (noisePast P a) _ s)
    (hUnit : ∀ᵐ ω ∂P.law, c ω ^ 2 + s ω ^ 2 = 1) :
    MeasurePreserving (fun ω => (X ω, brownianPlanarOrthogonal reflected (c ω) (s ω)
      (noiseIncrement P a b ω))) P.law ((P.law.map X).prod
      ((gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a))))) := by
  obtain ⟨hLaw, hIndep⟩ := hP.2.2 a b hab
  have hZ : Measurable (noiseIncrement P a b) := (hP.1 b).sub (hP.1 a)
  have hXm := hX.mono (noisePast_le_space hP a) le_rfl
  have hcm := hc.mono (noisePast_le_space hP a) le_rfl
  have hsm := hs.mono (noisePast_le_space hP a) le_rfl
  have hInd : IndepFun (fun ω => (X ω, (c ω,s ω))) (noiseIncrement P a b) P.law := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hIndep (hX.prodMk (hc.prodMk hs)).comap_le
  exact ⟨hXm.prodMk (measurable_brownianPlanarOrthogonal reflected hcm hsm hZ),
    map_pair_brownianPlanarOrthogonal_of_independent reflected _ hXm hcm hsm hZ hInd hLaw hUnit⟩

private theorem measurePreserving_fin_snoc {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin (n+1) → Measure E) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (Fin n → E) × E => Fin.snoc p.1 p.2)
      ((Measure.pi fun i : Fin n => ν i.castSucc).prod (ν (Fin.last n))) (Measure.pi ν) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n)
  have h := measurePreserving_piFinSuccAbove ν (Fin.last n)
  simp only [Fin.succAbove_last] at h
  have h' := (MeasurePreserving.symm e h).comp (Measure.measurePreserving_swap (μ := Measure.pi fun i : Fin n => ν i.castSucc)
    (ν := ν (Fin.last n)))
  convert h' using 1
  funext p i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Predictably transformed Brownian increments on the first `n` intervals
of a deterministic monotone time sequence. -/
def predictablyRotatedNoiseOnMesh (P : PhaseModel) (reflected : Bool) (t : ℕ → ℝ)
    (c s : ℕ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) (j : Fin n) : ℝ × ℝ :=
  brownianPlanarOrthogonal reflected (c j.val ω) (s j.val ω)
    (noiseIncrement P (t j.val) (t (j.val+1)) ω)

/-- Each finite prefix of a monotone deterministic mesh retains the
product of independent centered planar Gaussian laws, with the exact
interval variances. Equal endpoints give the degenerate Gaussian law. -/
theorem measurePreserving_predictablyRotatedNoiseOnMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {t : ℕ → ℝ} (ht : Monotone t)
    {c s : ℕ → P.Sample → ℝ}
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω ^ 2 + s i ω ^ 2 = 1) :
    ∀ n, MeasurePreserving (predictablyRotatedNoiseOnMesh P reflected t c s n) P.law
      (Measure.pi fun j : Fin n =>
        (gaussianReal 0 (Real.toNNReal (t (j.val+1)-t j.val))).prod
          (gaussianReal 0 (Real.toNNReal (t (j.val+1)-t j.val)))) := by
  let G (i : ℕ) := (gaussianReal 0 (Real.toNNReal (t (i+1)-t i))).prod
    (gaussianReal 0 (Real.toNNReal (t (i+1)-t i)))
  intro n
  change MeasurePreserving (predictablyRotatedNoiseOnMesh P reflected t c s n) P.law
    (Measure.pi fun i : Fin n => G i.val)
  induction n with
  | zero =>
    have hEmpty : predictablyRotatedNoiseOnMesh P reflected t c s 0 =
        fun _ => (0 : Fin 0 → ℝ × ℝ) := by
      funext ω j
      exact Fin.elim0 j
    rw [hEmpty]
    refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Measure.pi_of_empty _ (0 : Fin 0 → ℝ × ℝ)]
  | succ n ih =>
    let X := predictablyRotatedNoiseOnMesh P reflected t c s n
    let Y (ω : P.Sample) := brownianPlanarOrthogonal reflected (c n ω) (s n ω)
      (noiseIncrement P (t n) (t (n+1)) ω)
    have hPast : @Measurable P.Sample (Fin n → ℝ × ℝ) (noisePast P (t n)) _ X := by
      apply @Measurable.of_eval P.Sample (Fin n) (fun _ => ℝ × ℝ) (noisePast P (t n)) _ X
      intro j
      have hLe : t j.val ≤ t n := ht (Nat.le_of_lt j.isLt)
      exact @measurable_brownianPlanarOrthogonal P.Sample (noisePast P (t n))
        (c j.val) (s j.val) (noiseIncrement P (t j.val) (t (j.val+1))) reflected
        ((hc j.val).mono (monotone_noisePast P hLe) le_rfl)
        ((hs j.val).mono (monotone_noisePast P hLe) le_rfl)
        (measurable_noiseIncrement_past P (ht (Nat.le_succ j.val))
          (ht (Nat.succ_le_of_lt j.isLt)))
    have hPair : MeasurePreserving (fun ω => (X ω, Y ω)) P.law
        ((P.law.map X).prod (G n)) :=
      measurePreserving_noiseIncrement_predictableRotation_pair hP (ht (Nat.le_succ n))
        reflected hPast (hc n) (hs n) (hUnit n)
    have hI : P.law.map X = Measure.pi fun i : Fin n => G i.val := ih.map_eq
    rw [hI] at hPair
    have hJoin :=
      (measurePreserving_fin_snoc (fun i : Fin (n+1) => G i.val)).comp hPair
    convert hJoin using 1
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [predictablyRotatedNoiseOnMesh, Function.comp_apply, Y]
    · simp [predictablyRotatedNoiseOnMesh, Function.comp_apply, X]

/-- The finite-grid form of predictable rotation invariance. The raw
adaptation is to the actual left-hand endpoint of each interval. -/
theorem measurePreserving_predictablyRotatedNoiseOnFiniteMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {n : ℕ} {t : Fin (n+1) → ℝ} (ht : Monotone t)
    {c s : Fin n → P.Sample → ℝ}
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i.castSucc)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i.castSucc)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω ^ 2 + s i ω ^ 2 = 1) :
    MeasurePreserving (fun ω (i : Fin n) => brownianPlanarOrthogonal reflected (c i ω) (s i ω)
      (noiseIncrement P (t i.castSucc) (t i.succ) ω)) P.law
      (Measure.pi fun i : Fin n =>
        (gaussianReal 0 (Real.toNNReal (t i.succ-t i.castSucc))).prod
          (gaussianReal 0 (Real.toNNReal (t i.succ-t i.castSucc)))) := by
  let u (k : ℕ) := t ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  let C (k : ℕ) (ω : P.Sample) := if h : k < n then c ⟨k,h⟩ ω else 1
  let S (k : ℕ) (ω : P.Sample) := if h : k < n then s ⟨k,h⟩ ω else 0
  have hu : Monotone u := fun _ _ hij => ht (min_le_min_right n hij)
  have huCast (i : Fin n) : u i.val = t i.castSucc := by
    unfold u
    congr 1
    exact Fin.ext (min_eq_left i.isLt.le)
  have huSucc (i : Fin n) : u (i.val+1) = t i.succ := by
    unfold u
    congr 1
    exact Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt))
  have hC (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (u i)) _ (C i) := by
    by_cases hi : i < n
    · have hTime : u i = t (⟨i,hi⟩ : Fin n).castSucc := huCast ⟨i,hi⟩
      rw [hTime]
      simpa only [C, dite_eq_left hi] using hc ⟨i,hi⟩
    · simpa only [C, dite_eq_right hi] using
        (show @Measurable P.Sample ℝ (noisePast P (u i)) _ (fun _ => (1 : ℝ)) from measurable_const)
  have hS (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (u i)) _ (S i) := by
    by_cases hi : i < n
    · have hTime : u i = t (⟨i,hi⟩ : Fin n).castSucc := huCast ⟨i,hi⟩
      rw [hTime]
      simpa only [S, dite_eq_left hi] using hs ⟨i,hi⟩
    · simpa only [S, dite_eq_right hi] using
        (show @Measurable P.Sample ℝ (noisePast P (u i)) _ (fun _ => (0 : ℝ)) from measurable_const)
  have hCoeffs (i : ℕ) : ∀ᵐ ω ∂P.law, C i ω ^ 2 + S i ω ^ 2 = 1 := by
    by_cases hi : i < n
    · simpa only [C, S, dite_eq_left hi] using hUnit ⟨i,hi⟩
    · exact Eventually.of_forall fun _ => by norm_num [C, S, hi]
  have h := measurePreserving_predictablyRotatedNoiseOnMesh hP reflected hu hC hS hCoeffs n
  have he : predictablyRotatedNoiseOnMesh P reflected u C S n = fun ω (i : Fin n) =>
      brownianPlanarOrthogonal reflected (c i ω) (s i ω)
        (noiseIncrement P (t i.castSucc) (t i.succ) ω) := by
    funext ω i
    simp only [predictablyRotatedNoiseOnMesh, C, S, dite_eq_left i.isLt, huCast, huSucc]
  rw [he] at h
  convert h using 1
  congr 1
  funext i
  rw [huCast, huSucc]

end SineBetaMom

end
