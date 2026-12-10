module

public import SineBetaMom.BrownianPredictableTiltMesh
public import SineBetaMom.BrownianPredictableRotation
import Mathlib.MeasureTheory.Constructions.Pi
import SineBetaMom.PhaseFiniteUniquenessEstimates
import SineBetaMom.ZetaPositivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

private theorem measurePreserving_brownianPlanarOrthogonal_pair_product
    {A : Type*} [MeasurableSpace A] (ν : Measure (A × (ℝ × ℝ))) [IsProbabilityMeasure ν]
    (reflected : Bool) (v : ℝ≥0) (hUnit : ∀ᵐ a ∂ν, a.2.1^2 + a.2.2^2 = 1) :
    let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
    MeasurePreserving (fun p : (A × (ℝ × ℝ)) × (ℝ × ℝ) =>
      (p.1.1, brownianPlanarOrthogonal reflected p.1.2.1 p.1.2.2 p.2))
      (ν.prod G) ((ν.map Prod.fst).prod G) := by
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  have hFst : (ν.prod G).map Prod.fst = ν := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hUnit' : ∀ᵐ p ∂ν.prod G, (p : (A × (ℝ × ℝ)) × (ℝ × ℝ)).1.2.1^2 + p.1.2.2^2 = 1 := by
    rw [← hFst] at hUnit
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun ((measurable_snd.fst.pow_const (2 : ℕ)).add
        (measurable_snd.snd.pow_const (2 : ℕ))) measurable_const)).mp hUnit
  have hFirst : (ν.prod G).map (fun p : (A × (ℝ × ℝ)) × (ℝ × ℝ) => p.1.1) = ν.map Prod.fst := by
    change (ν.prod G).map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hSnd : (ν.prod G).map Prod.snd = G := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hInd := indepFun_prod (μ := ν) (ν := G) (X := id) (Y := id)
    measurable_id measurable_id
  refine ⟨measurable_fst.fst.prodMk (measurable_brownianPlanarOrthogonal reflected
    measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd), ?_⟩
  have hMap := map_pair_brownianPlanarOrthogonal_of_independent reflected v
    measurable_fst.fst measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd hInd hSnd hUnit'
  rw [hFirst] at hMap
  exact hMap

                                                                           
                                                                            
                                                         
theorem measurePreserving_noiseIncrement_predictableTiltRotation_pair
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) (reflected : Bool)
    {A : Type*} [MeasurableSpace A]
    {X : P.Sample → A} {θ : P.Sample → ℝ × ℝ} {W : P.Sample → ℝ≥0∞}
    {c s : P.Sample → ℝ}
    (hX : @Measurable P.Sample A (noisePast P a) _ X)
    (hθ : @Measurable P.Sample (ℝ × ℝ) (noisePast P a) _ θ)
    (hW : @Measurable P.Sample ℝ≥0∞ (noisePast P a) _ W)
    [IsProbabilityMeasure (P.law.withDensity W)]
    (hc : @Measurable P.Sample ℝ (noisePast P a) _ c)
    (hs : @Measurable P.Sample ℝ (noisePast P a) _ s)
    (hUnit : ∀ᵐ ω ∂P.law, c ω ^ 2 + s ω ^ 2 = 1) :
    let v := Real.toNNReal (b-a)
    let Z := noiseIncrement P a b
    MeasurePreserving (fun ω => (X ω, brownianPlanarOrthogonal reflected (c ω) (s ω)
        (gaussianRecenter v (θ ω) (Z ω))))
      (P.law.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ ω) (Z ω)))
      (((P.law.withDensity W).map X).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) := by
  let v := Real.toNNReal (b-a)
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let U (ω : P.Sample) := (X ω, (c ω, s ω))
  let μ := P.law.withDensity W
  let ν := μ.map U
  have hU : @Measurable P.Sample (A × (ℝ × ℝ)) (noisePast P a) _ U :=
    hX.prodMk (hc.prodMk hs)
  have hUm : Measurable U := hU.mono (noisePast_le_space hP a) le_rfl
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).mpr inferInstance
  have hUnitν : ∀ᵐ p ∂ν, (p : A × (ℝ × ℝ)).2.1^2 + p.2.2^2 = 1 := by
    apply (ae_map_iff hUm.aemeasurable
      (measurableSet_eq_fun ((measurable_snd.fst.pow_const (2 : ℕ)).add
        (measurable_snd.snd.pow_const (2 : ℕ))) measurable_const)).mpr
    exact hUnit.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hProj : ν.map Prod.fst = μ.map X := by
    rw [Measure.map_map measurable_fst hUm]
    rfl
  have hRot := measurePreserving_brownianPlanarOrthogonal_pair_product ν reflected v hUnitν
  dsimp only at hRot
  rw [hProj] at hRot
  exact hRot.comp (measurePreserving_noiseIncrement_predictableTilt_pair hP hab hU hθ hW)

private theorem measurePreserving_fin_snoc_tiltRotation {n : ℕ} {E : Type*} [MeasurableSpace E]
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
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Recenter the increment on each cell by its tilt mean, then transform it
by a predictable planar orthogonal map. -/
noncomputable def predictablyRotatedRecenteredNoiseOnMesh (P : PhaseModel)
    (reflected : Bool) (t : ℕ → ℝ) (θ : ℕ → P.Sample → ℝ × ℝ)
    (c s : ℕ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) (i : Fin n) : ℝ × ℝ :=
  brownianPlanarOrthogonal reflected (c i.val ω) (s i.val ω)
    (predictablyRecenteredNoiseOnMesh P t θ n ω i)

/-- Under the exact finite tilt, the predictably transformed recentered
increments remain independent isotropic Gaussians of the original interval variances. -/
theorem measurePreserving_predictablyRotatedRecenteredNoiseOnMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {t : ℕ → ℝ} (ht : Monotone t)
    {θ : ℕ → P.Sample → ℝ × ℝ} {c s : ℕ → P.Sample → ℝ}
    (hθ : ∀ i, @Measurable P.Sample (ℝ × ℝ) (noisePast P (t i)) _ (θ i))
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω ^ 2 + s i ω ^ 2 = 1) :
    ∀ n, MeasurePreserving (predictablyRotatedRecenteredNoiseOnMesh P reflected t θ c s n)
      (P.law.withDensity (brownianPredictableTiltDensity P t θ n))
      (Measure.pi fun i : Fin n =>
        (gaussianReal 0 (Real.toNNReal (t (i.val+1)-t i.val))).prod
          (gaussianReal 0 (Real.toNNReal (t (i.val+1)-t i.val)))) := by
  let G (i : ℕ) := (gaussianReal 0 (Real.toNNReal (t (i+1)-t i))).prod
    (gaussianReal 0 (Real.toNNReal (t (i+1)-t i)))
  intro n
  change MeasurePreserving (predictablyRotatedRecenteredNoiseOnMesh P reflected t θ c s n)
    (P.law.withDensity (brownianPredictableTiltDensity P t θ n))
    (Measure.pi fun i : Fin n => G i.val)
  induction n with
  | zero =>
    have hEmpty : predictablyRotatedRecenteredNoiseOnMesh P reflected t θ c s 0 =
        fun _ => (0 : Fin 0 → ℝ × ℝ) := by
      funext ω i
      exact Fin.elim0 i
    have hDensity : brownianPredictableTiltDensity P t θ 0 = 1 := by
      funext ω
      simp [brownianPredictableTiltDensity]
    rw [hEmpty, hDensity, withDensity_one]
    refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, Measure.pi_of_empty _ (0 : Fin 0 → ℝ × ℝ)]
  | succ n ih =>
    let X := predictablyRotatedRecenteredNoiseOnMesh P reflected t θ c s n
    let W := brownianPredictableTiltDensity P t θ n
    let Z := noiseIncrement P (t n) (t (n+1))
    let v := Real.toNNReal (t (n+1) - t n)
    let Y (ω : P.Sample) := brownianPlanarOrthogonal reflected (c n ω) (s n ω)
      (gaussianRecenter v (θ n ω) (Z ω))
    have hPast : @Measurable P.Sample (Fin n → ℝ × ℝ) (noisePast P (t n)) _ X := by
      apply @Measurable.of_eval P.Sample (Fin n) (fun _ => ℝ × ℝ) (noisePast P (t n)) _ X
      intro i
      have hLe := monotone_noisePast P (ht i.isLt.le)
      have hRec : @Measurable P.Sample (ℝ × ℝ) (noisePast P (t n)) _
          (fun ω => predictablyRecenteredNoiseOnMesh P t θ n ω i) :=
        @measurable_gaussianRecenter P.Sample (noisePast P (t n)) _
          (θ i.val) (noiseIncrement P (t i.val) (t (i.val+1)))
          ((hθ i.val).mono hLe le_rfl)
          (measurable_noiseIncrement_past P (ht (Nat.le_succ i.val))
            (ht (Nat.succ_le_of_lt i.isLt)))
      exact @measurable_brownianPlanarOrthogonal P.Sample (noisePast P (t n)) _ _ _
        reflected ((hc i.val).mono hLe le_rfl) ((hs i.val).mono hLe le_rfl) hRec
    have hDensity : brownianPredictableTiltDensity P t θ (n+1) =
        fun ω => W ω * gaussianPlanarTilt v (θ n ω) (Z ω) := by
      funext ω
      unfold brownianPredictableTiltDensity
      rw [Finset.prod_range_succ]
      rfl
    let : IsProbabilityMeasure (P.law.withDensity W) :=
      isProbabilityMeasure_brownianPredictableTilt hP ht hθ n
    have hPair : MeasurePreserving (fun ω => (X ω, Y ω))
        (P.law.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ n ω) (Z ω)))
        (((P.law.withDensity W).map X).prod (G n)) :=
      measurePreserving_noiseIncrement_predictableTiltRotation_pair hP (ht (Nat.le_succ n))
        reflected hPast (hθ n) (measurable_brownianPredictableTiltDensity_past ht hθ n)
        (hc n) (hs n) (hUnit n)
    have hI : (P.law.withDensity W).map X = Measure.pi fun i : Fin n => G i.val := ih.map_eq
    rw [← hDensity, hI] at hPair
    have hJoin := (measurePreserving_fin_snoc_tiltRotation (fun i : Fin (n+1) => G i.val)).comp hPair
    convert hJoin using 1
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [predictablyRotatedRecenteredNoiseOnMesh, predictablyRecenteredNoiseOnMesh,
        Function.comp_apply, Y, v, Z]
    · simp [predictablyRotatedRecenteredNoiseOnMesh, predictablyRecenteredNoiseOnMesh,
        Function.comp_apply, X]

end SineBetaMom

end
