module

public import SineBetaMom.BrownianPredictableRotationLimit
public import SineBetaMom.PhaseFiniteUniquenessEstimates
public import SineBetaMom.PhaseEulerUniform
public import SineBetaTailTriviality.PhaseRotation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaMom

/-- Appending the last coordinate is measure preserving for finite product laws. -/
theorem measurePreserving_fin_snoc_rotation {n : ℕ} {E : Type*} [MeasurableSpace E]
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

/-- Predictable rotation of every mesh increment preserves an arbitrary
measurable mark of the raw past, jointly with the complete increment array. -/
theorem measurePreserving_marked_predictablyRotatedNoiseOnMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {t : ℕ → ℝ} (ht : Monotone t)
    {E : Type*} [MeasurableSpace E] {Z : P.Sample → E}
    (hZ : @Measurable P.Sample E (noisePast P (t 0)) _ Z)
    {c s : ℕ → P.Sample → ℝ}
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω^2+s i ω^2=1) :
    ∀ n, MeasurePreserving (fun ω => (Z ω, predictablyRotatedNoiseOnMesh P reflected t c s n ω))
      P.law ((P.law.map Z).prod (Measure.pi fun j : Fin n =>
        (gaussianReal 0 (Real.toNNReal (t (j.val+1)-t j.val))).prod
          (gaussianReal 0 (Real.toNNReal (t (j.val+1)-t j.val))))) := by
  let G (i : ℕ) := (gaussianReal 0 (Real.toNNReal (t (i+1)-t i))).prod
    (gaussianReal 0 (Real.toNNReal (t (i+1)-t i)))
  have hZm := hZ.mono (noisePast_le_space hP (t 0)) le_rfl
  intro n
  change MeasurePreserving (fun ω => (Z ω, predictablyRotatedNoiseOnMesh P reflected t c s n ω))
    P.law ((P.law.map Z).prod (Measure.pi fun j : Fin n => G j.val))
  induction n with
  | zero =>
    have hEmpty : predictablyRotatedNoiseOnMesh P reflected t c s 0 =
        fun _ => (0 : Fin 0 → ℝ × ℝ) := by funext ω j; exact Fin.elim0 j
    rw [hEmpty, Measure.pi_of_empty _ (0 : Fin 0 → ℝ × ℝ), Measure.prod_dirac]
    exact ⟨hZm.prodMk measurable_const, (Measure.map_map measurable_prodMk_right hZm).symm⟩
  | succ n ih =>
    let X (ω : P.Sample) := (Z ω, predictablyRotatedNoiseOnMesh P reflected t c s n ω)
    let Y (ω : P.Sample) := brownianPlanarOrthogonal reflected (c n ω) (s n ω)
      (noiseIncrement P (t n) (t (n+1)) ω)
    have hPastRows : @Measurable P.Sample (Fin n → ℝ × ℝ) (noisePast P (t n)) _
        (predictablyRotatedNoiseOnMesh P reflected t c s n) := by
      apply @Measurable.of_eval P.Sample (Fin n) (fun _ => ℝ × ℝ) (noisePast P (t n))
      intro j
      have hLe : t j.val ≤ t n := ht (Nat.le_of_lt j.isLt)
      exact @measurable_brownianPlanarOrthogonal P.Sample (noisePast P (t n))
        (c j.val) (s j.val) (noiseIncrement P (t j.val) (t (j.val+1))) reflected
        ((hc j.val).mono (monotone_noisePast P hLe) le_rfl)
        ((hs j.val).mono (monotone_noisePast P hLe) le_rfl)
        (measurable_noiseIncrement_past P (ht (Nat.le_succ j.val)) (ht (Nat.succ_le_of_lt j.isLt)))
    have hPast : @Measurable P.Sample (E × (Fin n → ℝ × ℝ)) (noisePast P (t n)) _ X :=
      (hZ.mono (monotone_noisePast P (ht (Nat.zero_le n))) le_rfl).prodMk hPastRows
    have hPair := measurePreserving_noiseIncrement_predictableRotation_pair hP
      (ht (Nat.le_succ n)) reflected hPast (hc n) (hs n) (hUnit n)
    change MeasurePreserving (fun ω => (X ω,Y ω)) P.law ((P.law.map X).prod (G n)) at hPair
    rw [show P.law.map X = (P.law.map Z).prod (Measure.pi fun j : Fin n => G j.val) from ih.map_eq] at hPair
    have hJoin := ((MeasurePreserving.id (P.law.map Z)).prod
      (measurePreserving_fin_snoc_rotation (fun j : Fin (n+1) => G j.val))).comp
        (measurePreserving_prodAssoc (P.law.map Z) (Measure.pi fun j : Fin n => G j.val) (G n))
    have hResult := hJoin.comp hPair
    convert hResult using 1
    funext ω
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [predictablyRotatedNoiseOnMesh, Function.comp_apply, X, Y, MeasurableEquiv.prodAssoc]

/-- The total rotated mesh increment. -/
def predictablyRotatedNoiseSum (P : PhaseModel) (reflected : Bool) (t : ℕ → ℝ)
    (c s : ℕ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) : ℝ × ℝ :=
  ∑ i : Fin n, brownianPlanarOrthogonal reflected (c i.val ω) (s i.val ω)
    (noiseIncrement P (t i.val) (t (i.val+1)) ω)

theorem sum_noiseIncrement_on_mesh (P : PhaseModel) (t : ℕ → ℝ) (n : ℕ) (ω : P.Sample) :
    (∑ i : Fin n, noiseIncrement P (t i.val) (t (i.val+1)) ω) =
      noiseIncrement P (t 0) (t n) ω := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => noiseIncrement P (t i) (t (i+1)) ω)]
  exact Finset.sum_range_sub (fun k => P.noise (t k) ω) n

/-- The total rotated sum has the exact planar Gaussian law, jointly with any
raw-past mark. Telescoping the unrotated sum avoids a separate convolution argument. -/
theorem measurePreserving_marked_predictablyRotatedNoiseSum
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {t : ℕ → ℝ} (ht : Monotone t)
    {E : Type*} [MeasurableSpace E] {Z : P.Sample → E}
    (hZ : @Measurable P.Sample E (noisePast P (t 0)) _ Z)
    {c s : ℕ → P.Sample → ℝ}
    (hc : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (c i))
    (hs : ∀ i, @Measurable P.Sample ℝ (noisePast P (t i)) _ (s i))
    (hUnit : ∀ i, ∀ᵐ ω ∂P.law, c i ω^2+s i ω^2=1) (n : ℕ) :
    MeasurePreserving (fun ω => (Z ω, predictablyRotatedNoiseSum P reflected t c s n ω))
      P.law ((P.law.map Z).prod ((gaussianReal 0 (Real.toNNReal (t n-t 0))).prod
        (gaussianReal 0 (Real.toNNReal (t n-t 0))))) := by
  have hRot := measurePreserving_marked_predictablyRotatedNoiseOnMesh hP reflected ht hZ hc hs hUnit n
  have hZero (i : ℕ) : ∀ᵐ ω ∂P.law,
      (fun _ : P.Sample => (1 : ℝ)) ω^2+(fun _ : P.Sample => (0 : ℝ)) ω^2=1 :=
    Eventually.of_forall fun _ => by norm_num
  have hOrig := measurePreserving_marked_predictablyRotatedNoiseOnMesh hP false ht hZ
    (fun _ => measurable_const) (fun _ => measurable_const) hZero n
  have hUnrot : predictablyRotatedNoiseOnMesh P false t (fun _ _ => 1) (fun _ _ => 0) n =
      (fun ω (i : Fin n) => noiseIncrement P (t i.val) (t (i.val+1)) ω) := by
    funext ω i
    simp [predictablyRotatedNoiseOnMesh, brownianPlanarOrthogonal]
  rw [hUnrot] at hOrig
  let F (p : E × (Fin n → ℝ × ℝ)) := (p.1, ∑ i : Fin n, p.2 i)
  have hF : Measurable F := measurable_fst.prodMk
    (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
  have hEq := congrArg (Measure.map F) (hRot.map_eq.trans hOrig.map_eq.symm)
  rw [Measure.map_map hF hRot.measurable, Measure.map_map hF hOrig.measurable] at hEq
  have hSum : (F ∘ (fun ω => (Z ω, fun i : Fin n =>
      noiseIncrement P (t i.val) (t (i.val+1)) ω))) =
      (fun ω => (Z ω, noiseIncrement P (t 0) (t n) ω)) := by
    funext ω
    exact congrArg (Prod.mk (Z ω)) (sum_noiseIncrement_on_mesh P t n ω)
  rw [hSum] at hEq
  have hFinal := measurePreserving_noiseIncrement_predictableRotation_pair hP (ht (Nat.zero_le n))
    false (c := fun _ => 1) (s := fun _ => 0) hZ measurable_const measurable_const
      (Eventually.of_forall fun _ => by norm_num)
  simp only [brownianPlanarOrthogonal, Bool.false_eq_true, ite_false, one_mul,
    zero_mul, sub_zero, zero_add, Prod.mk.eta] at hFinal
  exact ⟨hF.comp hRot.measurable, hEq.trans hFinal.map_eq⟩

/-- Appending a fixed random mark preserves convergence in probability. -/
theorem tendstoInMeasure_pair_fixed_mark
    {Ω E F : Type*} [MeasurableSpace Ω] [MetricSpace E] [MetricSpace F]
    {μ : Measure Ω} {X : ℕ → Ω → F} {R : Ω → F} (Z : Ω → E)
    (h : TendstoInMeasure μ X atTop R) :
    TendstoInMeasure μ (fun n ω => (Z ω,X n ω)) atTop (fun ω => (Z ω,R ω)) := by
  simpa only [tendstoInMeasure_iff_dist, Prod.dist_eq, dist_self,
    max_eq_right (dist_nonneg)] using h

/-- Probability limits of rotated mesh sums retain the exact Gaussian law
jointly with an arbitrary measurable raw-past mark. -/
theorem hasLaw_marked_predictablyRotatedNoiseSum_limit
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {a b : ℝ} {rank : ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (ht : ∀ n, Monotone (t n)) (hStart : ∀ n, t n 0=a) (hEnd : ∀ n, t n (rank n)=b)
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {Z : P.Sample → E}
    (hZ : @Measurable P.Sample E (noisePast P a) _ Z)
    {c s : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (t n i)) _ (c n i))
    (hs : ∀ n i, @Measurable P.Sample ℝ (noisePast P (t n i)) _ (s n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω^2+s n i ω^2=1)
    {R : P.Sample → ℝ × ℝ}
    (hLimit : TendstoInMeasure P.law
      (fun n => predictablyRotatedNoiseSum P reflected (t n) (c n) (s n) (rank n)) atTop R) :
    HasLaw (fun ω => (Z ω,R ω)) ((P.law.map Z).prod
      ((gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a))))) P.law := by
  have hZm := hZ.mono (noisePast_le_space hP a) le_rfl
  have : IsProbabilityMeasure (P.law.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  refine hasLaw_of_tendstoInMeasure_sameLaw (fun n => ?_) (tendstoInMeasure_pair_fixed_mark Z hLimit)
  have hZ₀ : @Measurable P.Sample E (noisePast P (t n 0)) _ Z := by rw [hStart n]; exact hZ
  have h := measurePreserving_marked_predictablyRotatedNoiseSum hP reflected (ht n) hZ₀
    (hc n) (hs n) (hUnit n) (rank n)
  rw [hStart n, hEnd n] at h
  exact ⟨h.measurable.aemeasurable, h.map_eq⟩

                                                                           
                                                              
theorem hasLaw_marked_predictablyRotatedUniformNoiseSum_limit
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {Z : P.Sample → E}
    (hZ : @Measurable P.Sample E (noisePast P a) _ Z)
    {c s : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (c n i))
    (hs : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (s n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω^2+s n i ω^2=1)
    {R : P.Sample → ℝ × ℝ}
    (hLimit : TendstoInMeasure P.law (fun n => predictablyRotatedNoiseSum P reflected
      (phaseEulerUniformGrid a b n) (c n) (s n) n) atTop R) :
    HasLaw (fun ω => (Z ω,R ω)) ((P.law.map Z).prod
      ((gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a))))) P.law := by
  apply hasLaw_marked_predictablyRotatedNoiseSum_limit hP reflected
    (rank := fun n => n+1) (t := fun n => phaseEulerUniformGrid a b (n+1))
    (c := fun n => c (n+1)) (s := fun n => s (n+1))
    (fun n => monotone_phaseEulerUniformGrid hab (n+1))
    (fun n => phaseEulerUniformGrid_zero a b (n+1))
    (fun n => phaseEulerUniformGrid_last a b (Nat.succ_pos n))
    hZ (fun n => hc (n+1)) (fun n => hs (n+1)) (fun n => hUnit (n+1))
  exact hLimit.comp (tendsto_add_atTop_nat 1)

/-- Exact marked laws for all real-valued marks imply independence of the
whole marked sigma-field; indicator marks suffice. -/
theorem indep_of_all_real_marked_laws
    {Ω F : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    (hm : m ≤ mΩ) (R : Ω → F)
    (hMarked : ∀ Z : Ω → ℝ, @Measurable Ω ℝ m _ Z →
      HasLaw (fun ω => (Z ω,R ω)) ((μ.map Z).prod ν) μ) :
    Indep m (MeasurableSpace.comap R inferInstance) μ := by
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let Z : Ω → ℝ := A.indicator (fun _ => 1)
  have hZ : @Measurable Ω ℝ m _ Z := measurable_const.indicator hA
  have hZm : Measurable Z := hZ.mono hm le_rfl
  have : IsProbabilityMeasure (μ.map Z) := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hPair := hMarked Z hZ
  have hSnd : MeasurePreserving (Prod.snd : ℝ × F → F) ((μ.map Z).prod ν) ν := measurePreserving_snd
  have hSndLaw : HasLaw (Prod.snd : ℝ × F → F) ν ((μ.map Z).prod ν) :=
    ⟨hSnd.measurable.aemeasurable, hSnd.map_eq⟩
  have hR : HasLaw R ν μ := hSndLaw.comp hPair
  have hInd : IndepFun Z R μ := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hR.aemeasurable).mpr
    (by rw [hR.map_eq]; exact hPair.map_eq)
  have hPre : Z ⁻¹' ({1} : Set ℝ) = A := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [Z, hω]
  have h := hInd.measure_inter_preimage_eq_mul ({1} : Set ℝ) T (measurableSet_singleton (1 : ℝ)) hT
  simpa only [hPre] using h

/-- The uniform-grid probability limit is independent of the entire raw
past sigma-field, rather than merely of individual chosen marks. -/
theorem indep_noisePast_predictablyRotatedUniformNoiseSum_limit
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {a b : ℝ} (hab : a ≤ b)
    {c s : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (c n i))
    (hs : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (s n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω^2+s n i ω^2=1)
    {R : P.Sample → ℝ × ℝ}
    (hLimit : TendstoInMeasure P.law (fun n => predictablyRotatedNoiseSum P reflected
      (phaseEulerUniformGrid a b n) (c n) (s n) n) atTop R) :
    Indep (noisePast P a) (MeasurableSpace.comap R inferInstance) P.law := by
  apply indep_of_all_real_marked_laws (ν := (gaussianReal 0 (Real.toNNReal (b-a))).prod
    (gaussianReal 0 (Real.toNNReal (b-a)))) (noisePast P a) (noisePast_le_space hP a) R
  intro Z hZ
  exact hasLaw_marked_predictablyRotatedUniformNoiseSum_limit hP reflected hab hZ hc hs hUnit hLimit

/-- The marginal planar Gaussian law of the uniform-grid probability limit. -/
theorem hasLaw_predictablyRotatedUniformNoiseSum_limit
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (reflected : Bool) {a b : ℝ} (hab : a ≤ b)
    {c s : ℕ → ℕ → P.Sample → ℝ}
    (hc : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (c n i))
    (hs : ∀ n i, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (s n i))
    (hUnit : ∀ n i, ∀ᵐ ω ∂P.law, c n i ω^2+s n i ω^2=1)
    {R : P.Sample → ℝ × ℝ}
    (hLimit : TendstoInMeasure P.law (fun n => predictablyRotatedNoiseSum P reflected
      (phaseEulerUniformGrid a b n) (c n) (s n) n) atTop R) :
    HasLaw R ((gaussianReal 0 (Real.toNNReal (b-a))).prod
      (gaussianReal 0 (Real.toNNReal (b-a)))) P.law := by
  have h := hasLaw_marked_predictablyRotatedUniformNoiseSum_limit hP reflected hab
    (show @Measurable P.Sample ℝ (noisePast P a) _ (fun _ => 0) from measurable_const) hc hs hUnit hLimit
  let G := (gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a)))
  have : IsProbabilityMeasure (P.law.map (fun _ : P.Sample => (0 : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).2 inferInstance
  have hSnd : MeasurePreserving (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ)
      ((P.law.map (fun _ : P.Sample => (0 : ℝ))).prod G) G := measurePreserving_snd
  have hSndLaw : HasLaw (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) G
      ((P.law.map (fun _ : P.Sample => (0 : ℝ))).prod G) :=
    ⟨hSnd.measurable.aemeasurable, hSnd.map_eq⟩
  exact hSndLaw.comp h

/-- The native canonical rotated increment retains its exact Gaussian law
jointly with every measurable mark from the raw past. -/
theorem hasLaw_sinePhaseRotatedIncrement_marked
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] {Z : P.Sample → E}
    (hZ : @Measurable P.Sample E (noisePast P a) _ Z) :
    HasLaw (fun ω => (Z ω,sinePhaseRotatedIncrement hN hS r hab ω)) ((P.law.map Z).prod
      ((gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a))))) P.law := by
  let c (n i : ℕ) (ω : P.Sample) := Real.cos (P.phase r (phaseEulerUniformGrid a b n i) ω)
  let s (n i : ℕ) (ω : P.Sample) := -Real.sin (P.phase r (phaseEulerUniformGrid a b n i) ω)
  have hc (n i : ℕ) : @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (c n i) :=
    Real.continuous_cos.measurable.comp ((hS r).1 _)
  have hs (n i : ℕ) : @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n i)) _ (s n i) :=
    (Real.continuous_sin.measurable.comp ((hS r).1 _)).neg
  have hUnit (n i : ℕ) : ∀ᵐ ω ∂P.law, c n i ω^2+s n i ω^2=1 :=
    Eventually.of_forall fun ω => by
      simpa only [c, s, neg_sq] using Real.cos_sq_add_sin_sq (P.phase r (phaseEulerUniformGrid a b n i) ω)
  apply hasLaw_marked_predictablyRotatedUniformNoiseSum_limit hN false hab hZ hc hs hUnit
  have hEq : (fun n => predictablyRotatedNoiseSum P false
      (phaseEulerUniformGrid a b n) (c n) (s n) n) = sinePhaseRotatedNoiseSum P r a b := by
    funext n ω
    unfold predictablyRotatedNoiseSum sinePhaseRotatedNoiseSum
    dsimp only [c, s]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => brownianPlanarOrthogonal false
      (Real.cos (P.phase r (phaseEulerUniformGrid a b n i) ω))
      (-Real.sin (P.phase r (phaseEulerUniformGrid a b n i) ω))
      (noiseIncrement P (phaseEulerUniformGrid a b n i) (phaseEulerUniformGrid a b n (i+1)) ω))]
  rw [hEq]
  exact tendstoInMeasure_sinePhaseRotatedNoiseSum hN hS r hab

/-- The canonical rotated increment is centered isotropic Gaussian with
variance equal to the elapsed time in each coordinate. -/
theorem hasLaw_sinePhaseRotatedIncrement
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    HasLaw (sinePhaseRotatedIncrement hN hS r hab)
      ((gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a)))) P.law := by
  have h := hasLaw_sinePhaseRotatedIncrement_marked hN hS r hab
    (show @Measurable P.Sample ℝ (noisePast P a) _ (fun _ => 0) from measurable_const)
  let G := (gaussianReal 0 (Real.toNNReal (b-a))).prod (gaussianReal 0 (Real.toNNReal (b-a)))
  have : IsProbabilityMeasure (P.law.map (fun _ : P.Sample => (0 : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).2 inferInstance
  have hSnd : MeasurePreserving (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ)
      ((P.law.map (fun _ : P.Sample => (0 : ℝ))).prod G) G := measurePreserving_snd
  have hSndLaw : HasLaw (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) G
      ((P.law.map (fun _ : P.Sample => (0 : ℝ))).prod G) :=
    ⟨hSnd.measurable.aemeasurable, hSnd.map_eq⟩
  exact hSndLaw.comp h

/-- The canonical rotated increment is independent of the complete raw past. -/
theorem indep_noisePast_sinePhaseRotatedIncrement
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Indep (noisePast P a) (MeasurableSpace.comap (sinePhaseRotatedIncrement hN hS r hab) inferInstance) P.law := by
  apply indep_of_all_real_marked_laws (ν := (gaussianReal 0 (Real.toNNReal (b-a))).prod
    (gaussianReal 0 (Real.toNNReal (b-a)))) (noisePast P a) (noisePast_le_space hN a)
    (sinePhaseRotatedIncrement hN hS r hab)
  intro Z hZ
  exact hasLaw_sinePhaseRotatedIncrement_marked hN hS r hab hZ

end SineBetaTailTriviality

end
