module

public import SineBetaTailTriviality.CountClusterBridge
public import SineBetaTailTriviality.PairDensity
public import SineBetaMom.LiValkoPhaseChecked
public import SineBetaMom.PhaseFactorialKernel

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR

                                                                        
                                                                             
def RawDisjointRectangleCorrelation (μ : Measure Configuration)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ I : Fin m → ClusterInterval,
    Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
      Integrable (intervalCountProduct I) μ ∧
      (∫ γ, intervalCountProduct I γ ∂μ) =
        ∫ x in univ.pi (fun i => (I i).carrier), ρ m x

private theorem measurePreserving_addCases_volume (p q : ℕ) :
    MeasurePreserving (fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
      (Fin.addCases z.1 z.2 : Fin (p+q) → ℝ))
        ((volume : Measure (Fin p → ℝ)).prod volume) volume := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (p+q) => (volume : Measure ℝ))
    finSumFinEquiv).comp (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin p ⊕ Fin q => (volume : Measure ℝ)))
  convert h using 1
  funext z i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      finSumFinEquiv_symm_apply_castAdd, Fin.addCases_left]
    rfl
  · simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      finSumFinEquiv_symm_apply_natAdd, Fin.addCases_right]
    rfl

theorem integrableOn_bounded_correlation_rectangle {m : ℕ} (I : Fin m → ClusterInterval)
    {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    IntegrableOn f (univ.pi (fun i => (I i).carrier)) := by
  apply IntegrableOn.of_bound
    ((Bornology.IsBounded.pi (fun i => (I i).bounded_carrier)).measure_lt_top)
    hf.aestronglyMeasurable C
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x

/-- Splitting ordered labels into their two blocks preserves product Lebesgue
measure and factors the product of the marginal density integrals. -/
theorem factorial_product_density_rectangle {p q : ℕ}
    (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (r : ℝ)
    {f : (Fin p → ℝ) → ℝ} {g : (Fin q → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ x in rawClusterRectangle I J r,
      f (fun i => x (i.castAdd q)) * g (fun j => x (j.natAdd p))) =
      (∫ x in univ.pi (fun i => (I i).carrier), f x) *
        ∫ y in univ.pi (fun j => ((J j).shift r).carrier), g y := by
  let F : (Fin (p+q) → ℝ) → ℝ := fun x =>
    f (fun i => x (i.castAdd q)) * g (fun j => x (j.natAdd p))
  have hF : Measurable F :=
    (hf.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).mul
      (hg.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
  have hPres := measurePreserving_addCases_volume p q
  have hPre : (fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
      (Fin.addCases z.1 z.2 : Fin (p+q) → ℝ)) ⁻¹' rawClusterRectangle I J r =
      (univ.pi (fun i => (I i).carrier)) ×ˢ
        (univ.pi (fun j => ((J j).shift r).carrier)) := by
    ext z
    simp only [mem_preimage, rawClusterRectangle, mem_univ_pi, mem_prod]
    rw [Fin.forall_fin_add]
    simp
  have hMap := setIntegral_map (μ := ((volume : Measure (Fin p → ℝ)).prod volume))
    (measurableSet_rawClusterRectangle I J r) hF.aestronglyMeasurable hPres.measurable.aemeasurable
  rw [hPres.map_eq, hPre] at hMap
  change (∫ x in rawClusterRectangle I J r, F x) = _
  rw [hMap]
  simpa only [F, Fin.addCases_left, Fin.addCases_right] using
    setIntegral_prod_mul f g (univ.pi (fun i => (I i).carrier))
      (univ.pi (fun j => ((J j).shift r).carrier))

theorem pairwise_cluster_addCases {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (hJ : Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier))
    (hLeft : ∀ i, (I i).upper ≤ 0) (hRight : ∀ j, 0 ≤ (J j).lower)
    {r : ℝ} (hr : 1 ≤ r) :
    Pairwise (fun (i j : Fin (p+q)) => Disjoint
      (Fin.addCases I (fun j => (J j).shift r) i : ClusterInterval).carrier
      (Fin.addCases I (fun j => (J j).shift r) j : ClusterInterval).carrier) := by
  have hCross (i : Fin p) (j : Fin q) : Disjoint (I i).carrier ((J j).shift r).carrier := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change (I i).lower ≤ x ∧ x < (I i).upper at hx
    change (J j).lower+r ≤ x ∧ x < (J j).upper+r at hy
    linarith [hLeft i, hRight j]
  intro i j hne
  revert j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hne
      simpa only [Fin.addCases_left] using hI (fun hh => hne (congrArg (Fin.castAdd q) hh))
    · intro _
      simpa only [Fin.addCases_left, Fin.addCases_right] using hCross i j
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro _
      simpa only [Fin.addCases_left, Fin.addCases_right] using (hCross j i).symm
    · intro hne
      simpa only [Fin.addCases_right] using ClusterInterval.disjoint_shift
        (hJ (fun hh => hne (congrArg (Fin.natAdd p) hh))) r

/-- Disjoint factorial rectangle expectations imply the exact covariance
identity needed by the Dumaz–Malvy adapter. Stationarity is stated on the
same actual raw measure, so no unidentified law is substituted. -/
theorem hasRawFactorialClusterIdentity_of_disjoint_rectangles
    (μ : Measure Configuration) (hStationary : ∀ t : ℝ, μ.map (Configuration.translate t) = μ)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hρ : ∀ m, Measurable (ρ m)) (hρ₀ : ∀ m x, 0 ≤ ρ m x)
    (hBound : ∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C)
    (hRect : RawDisjointRectangleCorrelation μ ρ) : HasRawFactorialClusterIdentity μ ρ := by
  refine ⟨hρ, hρ₀, ?_⟩
  intro p q hp hq I J hI hJ hLeft hRight r hr
  let K : Fin (p+q) → ClusterInterval := Fin.addCases I (fun j => (J j).shift r)
  have hK := pairwise_cluster_addCases I J hI hJ hLeft hRight hr
  have hJoint := (hRect (p+q) (by omega) K hK).2
  have hMargI := (hRect p hp I hI).2
  have hJShift : Pairwise (fun i j => Disjoint ((J i).shift r).carrier ((J j).shift r).carrier) :=
    fun i j hij => ClusterInterval.disjoint_shift (hJ hij) r
  have hMargJ := (hRect q hq (fun j => (J j).shift r) hJShift).2
  have hStationaryJ : (∫ γ, intervalCountProduct (fun j => (J j).shift r) γ ∂μ) =
      ∫ γ, intervalCountProduct J γ ∂μ := by
    have hh := integral_map (μ := μ) (Configuration.measurable_translate r).aemeasurable
      (measurable_intervalCountProduct J).aestronglyMeasurable
    rw [hStationary r] at hh
    simpa only [intervalCountProduct_translate] using hh.symm
  have hProduct := factorial_product_density_rectangle I J r (hρ p) (hρ q)
  obtain ⟨Cp, hCp⟩ := hBound p
  obtain ⟨Cq, hCq⟩ := hBound q
  obtain ⟨Ck, hCk⟩ := hBound (p+q)
  have hProdMeas : Measurable (fun x : Fin (p+q) → ℝ =>
      ρ p (fun i => x (i.castAdd q)) * ρ q (fun j => x (j.natAdd p))) :=
    ((hρ p).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).mul
      ((hρ q).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
  have hProdBound (x : Fin (p+q) → ℝ) :
      |ρ p (fun i => x (i.castAdd q)) * ρ q (fun j => x (j.natAdd p))| ≤ Cp*Cq := by
    rw [abs_mul]
    exact mul_le_mul (hCp _) (hCq _) (abs_nonneg _) ((abs_nonneg (ρ p (fun i => x (i.castAdd q)))).trans
      (hCp (fun i => x (i.castAdd q))))
  have hJointInt := integrableOn_bounded_correlation_rectangle K (hρ (p+q)) hCk
  have hProdInt := integrableOn_bounded_correlation_rectangle K hProdMeas hProdBound
  have hKRect : univ.pi (fun i => (K i).carrier) = rawClusterRectangle I J r := by
    congr 1
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [K]
  rw [hKRect] at hJoint hJointInt hProdInt
  change Integrable _ _ at hJointInt hProdInt
  rw [intervalClusterCovariance, ← hStationaryJ, hMargI, hMargJ]
  have hJoint' : (∫ γ, intervalCountProduct I γ * intervalCountProduct (fun j => (J j).shift r) γ ∂μ) =
      ∫ x in rawClusterRectangle I J r, ρ (p+q) x := by
    simpa only [intervalCountProduct, K, Fin.prod_univ_add, Fin.addCases_left,
      Fin.addCases_right, rawClusterRectangle] using hJoint
  rw [hJoint', ← hProduct]
  simpa only [rawFactorialClusterDifference] using (integral_sub hJointInt hProdInt).symm

/-- The precise missing endpoint comparison can be stated only in terms of
joint bounded half-open interval counts; it does not identify two laws by name. -/
def HasRawPhaseCountLaw (μ : Measure Configuration) (S : SineBetaMom.PhaseModel) : Prop :=
  ∀ (m : ℕ) (I : Fin m → ClusterInterval),
    μ.map (fun γ i => (γ.count (I i).carrier : ℝ≥0∞)) =
      S.law.map (fun ω i => SineBetaMom.pointCount S (I i).carrier ω)

/-- Equality of the actual raw counting-measure observation laws supplies the
weaker joint count-law endpoint statement. -/
theorem hasRawPhaseCountLaw_of_observation_law {β : ℝ} (μ : Measure Configuration)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0)
    (hLaw : μ.map Configuration.measure = S.law.map (SineBetaMom.phasePointObservation S)) :
    HasRawPhaseCountLaw μ S := by
  intro m I
  let e : Measure ℝ → (Fin m → ℝ≥0∞) := fun ν i => ν (I i).carrier
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    Measure.measurable_coe (I i).measurableSet_carrier
  have hMap := congrArg (fun ν : Measure (Measure ℝ) => ν.map e) hLaw
  rw [Measure.map_map he Configuration.measurable_measure,
    Measure.map_map he (SineBetaMom.measurable_phasePointObservation hS)] at hMap
  convert hMap using 1
  · congr 1
    funext γ i
    exact (γ.measure_eq_count (I i).measurableSet_carrier (I i).bounded_carrier).symm
  · congr 1
    funext ω i
    exact (SineBetaMom.phasePointObservation_apply S ω (I i).measurableSet_carrier).symm

/-- The checked phase correlations transfer to real count-product expectations
once the actual joint count endpoint comparison is supplied. -/
theorem rawDisjointRectangleCorrelation_of_phase_count_law {β : ℝ}
    (μ : Measure Configuration) (S : SineBetaMom.PhaseModel)
    (hS : SineBetaMom.IsPhaseModel S β 0)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hCorr : ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity S (ρ m))
    (hBound : ∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C)
    (hLaw : HasRawPhaseCountLaw μ S) : RawDisjointRectangleCorrelation μ ρ := by
  intro m hm I hDisj
  have hRho := hCorr m hm
  obtain ⟨C, hC⟩ := hBound m
  have hDensityInt := integrableOn_bounded_correlation_rectangle I hRho.1 hC
  have hActual : Measurable (fun γ : Configuration => fun i : Fin m =>
      (γ.count (I i).carrier : ℝ≥0∞)) := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      (Configuration.measurable_count (I i).measurableSet_carrier)
  have hPhase : Measurable (fun ω : S.Sample => fun i : Fin m =>
      SineBetaMom.pointCount S (I i).carrier ω) := measurable_pi_iff.mpr fun i =>
    hS.2.2.2.2.2.2.1 _ (I i).measurableSet_carrier
  have hProd : Measurable (fun z : Fin m → ℝ≥0∞ => ∏ i, z i) :=
    Finset.measurable_prod _ (fun i _ => measurable_pi_apply i)
  have hMaps := congrArg (fun ν : Measure (Fin m → ℝ≥0∞) => ∫⁻ z, (∏ i, z i) ∂ν) (hLaw m I)
  rw [lintegral_map hProd hActual, lintegral_map hProd hPhase] at hMaps
  have hOf (γ : Configuration) : ENNReal.ofReal (intervalCountProduct I γ) =
      ∏ i, (γ.count (I i).carrier : ℝ≥0∞) := by
    rw [intervalCountProduct, ENNReal.ofReal_prod_of_nonneg (fun i _ => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hLin : (∫⁻ γ, ENNReal.ofReal (intervalCountProduct I γ) ∂μ) =
      ∫⁻ x in univ.pi (fun i => (I i).carrier), ENNReal.ofReal (ρ m x) := by
    simp_rw [hOf]
    exact hMaps.trans (hRho.2.2.2 _ (fun i => (I i).measurableSet_carrier) hDisj)
  have hCountNonneg : ∀ γ, 0 ≤ intervalCountProduct I γ :=
    fun γ => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hDensityNonneg : 0 ≤ᵐ[(volume : Measure (Fin m → ℝ)).restrict
      (univ.pi (fun i => (I i).carrier))] ρ m := ae_of_all _ hRho.2.1
  have hCountInt : Integrable (intervalCountProduct I) μ := by
    refine ⟨(measurable_intervalCountProduct I).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ hCountNonneg)).mpr
    rw [hLin]
    exact (hasFiniteIntegral_iff_ofReal hDensityNonneg).mp hDensityInt.hasFiniteIntegral
  refine ⟨hCountInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hCountNonneg) hCountInt.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hDensityNonneg hDensityInt.aestronglyMeasurable, hLin]

/-- The checked moment formula gives bounded correlations of every positive
order on any fixed zero-tilt phase model. -/
theorem exists_bounded_correlation_family_for_phase (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity S (ρ m) := by
  have hEach (m : ℕ) : ∃ f : (Fin m → ℝ) → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
        (0 < m → SineBetaMom.IsCorrelationDensity S f) := by
    by_cases hm : 0 < m
    · obtain ⟨T, ζ, hT, hζ⟩ := SineBetaMom.zetaExistence_checked β ((m : ℝ)*β/2)
        hβ (by positivity)
      have h := SineBetaMom.theorem1_8_checked β m hm hβ S T ζ hS hT hζ
      obtain ⟨C, _, hC⟩ := h.2.1
      refine ⟨_, h.1.1, h.1.2.1, ⟨C, fun x => ?_⟩, fun _ => h.1⟩
      rw [abs_of_nonneg (h.1.2.1 x)]
      exact hC x
    · refine ⟨fun _ => 1, measurable_const, fun _ => zero_le_one,
        ⟨1, fun _ => by norm_num⟩, fun h => (hm h).elim⟩
  choose ρ hρ hρ₀ hBound hCorr using hEach
  exact ⟨ρ, hρ, hρ₀, hBound, hCorr⟩

/-- The pinned checked Theorem 1.8 supplies one coherent bounded correlation
family for every positive order on the same zero-tilt phase model. -/
theorem exists_phase_bounded_correlation_family (β : ℝ) (hβ : 0 < β) :
    ∃ (S : SineBetaMom.PhaseModel) (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ),
      SineBetaMom.IsPhaseModel S β 0 ∧
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity S (ρ m) := by
  obtain ⟨S, hS⟩ := SineBetaMom.phaseExistence_checked β 0 hβ le_rfl
  obtain ⟨ρ, hρ⟩ := exists_bounded_correlation_family_for_phase β hβ S hS
  exact ⟨S, ρ, hS, hρ⟩

/-- One identified phase model is enough for all factorial covariance identities. -/
theorem exists_rawFactorialClusterIdentity_of_phase_count_law (β : ℝ) (hβ : 0 < β)
    (μ : Measure Configuration) (hStationary : ∀ t : ℝ, μ.map (Configuration.translate t) = μ)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0)
    (hEndpoint : HasRawPhaseCountLaw μ S) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ, HasRawFactorialClusterIdentity μ ρ := by
  obtain ⟨ρ, hρ, hρ₀, hBound, hCorr⟩ := exists_bounded_correlation_family_for_phase β hβ S hS
  exact ⟨ρ, hasRawFactorialClusterIdentity_of_disjoint_rectangles μ hStationary ρ hρ hρ₀ hBound
    (rawDisjointRectangleCorrelation_of_phase_count_law μ S hS ρ hCorr hBound hEndpoint)⟩

/-- After the single raw joint-count endpoint identification, all covariance
identities follow from checked moment-library declarations. -/
theorem exists_rawFactorialClusterIdentity_of_phase_endpoint (β : ℝ) (hβ : 0 < β)
    (μ : Measure Configuration) (hStationary : ∀ t : ℝ, μ.map (Configuration.translate t) = μ)
    (hEndpoint : ∀ S : SineBetaMom.PhaseModel, SineBetaMom.IsPhaseModel S β 0 →
      HasRawPhaseCountLaw μ S) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ, HasRawFactorialClusterIdentity μ ρ := by
  obtain ⟨S, ρ, hS, hρ, hρ₀, hBound, hCorr⟩ := exists_phase_bounded_correlation_family β hβ
  exact ⟨ρ, hasRawFactorialClusterIdentity_of_disjoint_rectangles μ hStationary ρ hρ hρ₀ hBound
    (rawDisjointRectangleCorrelation_of_phase_count_law μ S hS ρ hCorr hBound (hEndpoint S hS))⟩

/-- Scaling a stationary configuration law preserves stationarity. -/
theorem rawScaledMeasure_stationary {P : PointProcess} (hP : IsStationary P)
    (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((P : Measure Configuration).map (Configuration.dilate c hc)).map
      (Configuration.translate t) = (P : Measure Configuration).map (Configuration.dilate c hc) := by
  have hComm : Configuration.translate t ∘ Configuration.dilate c hc =
      Configuration.dilate c hc ∘ Configuration.translate (t/c) := by
    funext γ
    apply Configuration.ext_measure
    change (γ.measure.map (fun x : ℝ => c*x)).map (fun x => x-t) =
      (γ.measure.map (fun x : ℝ => x-t/c)).map (fun x => c*x)
    have hf : Measurable (fun x : ℝ => c*x) := measurable_id.const_mul c
    have hg : Measurable (fun x : ℝ => x-t) := measurable_id.sub_const t
    have hh : Measurable (fun x : ℝ => x-t/c) := measurable_id.sub_const (t/c)
    rw [Measure.map_map hg hf, Measure.map_map hf hh]
    congr 1
    funext x
    dsimp
    field_simp [hc.ne']
  rw [Measure.map_map (Configuration.measurable_translate t) (Configuration.measurable_dilate hc),
    hComm, ← Measure.map_map (Configuration.measurable_dilate hc)
      (Configuration.measurable_translate (t/c)), hP (t/c)]

/-- A joint bounded count-law comparison at raw scale `2π` implies
the factorial cluster identity for the same phase model. -/
theorem sineBeta_exists_rawFactorialClusterIdentity_of_phase_count_law
    (β : ℝ) (hβ : 0 < β) (S : SineBetaMom.PhaseModel)
    (hS : SineBetaMom.IsPhaseModel S β 0)
    (hEndpoint : HasRawPhaseCountLaw
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) S) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      HasRawFactorialClusterIdentity (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) ρ :=
  exists_rawFactorialClusterIdentity_of_phase_count_law β hβ _
    (rawScaledMeasure_stationary ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
      (2*Real.pi) (by positivity)) S hS hEndpoint

end SineBetaTailTriviality

end
