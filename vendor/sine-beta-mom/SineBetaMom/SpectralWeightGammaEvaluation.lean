module

public import SineBetaMom.SpectralWeightGammaOrdered
public import SineBetaMom.KillipNenciuTransport
public import SineBetaMom.FiniteOPUCChart
public import SineBetaMom.KNChartVolume

@[expose] public section

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set

namespace SineBetaMom

private def spectralGammaReverseIndex (n : ℕ) : Fin n ≃ ↥(Finset.range n) where
  toFun i := ⟨n - i.val - 1, Finset.mem_range.mpr (by omega)⟩
  invFun i := ⟨n - i.val - 1, by have := Finset.mem_range.mp i.property; omega⟩
  left_inv i := Fin.ext (by simp only; omega)
  right_inv i := Subtype.ext (by have := Finset.mem_range.mp i.property; simp only; omega)

/-- Reading the first n independent coordinates in reverse order gives the
finite product of descending Verblunsky disk laws. -/
theorem measurePreserving_reverseFiniteVerblunsky (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (fun s : ℕ → ℂ => fun j : Fin n => s (n - j.val - 1))
      (verblunskySequence β hβ)
      (Measure.pi fun j : Fin n => verblunskyLaw β (n - j.val - 1)) := by
  let _ (j : ℕ) : IsProbabilityMeasure (verblunskyLaw β j) := verblunskyLaw_isProbabilityMeasure hβ j
  let I := Finset.range n
  have hRestr : MeasurePreserving I.restrict (verblunskySequence β hβ)
      (Measure.pi fun j : I => verblunskyLaw β j) := by
    refine ⟨measurable_restrict _, ?_⟩
    exact Measure.infinitePi_map_restrict (verblunskyLaw β)
  have hReindex := measurePreserving_piCongrLeft (fun j : I => verblunskyLaw β j)
    (spectralGammaReverseIndex n)
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ℂ) (spectralGammaReverseIndex n)
  convert (MeasurePreserving.symm E hReindex).comp hRestr using 1
  · funext s j
    change s (n - j.val - 1) = (Equiv.piCongrLeft (fun _ : I => ℂ) (spectralGammaReverseIndex n)).symm
      (I.restrict s) j
    simp [Finset.restrict_def, spectralGammaReverseIndex]
  · rfl

/-- The target chart's disk coordinates and terminal point, omitting total mass. -/
noncomputable def spectralGammaTargetCoefficients {n : ℕ} (p : SpectralGammaTarget n) :
    (Fin n → ℂ) × ℂ :=
  (p.2.1, unitPoint p.2.2)

theorem measurePreserving_spectralGammaTargetCoefficients {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (spectralGammaTargetCoefficients (n := n)) (spectralGammaTargetLaw β n)
      ((Measure.pi fun j : Fin n => verblunskyLaw β (n - j.val - 1)).prod uniformUnitPoint) := by
  let G := gammaMeasure ((n + 1 : ℕ) * (β / 2)) 1
  let _ : IsProbabilityMeasure G :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) (half_pos hβ)) zero_lt_one
  let W := Measure.pi (fun j : Fin n => verblunskyLaw β (n - j.val - 1))
  let _ (j : Fin n) : IsProbabilityMeasure (verblunskyLaw β (n - j.val - 1)) :=
    verblunskyLaw_isProbabilityMeasure hβ _
  let _ : IsProbabilityMeasure W := by unfold W; infer_instance
  have hPhase : MeasurePreserving unitPoint uniformAngle uniformUnitPoint :=
    ⟨continuous_unitPoint.measurable, rfl⟩
  have hProject : MeasurePreserving Prod.snd (spectralGammaTargetLaw β n) (W.prod uniformAngle) :=
    measurePreserving_snd
  exact ((MeasurePreserving.id W).prod hPhase).comp hProject

/-- The finite disk coefficients are followed by the terminal coefficient. -/
def spectralGammaEvaluationSequence {n : ℕ} (q : (Fin n → ℂ) × ℂ) (j : ℕ) : ℂ :=
  if hj : j < n then q.1 ⟨j, hj⟩ else q.2

theorem measurable_spectralGammaEvaluationSequence (n : ℕ) :
    Measurable (spectralGammaEvaluationSequence (n := n)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < n
  · simpa only [spectralGammaEvaluationSequence, dite_eq_left hj, Function.comp_def] using
      ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp measurable_fst :
        Measurable fun q : (Fin n → ℂ) × ℂ => q.1 ⟨j, hj⟩)
  · simpa only [spectralGammaEvaluationSequence, dite_eq_right hj] using
      (measurable_snd : Measurable fun q : (Fin n → ℂ) × ℂ => q.2)

noncomputable def spectralGammaMonicEvaluation {n m : ℕ} (x : Fin m → ℝ)
    (q : (Fin n → ℂ) × ℂ) (i : Fin m) : ℂ :=
  szegoPhi (spectralGammaEvaluationSequence q) (n + 1) (unitPoint (x i))

theorem measurable_spectralGammaMonicEvaluation {n m : ℕ} (x : Fin m → ℝ) :
    Measurable (spectralGammaMonicEvaluation (n := n) x) := by
  apply Measurable.of_eval
  intro i
  have h := (measurable_szegoPair_past (n + 1) (unitPoint (x i))).mono
    (verblunskyPast_le _) le_rfl
  exact h.fst.comp (measurable_spectralGammaEvaluationSequence n)

/-- Evaluate the rank n+1 monic polynomial on the ambient target law.
The total weight does not enter the monic recurrence. -/
noncomputable def spectralGammaTargetMonicEvaluation {n m : ℕ} (x : Fin m → ℝ)
    (p : SpectralGammaTarget n) : Fin m → ℂ :=
  spectralGammaMonicEvaluation x (spectralGammaTargetCoefficients p)

theorem measurable_spectralGammaTargetMonicEvaluation {n m : ℕ} (x : Fin m → ℝ) :
    Measurable (spectralGammaTargetMonicEvaluation (n := n) x) :=
  measurable_spectralGammaMonicEvaluation x |>.comp
    (((measurable_fst.comp measurable_snd : Measurable (fun p : SpectralGammaTarget n => p.2.1))).prodMk
      (continuous_unitPoint.measurable.comp (measurable_snd.comp measurable_snd)))

/-- The ambient chart produces exactly the monic evaluation law used on
the coefficient side of Killip–Nenciu Theorem 1. -/
theorem identDistrib_spectralGammaTargetMonicEvaluation (β : ℝ) (hβ : 0 < β)
    (n : ℕ) {m : ℕ} (x : Fin m → ℝ) :
    IdentDistrib (spectralGammaTargetMonicEvaluation (n := n) x)
      (fun s : (ℕ → ℂ) × ℂ => fun i =>
        szegoPhi (fun j => if j < (n + 1) - 1 then s.1 ((n + 1) - 2 - j) else s.2)
          (n + 1) (unitPoint (x i)))
      (spectralGammaTargetLaw β n) (szegoLaw β hβ) := by
  let G := spectralGammaMonicEvaluation (n := n) x
  let R (s : (ℕ → ℂ) × ℂ) : (Fin n → ℂ) × ℂ := (fun j => s.1 (n - j.val - 1), s.2)
  let ν := (Measure.pi fun j : Fin n => verblunskyLaw β (n - j.val - 1)).prod uniformUnitPoint
  have hInv : G ∘ R = fun (s : (ℕ → ℂ) × ℂ) (i : Fin m) =>
      szegoPhi (fun j => if j < (n + 1) - 1 then s.1 ((n + 1) - 2 - j) else s.2)
        (n + 1) (unitPoint (x i)) := by
    funext s i
    change szegoPhi (spectralGammaEvaluationSequence (R s)) (n + 1) (unitPoint (x i)) = _
    congr 1
    funext j
    have hN : (n + 1) - 1 = n := by omega
    by_cases hj : j < n
    · simpa [R, spectralGammaEvaluationSequence, hN, hj] using
        congrArg s.1 (Nat.sub_right_comm n j 1)
    · simp [R, spectralGammaEvaluationSequence, hN, hj]
  rw [← hInv]
  have hG : Measurable G := measurable_spectralGammaMonicEvaluation x
  have hTar := measurePreserving_spectralGammaTargetCoefficients hβ n
  let _ (j : Fin n) : IsProbabilityMeasure (verblunskyLaw β (n - j.val - 1)) :=
    verblunskyLaw_isProbabilityMeasure hβ _
  have hR : MeasurePreserving R (szegoLaw β hβ) ν :=
    (measurePreserving_reverseFiniteVerblunsky β hβ n).prod (MeasurePreserving.id _)
  refine ⟨(hG.comp hTar.measurable).aemeasurable, (hG.comp hR.measurable).aemeasurable, ?_⟩
  change ((spectralGammaTargetLaw β n).map (G ∘ spectralGammaTargetCoefficients)) =
    (szegoLaw β hβ).map (G ∘ R)
  rw [← Measure.map_map hG hTar.measurable, ← Measure.map_map hG hR.measurable, hTar.map_eq, hR.map_eq]

/-- A measure-preserving ambient chart and its monic polynomial identity
suffice for the rank n+1 case of the precise KN evaluation law. -/
theorem identDistrib_circularMonic_of_spectralGammaChart {β : ℝ} (hβ : 0 < β) {n : ℕ}
    {F : SpectralGammaSource n → SpectralGammaTarget n}
    (hF : MeasurePreserving F (spectralGammaOrderedSourceLaw β n) (spectralGammaTargetLaw β n))
    (hPolynomial : ∀ᵐ p ∂spectralGammaOrderedSourceLaw β n, ∀ z : ℂ,
      (∏ j, (z - unitPoint (p.1 j))) =
        szegoPhi (spectralGammaEvaluationSequence (spectralGammaTargetCoefficients (F p))) (n + 1) z)
    {m : ℕ} (x : Fin m → ℝ) :
    IdentDistrib (fun θ : Angles (n + 1) => fun i => ∏ j, (unitPoint (x i) - unitPoint (θ j)))
      (fun s : (ℕ → ℂ) × ℂ => fun i =>
        szegoPhi (fun j => if j < (n + 1) - 1 then s.1 ((n + 1) - 2 - j) else s.2)
          (n + 1) (unitPoint (x i)))
      (circularLaw β (n + 1)) (szegoLaw β hβ) := by
  let G (θ : Angles (n + 1)) (i : Fin m) := ∏ j, (unitPoint (x i) - unitPoint (θ j))
  let H := spectralGammaTargetMonicEvaluation (n := n) x
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_prod _ fun j _ =>
      measurable_const.sub (continuous_unitPoint.measurable.comp (measurable_pi_apply j))
  have hH : Measurable H := measurable_spectralGammaTargetMonicEvaluation x
  let _ : IsProbabilityMeasure (spectralGammaRawWeightLaw (β / 2) (n + 1)) :=
    spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) _
  have hProjection : MeasurePreserving Prod.fst (spectralGammaRawSourceLaw β n) (circularLaw β (n + 1)) :=
    measurePreserving_fst
  have hInvariance (σ : Equiv.Perm (Fin (n + 1))) (p : SpectralGammaSource n) :
      (G ∘ Prod.fst) (permuteSpectralGammaSource σ p) = (G ∘ Prod.fst) p := by
    funext i
    exact Equiv.prod_comp σ (fun j => unitPoint (x i) - unitPoint (p.1 j))
  have hGChart : (G ∘ Prod.fst) =ᵐ[spectralGammaOrderedSourceLaw β n] H ∘ F := by
    filter_upwards [hPolynomial] with p hp
    funext i
    exact hp (unitPoint (x i))
  have hGH : IdentDistrib G H (circularLaw β (n + 1)) (spectralGammaTargetLaw β n) := by
    refine ⟨hG.aemeasurable, hH.aemeasurable, ?_⟩
    calc
      _ = (spectralGammaRawSourceLaw β n).map (G ∘ Prod.fst) := by
        rw [← Measure.map_map hG hProjection.measurable, hProjection.map_eq]
      _ = (spectralGammaOrderedSourceLaw β n).map (G ∘ Prod.fst) :=
        map_spectralGammaRawSourceLaw_eq_ordered hβ n (hG.comp measurable_fst) hInvariance
      _ = (spectralGammaOrderedSourceLaw β n).map (H ∘ F) := Measure.map_congr hGChart
      _ = _ := by rw [← Measure.map_map hH hF.measurable, hF.map_eq]
  exact hGH.trans (identDistrib_spectralGammaTargetMonicEvaluation β hβ n x)

/-- The concrete ambient chart preserves the monic polynomial on the full
ordered source domain, including the terminal-argument endpoint. -/
theorem spectralGammaChart_monic_eval {n : ℕ} {p : SpectralGammaSource n}
    (hp : p ∈ spectralGammaOrderedSourceDomain n) (z : ℂ) :
    (∏ j, (z - unitPoint (p.1 j))) = szegoPhi
      (spectralGammaEvaluationSequence (spectralGammaTargetCoefficients
        (knCoefficientCoordinateEquiv n (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))))
      (n + 1) z := by
  let u := (knPhysicalCoordinateEquiv n).symm p
  let v := knSpectralToCoefficient u
  have hp' : (knChartAngle u, knChartWeight u) = p := by
    rw [← knPhysicalCoordinateEquiv_apply]
    exact (knPhysicalCoordinateEquiv n).apply_symm_apply p
  have hθ : knChartAngle u = p.1 := congrArg Prod.fst hp'
  have hw : knChartWeight u = p.2 := congrArg Prod.snd hp'
  have hu : u ∈ knSortedSpectralChart n := by
    change (∀ j, 0 < knChartWeight u j) ∧
      (∀ j, knChartAngle u j ∈ Ioo (-Real.pi) Real.pi) ∧ StrictMono (knChartAngle u)
    rw [hθ, hw]
    exact ⟨fun j => hp.2 j (mem_univ j), hp.1.2, hp.1.1⟩
  have he : spectralGammaEvaluationSequence
      (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n v)) = knChartCoefficient v := by
    funext j
    rw [knCoefficientCoordinateEquiv_apply]
    by_cases hj : j < n
    · simp only [spectralGammaTargetCoefficients, spectralGammaEvaluationSequence, dite_eq_left hj]
    · simp [spectralGammaTargetCoefficients, spectralGammaEvaluationSequence, knChartCoefficient, hj]
  have hPair := szegoPolynomialPair_agree (α := knChartCoefficient v) (γ := knChartVerblunsky u)
    (k := n + 1) (fun j hj => knChartCoefficient_of_spectral_eq u hu.1
      (knSortedSpectralChart_node_injective hu) (by omega))
  have hEval := congrArg (fun P : ℂ[X] × ℂ[X] => P.1.eval z) hPair
  have hPhi (a : ℕ → ℂ) : (szegoPolynomialPair a (n + 1)).1.eval z = szegoPhi a (n + 1) z :=
    congrArg Prod.fst (szegoPolynomialPair_eval a z (n + 1))
  change _ = szegoPhi (spectralGammaEvaluationSequence
    (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n v))) (n + 1) z
  rw [he, ← hPhi, hEval, hPhi]
  change _ = szegoPhi (finiteVerblunsky (knChartNode u) (knChartWeight u)) (n + 1) z
  rw [← finiteOPUCPolynomial_eval,
    finiteOPUCPolynomial_terminal (Nat.succ_pos _) (knChartNode_norm u)
      (knSortedSpectralChart_node_injective hu) hu.1]
  simp only [eval_prod, eval_sub, eval_X, eval_C, knChartNode, hθ]

theorem ae_spectralGammaChart_monic_eval (β : ℝ) (n : ℕ) :
    ∀ᵐ p ∂spectralGammaOrderedSourceLaw β n, ∀ z : ℂ,
      (∏ j, (z - unitPoint (p.1 j))) = szegoPhi
        (spectralGammaEvaluationSequence (spectralGammaTargetCoefficients
          (knCoefficientCoordinateEquiv n (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))))
        (n + 1) z := by
  have hDomain : ∀ᵐ p ∂spectralGammaOrderedSourceLaw β n, p ∈ spectralGammaOrderedSourceDomain n := by
    rw [spectralGammaOrderedSourceLaw, spectralGammaOrderedSourceVolume_eq_restrict]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_spectralGammaOrderedSourceDomain n).measurableSet)
  exact hDomain.mono fun _ hp => spectralGammaChart_monic_eval hp

/-- For the concrete chart, only the probability pushforward is needed to
deduce the exact all-rank monic evaluation statement. -/
theorem killipNenciuMonicFiniteEvaluations_of_spectralGammaChart
    (hPush : ∀ (β : ℝ), 0 < β → ∀ n : ℕ,
      MeasurePreserving (fun p : SpectralGammaSource n =>
        knCoefficientCoordinateEquiv n (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))
        (spectralGammaOrderedSourceLaw β n) (spectralGammaTargetLaw β n)) :
    KillipNenciuMonicFiniteEvaluations := by
  intro β hβ N hN m x
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact identDistrib_circularMonic_of_spectralGammaChart hβ (hPush β hβ n)
    (ae_spectralGammaChart_monic_eval β n) x

end SineBetaMom

end
