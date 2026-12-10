module

public import SineBetaMom.ModifiedVerblunsky
public import SineBetaMom.SpectralWeightGammaEvaluation

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

private def takePrefix {N k : ℕ} (h : k ≤ N) (α : Fin N → ℂ) : Fin k → ℂ :=
  fun i => α (i.castLE h)

private theorem measurable_takePrefix {N k : ℕ} (h : k ≤ N) :
    Measurable (takePrefix h : (Fin N → ℂ) → (Fin k → ℂ)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private def triangularTransform
    (F : (k : ℕ) → (Fin k → ℂ) → ℂ → ℂ) {N : ℕ} (α : Fin N → ℂ) (j : Fin N) : ℂ :=
  F j.val (takePrefix j.isLt.le α) (α j)

private theorem measurable_triangularTransform
    (F : (k : ℕ) → (Fin k → ℂ) → ℂ → ℂ)
    (hF : ∀ k, Measurable (Function.uncurry (F k))) (N : ℕ) :
    Measurable (triangularTransform F (N := N)) := by
  apply Measurable.of_eval
  intro j
  exact (hF j.val).comp ((measurable_takePrefix j.isLt.le).prodMk (measurable_pi_apply j))

private theorem finPiSplitLast_measurePreserving {n : ℕ} (μ : Fin (n+1) → Measure ℂ)
    [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving
      (fun x : Fin (n+1) → ℂ => ((fun j : Fin n => x j.castSucc), x (Fin.last n)))
      (Measure.pi μ) ((Measure.pi (fun j : Fin n => μ j.castSucc)).prod (μ (Fin.last n))) := by
  have h := (Measure.measurePreserving_swap
      (μ := μ (Fin.last n)) (ν := Measure.pi fun j : Fin n => μ ((Fin.last n).succAbove j))).comp
    (measurePreserving_piFinSuccAbove μ (Fin.last n))
  convert h using 1
  · funext x
    ext
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
    · rfl
  · simp

private theorem measurePreserving_triangularTransform
    (F : (k : ℕ) → (Fin k → ℂ) → ℂ → ℂ)
    (hF : ∀ k, Measurable (Function.uncurry (F k))) {N : ℕ}
    (μ : Fin N → Measure ℂ) [∀ j, IsProbabilityMeasure (μ j)]
    (hPres : ∀ (j : Fin N) (p : Fin j.val → ℂ), MeasurePreserving (F j.val p) (μ j) (μ j)) :
    MeasurePreserving (triangularTransform F) (Measure.pi μ) (Measure.pi μ) := by
  induction N with
  | zero =>
      have hEq : triangularTransform F (N := 0) = id := Subsingleton.elim _ _
      rw [hEq]
      exact MeasurePreserving.id _
  | succ n ih =>
      let ν (j : Fin n) := μ j.castSucc
      let η := μ (Fin.last n)
      let S (x : Fin (n + 1) → ℂ) : (Fin n → ℂ) × ℂ :=
        ((fun i => x i.castSucc), x (Fin.last n))
      let (j : Fin n) : IsProbabilityMeasure (ν j) := inferInstanceAs (IsProbabilityMeasure (μ j.castSucc))
      have hSplit : MeasurePreserving S (Measure.pi μ) ((Measure.pi ν).prod η) :=
        finPiSplitLast_measurePreserving μ
      have hInv : MeasurableEmbedding S := by
        let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) (Fin.last n)).trans
          MeasurableEquiv.prodComm
        have he : (e : (Fin (n+1) → ℂ) → (Fin n → ℂ) × ℂ) = S := by
          funext x
          apply Prod.ext
          · funext i
            simp [e, S, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init]
          · rfl
        rw [← he]
        exact e.measurableEmbedding
      have hPrefix : MeasurePreserving (triangularTransform F) (Measure.pi ν) (Measure.pi ν) :=
        ih ν (fun j p => hPres j.castSucc p)
      have hSkew :=
        hPrefix.skew_product (hF n) (Filter.Eventually.of_forall (fun p => (hPres (Fin.last n) p).map_eq))
      have hEq : S ∘ triangularTransform F =
          (fun p : (Fin n → ℂ) × ℂ => (triangularTransform F p.1, F n p.1 p.2)) ∘ S := by
        funext α
        apply Prod.ext
        · funext i
          rfl
        · rfl
      refine ⟨measurable_triangularTransform F hF _, hInv.map_injective ?_⟩
      rw [Measure.map_map hSplit.measurable (measurable_triangularTransform F hF _),
        hEq, ← Measure.map_map hSkew.measurable hSplit.measurable, hSplit.map_eq, hSkew.map_eq]

private theorem measurePreserving_star_uniformUnitPoint :
    MeasurePreserving (star : ℂ → ℂ) uniformUnitPoint uniformUnitPoint := by
  have h := measurePreserving_neg_uniformAngle
  have hF := continuous_unitPoint.measurable
  have hS : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  refine ⟨hS, ?_⟩
  rw [uniformUnitPoint, Measure.map_map hS hF]
  have hEq : star ∘ unitPoint = unitPoint ∘ (fun θ : ℝ => -θ) := by
    funext θ
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
    rw [← Complex.exp_conj]
    simp [Complex.conj_I, neg_mul, mul_neg]
  rw [hEq, ← Measure.map_map hF h.measurable, h.map_eq]

private theorem measurePreserving_mul_verblunskyLaw (β : ℝ) (hβ : 0 < β) (j : ℕ)
    {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => z * u) (verblunskyLaw β j) (verblunskyLaw β j) := by
  have hU : unitPoint u.arg = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  refine ⟨measurable_id.mul_const u, ?_⟩
  rw [← hU, verblunskyLaw_map_mul_unitPoint β hβ j]

/-- The finite disk and unit boundary coefficient laws in their original
descending order, separated by the last index. -/
noncomputable def finiteVerblunskyLaw (β : ℝ) {n : ℕ} (j : Fin (n + 1)) : Measure ℂ :=
  if j.val < n then verblunskyLaw β (n - 1 - j.val) else uniformUnitPoint

theorem finiteVerblunskyLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (j : Fin (n+1)) : IsProbabilityMeasure (finiteVerblunskyLaw β j) := by
  unfold finiteVerblunskyLaw
  split
  · exact verblunskyLaw_isProbabilityMeasure hβ _
  · infer_instance

theorem measurePreserving_spectralGammaEvaluationCoefficients {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (fun (p : (Fin n → ℂ) × ℂ) => Fin.snoc p.1 p.2)
      ((Measure.pi fun j : Fin n => verblunskyLaw β (n-j.val-1)).prod uniformUnitPoint)
      (Measure.pi (fun j : Fin (n+1) => finiteVerblunskyLaw β j)) := by
  let μ (j : Fin (n+1)) := finiteVerblunskyLaw β j
  let (j : Fin (n+1)) : IsProbabilityMeasure (μ j) := finiteVerblunskyLaw_isProbabilityMeasure hβ j
  have hSplit := finPiSplitLast_measurePreserving μ
  have hEq₁ (j : Fin n) : μ j.castSucc = verblunskyLaw β (n-j.val-1) := by
    have hIndex : n - 1 - j.val = n - j.val - 1 := by omega
    simp [μ, finiteVerblunskyLaw, j.isLt, hIndex]
  have hEq₂ : μ (Fin.last n) = uniformUnitPoint := by
    simp [μ, finiteVerblunskyLaw]
  simp only [hEq₁, hEq₂] at hSplit
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) (Fin.last n)).trans
    MeasurableEquiv.prodComm
  have he : (e : (Fin (n+1) → ℂ) → (Fin n → ℂ) × ℂ) =
      (fun x => ((fun j : Fin n => x j.castSucc), x (Fin.last n))) := by
    funext x
    apply Prod.ext
    · funext i
      simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init]
    · rfl
  have hInv : (e.symm : (Fin n → ℂ) × ℂ → (Fin (n+1) → ℂ)) = fun p => Fin.snoc p.1 p.2 := by
    funext p
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hInv]
  apply MeasurePreserving.symm
  rwa [he]

/-- Deformation preserves the product of the independent isotropic laws.
Each modified coefficient only rotates and conjugates the next input. -/
theorem measurePreserving_modifiedVerblunsky {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving
      (fun (α : Fin (n+1) → ℂ) (j : Fin (n+1)) => modifiedVerblunsky (extendSzegoCoefficients α) j.val)
      (Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j)
      (Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j) := by
  let μ (j : Fin (n+1)) := finiteVerblunskyLaw β j
  let (j : Fin (n+1)) : IsProbabilityMeasure (μ j) := finiteVerblunskyLaw_isProbabilityMeasure hβ j
  let F (k : ℕ) (p : Fin k → ℂ) (x : ℂ) :=
    star x * modificationRotation (extendSzegoCoefficients p) k
  have hF (k : ℕ) : Measurable (Function.uncurry (F k)) :=
    (continuous_star.measurable.comp measurable_snd).mul
      ((measurable_modificationRotation k).comp ((measurable_extendSzegoCoefficients k).comp measurable_fst))
  have hP (j : Fin (n+1)) (p : Fin j.val → ℂ) : MeasurePreserving (F j.val p) (μ j) (μ j) := by
    have hu := norm_modificationRotation (extendSzegoCoefficients p) j.val
    unfold μ finiteVerblunskyLaw
    split
    · exact (measurePreserving_mul_verblunskyLaw β hβ _ hu).comp
        (measurePreserving_star_verblunskyLaw β hβ _)
    · exact (measurePreserving_uniformUnitPoint_mul hu).comp measurePreserving_star_uniformUnitPoint
  have h := measurePreserving_triangularTransform F hF μ hP
  convert h using 1
  funext α j
  have hPrefix : szegoPair (extendSzegoCoefficients α) 1 j.val =
      szegoPair (extendSzegoCoefficients (takePrefix j.isLt.le α)) 1 j.val := by
    apply szegoPair_eq_of_prefix
    intro k hk
    simp [extendSzegoCoefficients, takePrefix, hk, hk.trans j.isLt]
  have hRot : modificationRotation (extendSzegoCoefficients α) j.val =
      modificationRotation (extendSzegoCoefficients (takePrefix j.isLt.le α)) j.val := by
    unfold modificationRotation
    rw [show szegoPhi (extendSzegoCoefficients α) j.val 1 =
      szegoPhi (extendSzegoCoefficients (takePrefix j.isLt.le α)) j.val 1 from congrArg Prod.fst hPrefix,
      show szegoRev (extendSzegoCoefficients α) j.val 1 =
      szegoRev (extendSzegoCoefficients (takePrefix j.isLt.le α)) j.val 1 from congrArg Prod.snd hPrefix]
  simp only [triangularTransform, F, modifiedVerblunsky, hRot, extendSzegoCoefficients,
    dite_eq_left j.isLt]

end SineBetaMom

end
