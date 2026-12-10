module

public import SineBetaMom.DiracResolventProbabilityFiniteMark
public import SineBetaMom.FiniteJacobiDiracLaw
public import SineBetaMom.FiniteJacobiDiracTracePath

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private def cjEnvelopeSourceRow {n : ℕ} (a : Fin (n+1) → ℝ × ℝ) :
    (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (fun j => (a j.castSucc).1, fun j => (a j).2)

private theorem cjSourceHeight_step {n k : ℕ} (a : Fin (n+1) → ℝ × ℝ)
    (hPos : ∀ j : Fin n, 0 < (a j.castSucc).1)
    (hTerm : (a (Fin.last n)).1 = 0) (hk : k < n+1) :
    cjHorizontalSourceHeight (cjEnvelopeSourceRow a).1 (k+1) =
      (a ⟨k,hk⟩).1 * cjHorizontalSourceHeight (cjEnvelopeSourceRow a).1 k := by
  by_cases h : k < n
  · let j : Fin n := ⟨k,h⟩
    have hStep := cjVerticalProduct_succ h (fun _ (u : ℝ) => |u|) (cjEnvelopeSourceRow a).1
    change cjVerticalY (k+1) (cjEnvelopeSourceRow a).1 =
      cjVerticalY k (cjEnvelopeSourceRow a).1 * |(a j.castSucc).1| at hStep
    rw [abs_of_pos (hPos j)] at hStep
    have hIdx : j.castSucc = ⟨k, hk⟩ := rfl
    simpa only [cjHorizontalSourceHeight, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h),
      hIdx, mul_comm] using hStep
  · have he : k = n := by omega
    subst k
    have hEq : (⟨n,hk⟩ : Fin (n+1)) = Fin.last n := rfl
    rw [hEq, hTerm, zero_mul, cjHorizontalSourceHeight_endpoint]

private theorem finiteJacobiCoordinateWalk_eq_cjSourceRow {n : ℕ}
    (a : Fin (n+1) → ℝ × ℝ) (hPos : ∀ j : Fin n, 0 < (a j.castSucc).1)
    (hTerm : (a (Fin.last n)).1 = 0) :
    ∀ k ≤ n+1, finiteJacobiCoordinateWalk (extendFiniteJacobiCoordinates a) k =
      (cjHorizontalSourceX (cjEnvelopeSourceRow a) k,
        cjHorizontalSourceHeight (cjEnvelopeSourceRow a).1 k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [finiteJacobiCoordinateWalk, cjHorizontalSourceHeight, cjVerticalY, cjVerticalPrefixIndices]
  | succ k ih =>
    intro hk
    have hk' : k < n+1 := hk
    rw [finiteJacobiCoordinateWalk, ih hk'.le, extendFiniteJacobiCoordinates, dite_eq_left hk']
    apply Prod.ext
    · rw [cjHorizontalSourceX_succ hk', cjSourceHeight_step a hPos hTerm hk']
      change _ = _ + (a ⟨k,hk'⟩).2 * (_ + (a ⟨k,hk'⟩).1 * _)
      ring
    · exact (cjSourceHeight_step a hPos hTerm hk').symm

private theorem ae_cjFiniteHyperbolic_support {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ a ∂(Measure.pi fun j : Fin (n+1) => finiteCJHyperbolicLaw β δ j),
      (∀ j : Fin n, 0 < (a j.castSucc).1) ∧ (a (Fin.last n)).1 = 0 := by
  let (j : Fin (n+1)) : IsProbabilityMeasure (finiteCJHyperbolicLaw β δ j) :=
    finiteCJHyperbolicLaw_isProbabilityMeasure hβ hδ j
  have hFst (j : Fin (n+1)) : MeasurePreserving Prod.fst
      (finiteCJHyperbolicLaw β δ j) (cjHorizontalVerticalCoordinateLaw β δ j) := by
    rw [finiteCJHyperbolicLaw_eq_horizontal_product]
    let _ : IsProbabilityMeasure (cjPearsonLaw (cjHorizontalPearsonShape β δ j)) :=
      cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)
    exact measurePreserving_fst
  have hPos (j : Fin n) : ∀ᵐ p ∂finiteCJHyperbolicLaw β δ j.castSucc, 0 < p.1 := by
    apply (hFst j.castSucc).quasiMeasurePreserving.ae
    rw [cjHorizontalVerticalCoordinateLaw, ite_eq_left (show j.castSucc.val < n from j.isLt)]
    exact ae_cjBetaPrime_pos _ _
  have hTerm : ∀ᵐ p ∂finiteCJHyperbolicLaw β δ (Fin.last n), p.1 = 0 := by
    have hz : ∀ᵐ x ∂cjHorizontalVerticalCoordinateLaw β δ (Fin.last n), x = 0 := by
      simp [cjHorizontalVerticalCoordinateLaw]
    exact (hFst (Fin.last n)).quasiMeasurePreserving.ae hz
  exact (ae_all_iff.mpr fun j => Measure.tendsto_eval_ae_ae.eventually (hPos j)).and
    (Measure.tendsto_eval_ae_ae.eventually hTerm)

private noncomputable def cjEnvelopeRawRow {n : ℕ} (p : SpectralGammaSource n) :
    (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  cjEnvelopeSourceRow (fun j => cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val))

private theorem ae_cjEnvelopeRawRow_coordinates {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n,
      let P := finiteJacobiDiracPath (spectralRawModifiedVerblunsky p) (n+1)
      let Q := cjHorizontalSourceDiracPath (cjEnvelopeRawRow p)
      (∀ t ∈ Ico (0 : ℝ) 1, P.x t = Q.x t ∧ P.y t = Q.y t) ∧ P.endpoint = Q.endpoint := by
  have hSupp := ((measurePreserving_spectralRawCJHyperbolicCoordinates hβ hδ n).quasiMeasurePreserving.ae
    (ae_cjFiniteHyperbolic_support hβ hδ n))
  filter_upwards [ae_jacobiGammaRaw_walk_eq_coordinateWalk hβ hδ n, hSupp] with p hw hp
  let a : Fin (n+1) → ℝ × ℝ := fun j =>
    cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val)
  have hWalk (k : ℕ) (hk : k ≤ n+1) :=
    (hw k hk).trans (finiteJacobiCoordinateWalk_eq_cjSourceRow a hp.1 hp.2 k hk)
  constructor
  · intro t ht
    have hCell : finiteJacobiCellIndex (n+1) t = cjVerticalStepIndex n t :=
      finiteJacobiCellIndex_eq_floor (Nat.succ_pos n) ht
    let k := cjVerticalStepIndex n t
    have hk : k ≤ n := cjVerticalStepIndex_le ht.1 ht.2
    have h := hWalk k (hk.trans (Nat.le_succ n))
    simp only [finiteJacobiDiracPath, hCell, cjHorizontalSourceDiracPath, cjVerticalStepY]
    exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans (ite_eq_left hk)⟩
  · exact congrArg Prod.fst (hWalk (n+1) le_rfl)

/-- Measurability of the physical-time staircase and endpoint on the exact raw
finite Jacobi parameter space. -/
theorem measurable_jacobiGammaRawDiracPath (n : ℕ) :
    let P (p : SpectralGammaSource n) := finiteJacobiDiracPath (spectralRawModifiedVerblunsky p) (n+1)
    Measurable (fun w : SpectralGammaSource n × ℝ => (P w.1).x w.2) ∧
    Measurable (fun w : SpectralGammaSource n × ℝ => (P w.1).y w.2) ∧
    Measurable (fun p : SpectralGammaSource n => (P p).endpoint) := by
  have hAffine k : Measurable (fun a : SpectralGammaSource n =>
      cjAffineIncrement (spectralRawModifiedVerblunsky a k)) :=
    (measurable_const.mul (measurable_spectralRawModifiedVerblunsky k)).div
      (measurable_const.sub (measurable_spectralRawModifiedVerblunsky k))
  have hWalk (k : ℕ) : Measurable (fun a : SpectralGammaSource n =>
      finiteJacobiWalk (spectralRawModifiedVerblunsky a) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hW := Complex.continuous_re.measurable.comp (hAffine k)
      have hV := (Complex.continuous_im.measurable.comp (hAffine k)).neg
      exact (ih.fst.add (hV.mul ih.snd)).prodMk ((measurable_const.add hW).mul ih.snd)
  have hJoint : Measurable (fun w : SpectralGammaSource n × ℕ =>
      finiteJacobiWalk (spectralRawModifiedVerblunsky w.1) w.2) :=
    measurable_from_prod_countable_left hWalk
  have hStep := hJoint.comp (measurable_fst.prodMk
    ((measurable_finiteJacobiCellIndex (n+1)).comp (measurable_snd : Measurable
      (Prod.snd : SpectralGammaSource n × ℝ → ℝ))))
  exact ⟨hStep.fst, hStep.snd, (hWalk (n+1)).fst⟩

/-- The matching positive, uniformly tight marks on one coupling of the
actual finite Jacobi walks, with the terminal circle step included. -/
theorem exists_measurable_cjRawEnvelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hεc : ε < hyperbolicDecayRate β δ)
    {row : (n : ℕ) → Ω → SpectralGammaSource n}
    (hRow : ∀ n, MeasurePreserving (row n) μ (jacobiGammaRawSourceLaw β δ n)) :
    ∃ mark : ℕ → Ω → ℝ, (∀ n, Measurable (mark n)) ∧
      (∀ᵐ ω ∂μ, ∀ n, 0 < mark n ω ∧
        DiracPathBounds (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1))
          (n+1) (hyperbolicDecayRate β δ-ε) (hyperbolicDecayRate β δ+ε)
          (hyperbolicDecayRate β δ-ε) (mark n ω)) ∧
      (∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ n, μ {ω | R < mark n ω} ≤ η) := by
  have hRows (n : ℕ) : MeasurePreserving (fun ω => cjEnvelopeRawRow (row n ω))
      μ (cjHorizontalSourceLaw β δ n) :=
    (measurePreserving_spectralRawCJHorizontalSource hβ hδ n).comp (hRow n)
  obtain ⟨hm, hb, ht⟩ := cjDiracSourceMark_of_measurePreserving_rows hβ hδ hε hεc hRows
  have hAlign := ae_all_iff.mpr fun n => (hRow n).quasiMeasurePreserving.ae
    (ae_cjEnvelopeRawRow_coordinates hβ hδ n)
  refine ⟨fun n ω => cjDiracSourceMark β δ ε n (cjEnvelopeRawRow (row n ω)), hm, ?_, ht⟩
  filter_upwards [hb, hAlign] with ω hbω ha n
  obtain ⟨hp, hB⟩ := hbω n
  refine ⟨hp, ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · rw [(ha n).1 t ht |>.2]
    exact hB.lower t ht
  · rw [(ha n).1 t ht |>.2]
    exact hB.upper t ht
  · rw [(ha n).1 t ht |>.1, (ha n).2]
    exact hB.right t ht

end SineBetaMom

end
