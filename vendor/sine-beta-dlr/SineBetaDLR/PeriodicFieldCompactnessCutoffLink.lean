module

public import SineBetaDLR.PeriodicFieldCompactnessDivergence
public import SineBetaDLR.PeriodicFieldCompactnessAnnular

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal BigOperators InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

local instance periodicFieldCutoffLink_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

private theorem periodicFieldCell_zero_shift_bound (j : ℤ) (X : Plane)
    (hX : X ∈ periodicFieldCell 0) : |X 0 + (j : ℝ)| ≤ |(j : ℝ)| + 1 := by
  have hx : 0 ≤ X 0 ∧ X 0 < 1 := by simpa [periodicFieldCell] using hX
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hx.1]; linarith [hx.2])

private theorem memLp_periodicAnnularCellCorrection {α η : ℝ} (hα : 0 < α) (hαη : α ≤ η)
    (γ : Configuration) (j : ℤ) :
    MemLp (fun X => cutoffCorrection γ η (X + onAxis (j : ℝ)) -
        cutoffCorrection γ α (X + onAxis (j : ℝ))) 2 (volume.restrict (periodicFieldCell 0)) :=
  memLp_cutoffCorrection_sub_shift hα hαη γ (measurableSet_periodicFieldCell 0)
    (periodicFieldCell_zero_shift_bound j)

@[no_expose] def periodicAnnularCellCorrection {α η : ℝ} (hα : 0 < α) (hαη : α ≤ η)
    (γ : Configuration) (j : ℤ) : PeriodicFieldCellL2 :=
  (memLp_periodicAnnularCellCorrection hα hαη γ j).toLp
    (fun X => cutoffCorrection γ η (X + onAxis (j : ℝ)) - cutoffCorrection γ α (X + onAxis (j : ℝ)))

theorem periodicAnnularCellCorrection_ae {α η : ℝ} (hα : 0 < α) (hαη : α ≤ η)
    (γ : Configuration) (j : ℤ) :
    (periodicAnnularCellCorrection hα hαη γ j : Plane → Plane) =ᵐ[volume.restrict (periodicFieldCell 0)]
      fun X => cutoffCorrection γ η (X + onAxis (j : ℝ)) - cutoffCorrection γ α (X + onAxis (j : ℝ)) :=
  (memLp_periodicAnnularCellCorrection hα hαη γ j).coeFn_toLp

theorem continuous_periodicAnnularCellPairing {α η : ℝ} (hα : 0 < α) (hαη : α ≤ η)
    (j : ℤ) (v : PeriodicFieldCellL2) :
    Continuous (fun γ : Configuration => hilbertWeakEmbedding (periodicAnnularCellCorrection hα hαη γ j) v) := by
  have h := continuous_cutoffCorrection_sub_shift_pairing hα hαη
    (measurableSet_periodicFieldCell 0) (periodicFieldCell_zero_shift_bound j) v
  apply h.congr
  intro γ
  change _ = ⟪periodicAnnularCellCorrection hα hαη γ j, v⟫_ℝ
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [periodicAnnularCellCorrection_ae hα hαη γ j] with X hX
  rw [hX]

/-- The field at a smaller cutoff differs from the reference cutoff by the
same annular correction of the common configuration. -/
def PeriodicFieldCutoffLink (α η : ℝ) (k : ℕ) (z : PeriodicFieldSample) : Prop :=
  (fun X => periodicTruncatedFieldOfCode k (z,X)) =ᵐ[volume]
    fun X => periodicTruncatedFieldOfCode 0 (z,X) +
      (cutoffCorrection z.1 η X - cutoffCorrection z.1 α X)

theorem measurableSet_periodicFieldCutoffLink (α η : ℝ) (k : ℕ) :
    MeasurableSet {z | PeriodicFieldCutoffLink α η k z} := by
  let A : Set (PeriodicFieldSample × Plane) := {p | periodicTruncatedFieldOfCode k p =
      periodicTruncatedFieldOfCode 0 p + (cutoffCorrection p.1.1 η p.2 - cutoffCorrection p.1.1 α p.2)}
  have hCorr (δ : ℝ) : Measurable
      (fun p : PeriodicFieldSample × Plane => cutoffCorrection p.1.1 δ p.2) :=
    (measurable_cutoffCorrection δ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_periodicTruncatedFieldOfCode k)
    ((measurable_periodicTruncatedFieldOfCode 0).add ((hCorr η).sub (hCorr α)))
  have hm : Measurable (fun z : PeriodicFieldSample => (volume : Measure Plane) (Prod.mk z ⁻¹' Aᶜ)) :=
    measurable_measure_prodMk_left hA.compl
  convert measurableSet_eq_fun hm (measurable_const (a := (0 : ℝ≥0∞))) using 1
  ext z
  exact mem_ae_iff

theorem periodicFieldSampleLaw_ae_cutoffLink {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (Γ : Ω → Configuration) (hΓ : Measurable Γ)
    (F : ℕ → Ω × Plane → Plane) (hF : ∀ k, Measurable (F k))
    (hL : ∀ k (j : ℤ) ω, MemLp (fun X => F k (ω, X + onAxis (j : ℝ)))
      2 (volume.restrict (periodicFieldCell 0))) (α η : ℝ) (k : ℕ)
    (hLK : ∀ᵐ ω ∂μ.toMeasure, (fun X => F k (ω,X)) =ᵐ[volume] fun X => F 0 (ω,X) +
      (cutoffCorrection (Γ ω) η X - cutoffCorrection (Γ ω) α X)) :
    ∀ᵐ z ∂(periodicFieldSampleLaw F hL μ Γ).toMeasure, PeriodicFieldCutoffLink α η k z := by
  apply (ae_map_iff (measurable_periodicFieldSampleCode F hL hΓ hF).aemeasurable
    (measurableSet_periodicFieldCutoffLink α η k)).mpr
  filter_upwards [hLK] with ω hω
  exact (periodicTruncatedFieldOfCode_sample_ae F hL Γ ω k).trans
    (hω.trans ((periodicTruncatedFieldOfCode_sample_ae F hL Γ ω 0).symm.add EventuallyEq.rfl))

theorem periodicFieldCutoffLink_iff_rows {α η : ℝ} (hα : 0 < α) (hαη : α ≤ η)
    (k : ℕ) (z : PeriodicFieldSample) :
    PeriodicFieldCutoffLink α η k z ↔ ∀ j : ℤ,
      (hilbertWeakCoordinateDecode (z.2 (k,j)) : PeriodicFieldCellL2) -
        hilbertWeakCoordinateDecode (z.2 (0,j)) = periodicAnnularCellCorrection hα hαη z.1 j := by
  let u (k' : ℕ) (j : ℤ) : PeriodicFieldCellL2 := hilbertWeakCoordinateDecode (z.2 (k',j))
  have hRow (k' : ℕ) (j : ℤ) : (fun X => periodicTruncatedFieldOfCode k'
      (z, X + onAxis (j : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)] u k' j := by
    exact periodicFieldOfRows_shift (u k') j
  constructor
  · intro h j
    apply Lp.ext
    have hS := (measurePreserving_periodicFieldCell_shift j).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae (s := periodicFieldCell j) h)
    filter_upwards [hS, hRow k j, hRow 0 j, Lp.coeFn_sub (u k j) (u 0 j),
      periodicAnnularCellCorrection_ae hα hαη z.1 j] with X hX hkX h0X hSub hAnn
    change periodicTruncatedFieldOfCode k (z, X + onAxis (j : ℝ)) =
      periodicTruncatedFieldOfCode 0 (z, X + onAxis (j : ℝ)) +
        (cutoffCorrection z.1 η (X + onAxis (j : ℝ)) - cutoffCorrection z.1 α (X + onAxis (j : ℝ))) at hX
    change ((u k j - u 0 j : PeriodicFieldCellL2) : Plane → Plane) X =
      periodicAnnularCellCorrection hα hαη z.1 j X
    rw [hSub, hAnn]
    change u k j X - u 0 j X =
      cutoffCorrection z.1 η (X + onAxis (j : ℝ)) - cutoffCorrection z.1 α (X + onAxis (j : ℝ))
    rw [← hkX, ← h0X, hX]
    abel
  · intro h
    apply ae_eq_of_ae_eq_recentered_cells
    intro j
    filter_upwards [hRow k j, hRow 0 j, Lp.coeFn_sub (u k j) (u 0 j),
      periodicAnnularCellCorrection_ae hα hαη z.1 j] with X hkX h0X hSub hAnn
    have hEq := congrArg (fun f : PeriodicFieldCellL2 => f X) (h j)
    change ((u k j - u 0 j : PeriodicFieldCellL2) : Plane → Plane) X =
      periodicAnnularCellCorrection hα hαη z.1 j X at hEq
    rw [hSub, hAnn] at hEq
    change u k j X - u 0 j X =
      cutoffCorrection z.1 η (X + onAxis (j : ℝ)) - cutoffCorrection z.1 α (X + onAxis (j : ℝ)) at hEq
    rw [hkX, h0X, ← hEq]
    abel

/-- Each pair of cutoff fields in the joint limit represents the same
original field after the prescribed corrections. -/
theorem ae_periodicFieldCutoffLink_of_tendsto
    {P : ℕ → ProbabilityMeasure PeriodicFieldSample} {Q : ProbabilityMeasure PeriodicFieldSample}
    (h : Tendsto P atTop (𝓝 Q)) (B : PeriodicFieldCoordinateIndex → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 i) ∂(P n).toMeasure) ≤ B i)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hεle : ∀ k, ε k ≤ ε 0) (k : ℕ)
    (hLK : ∀ n, ∀ᵐ z ∂(P n).toMeasure, PeriodicFieldCutoffLink (ε k) (ε 0) k z) :
    ∀ᵐ z ∂Q.toMeasure, PeriodicFieldCutoffLink (ε k) (ε 0) k z := by
  by_cases hk : k = 0
  · subst k
    exact Eventually.of_forall fun z => Eventually.of_forall fun X => by simp
  have hTest (j : ℤ) (m : ℕ) : ∀ᵐ z ∂Q.toMeasure,
      hilbertWeakEmbedding ((hilbertWeakCoordinateDecode (z.2 (k,j)) : PeriodicFieldCellL2) -
        hilbertWeakCoordinateDecode (z.2 (0,j))) (denseSeq PeriodicFieldCellL2 m) =
      hilbertWeakEmbedding (periodicAnnularCellCorrection (hε k) (hεle k) z.1 j)
        (denseSeq PeriodicFieldCellL2 m) := by
    let d := denseSeq PeriodicFieldCellL2 m
    let T : Finset PeriodicFieldCoordinateIndex := {(k,j), (0,j)}
    let v (i : PeriodicFieldCoordinateIndex) : PeriodicFieldCellL2 :=
      if i = (k,j) then d else -d
    have hsum (z : PeriodicFieldSample) :
        (∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i)) (v i)) =
          hilbertWeakEmbedding ((hilbertWeakCoordinateDecode (z.2 (k,j)) : PeriodicFieldCellL2) -
            hilbertWeakCoordinateDecode (z.2 (0,j))) d := by
      have hkj : (k,j) ∉ ({(0,j)} : Finset PeriodicFieldCoordinateIndex) := by simp [hk]
      simp only [T, Finset.sum_insert hkj, Finset.sum_singleton, v, ite_true,
        Prod.mk.injEq, Ne.symm hk, false_and, ite_false]
      change ⟪(hilbertWeakCoordinateDecode (z.2 (k,j)) : PeriodicFieldCellL2), d⟫_ℝ +
          ⟪(hilbertWeakCoordinateDecode (z.2 (0,j)) : PeriodicFieldCellL2), -d⟫_ℝ =
        ⟪(hilbertWeakCoordinateDecode (z.2 (k,j)) : PeriodicFieldCellL2) -
          hilbertWeakCoordinateDecode (z.2 (0,j)), d⟫_ℝ
      rw [inner_neg_right, inner_sub_left, sub_eq_add_neg]
    have hEq := ae_configuration_hilbertCoordinate_pairing_eq_of_tendsto h B hB hInt T v
      (continuous_periodicAnnularCellPairing (hε k) (hεle k) j d)
      (fun n => (hLK n).mono fun z hz => by
        rw [hsum, (periodicFieldCutoffLink_iff_rows (hε k) (hεle k) k z).mp hz j])
    filter_upwards [hEq] with z hz
    exact (hsum z).symm.trans hz.symm
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hTest j)] with z hz
  apply (periodicFieldCutoffLink_iff_rows (hε k) (hεle k) k z).mpr
  intro j
  apply injective_hilbertWeakCoordinates
  funext m
  exact hz j m

end

end SineBetaDLR

end
