module

public import SineBetaDLR.DLRWindowDescentTower
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Canonical DLR on arbitrary bounded Borel windows from cofinal intervals -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SineBetaDLR
noncomputable section

/-- The exact windowwise clause of Definition 2.2, with the exterior and
observed count in the completed conditioning sigma-field. -/
def CanonicalDLRAt (β : ℝ) (P : PointProcess) (Λ : Window) : Prop :=
  ∃ (A : Set Configuration) (K : Configuration → Measure Configuration),
    UniversallyMeasurable A ∧ (∀ᵐ γ ∂(P : Measure Configuration), γ ∈ A) ∧
    (∀ γ, IsProbabilityMeasure (K γ) ∧ K γ (Configuration.Inside Λ.carrier)ᶜ = 0) ∧
    (∀ s : Set Configuration, MeasurableSet s →
      @Measurable Configuration ℝ≥0∞ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ))
        inferInstance (fun γ => K γ s)) ∧
    (∀ γ ∈ A, ∃ M : Configuration → ℝ,
      IsMoveLimit Λ γ M ∧ 0 < partition β Λ γ M ∧ partition β Λ γ M < ⊤ ∧
        K γ = canonicalGibbs β Λ γ M) ∧
    (∀ F : Configuration → ℝ, Measurable F → Bornology.IsBounded (range F) →
      (∫ γ, F γ ∂(P : Measure Configuration)) =
        ∫ γ, (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ)
          ∂(P : Measure Configuration))

theorem canonicalDLR_iff_at_windows (β : ℝ) (P : PointProcess) :
    CanonicalDLR β P ↔ 0 < β ∧ ∀ Λ : Window, CanonicalDLRAt β P Λ := Iff.rfl

private theorem integral_windowDescentFullKernel_comp {β : ℝ} {Λ : Window}
    {r : ℕ → Configuration} {P : PointProcess} {F : Configuration → ℝ}
    (hF : Measurable F) (hBound : Bornology.IsBounded (range F)) :
    (∫ γ, F γ ∂(windowDescentFullKernel β Λ r ∘ₘ (P : Measure Configuration))) =
      ∫ γ, (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂windowDescentInteriorKernel β Λ r γ) ∂(P : Measure Configuration) := by
  let κ := windowDescentFullKernel β Λ r
  let μ := (P : Measure Configuration)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hBound
  have hInt : Integrable F (κ ∘ₘ μ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun γ => hC _ (mem_range_self γ))
  have hComp : (∫ γ, F γ ∂(κ ∘ₘ μ)) = ∫ γ, (∫ y, F y ∂κ γ) ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hInt
  have hEach (γ : Configuration) : (∫ y, F y ∂κ γ) =
      ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂windowDescentInteriorKernel β Λ r γ := by
    have hMap : Measurable (fun η : Configuration => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :=
      Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
    change (∫ y, F y ∂windowDescentFullKernel β Λ r γ) = _
    rw [windowDescentFullKernel_apply, integral_map_of_stronglyMeasurable hMap hF.stronglyMeasurable]
  exact hComp.trans (integral_congr_ae (ae_of_all _ hEach))

private theorem measurable_windowDescentInteriorKernel_canonicalSigma (β : ℝ) (P : PointProcess)
    (Λ : Window) (r : ℕ → Configuration) {s : Set Configuration} (hs : MeasurableSet s) :
    @Measurable Configuration ℝ≥0∞ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ))
      inferInstance (fun γ => windowDescentInteriorKernel β Λ r γ s) := by
  have hm : @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
      (fun γ => windowDescentInteriorKernel β Λ r γ s) := by
    rw [canonicalSigma_eq_comap_exteriorCountDatum]
    exact ((exteriorCountGibbsKernel β Λ r).measurable_coe hs).comp
      (comap_measurable (exteriorCountDatum Λ))
  exact hm.mono le_eventuallyMeasurableSpace le_rfl

/-- To verify Definition 2.2 at a window, it suffices to establish the uniform
move limits almost surely and invariance of the Borel resampling kernel. The
admissible set can be chosen Borel, with no measurable witness selection. -/
theorem canonicalDLRAt_of_move_and_invariance {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    {Λ : Window} {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (hMove : ∀ᵐ γ ∂(P : Measure Configuration), ∃ M, IsMoveLimit Λ γ M)
    (hInv : windowDescentFullKernel β Λ r ∘ₘ (P : Measure Configuration) =
      (P : Measure Configuration)) : CanonicalDLRAt β P Λ := by
  let μ := (P : Measure Configuration)
  let bad : Set Configuration := {γ | ¬∃ M, IsMoveLimit Λ γ M}
  let A := (toMeasurable μ bad)ᶜ
  let K := windowDescentInteriorKernel β Λ r
  have hBad : μ bad = 0 := by simpa only [bad, ae_iff] using hMove
  have hA : MeasurableSet A := (measurableSet_toMeasurable μ bad).compl
  have hPA : ∀ᵐ γ ∂μ, γ ∈ A := by
    change μ Aᶜ = 0
    simp [A, hBad]
  refine ⟨A, K, fun _ => hA.nullMeasurableSet, hPA, ?_, ?_, ?_, ?_⟩
  · intro γ
    have hInside : ∀ᵐ η ∂K γ, η ∈ Configuration.Inside Λ.carrier :=
      (ae_windowDescentInteriorKernel_fibre β Λ hr γ).mono (fun _ hη => hη.1)
    exact ⟨inferInstance, hInside⟩
  · intro s hs
    exact measurable_windowDescentInteriorKernel_canonicalSigma β P Λ r hs
  · intro γ hγ
    have hGood : ∃ M, IsMoveLimit Λ γ M := by
      by_contra hNot
      exact hγ (subset_toMeasurable μ bad hNot)
    obtain ⟨M, hM⟩ := hGood
    obtain ⟨hZ₀, hZTop⟩ := hM.windowDescent_partition_pos_lt_top hβ
    exact ⟨M, hM, hZ₀, hZTop, hM.windowDescentInteriorKernel_eq hZ₀ hZTop hr⟩
  · intro F hF hBound
    have h := integral_windowDescentFullKernel_comp (β := β) (Λ := Λ) (r := r) (P := P) hF hBound
    rwa [hInv] at h

private theorem windowDescentFullKernel_invariant_of_dlrAt {β : ℝ} {P : PointProcess}
    {Λ : Window} (hDLR : CanonicalDLRAt β P Λ) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) :
    windowDescentFullKernel β Λ r ∘ₘ (P : Measure Configuration) = (P : Measure Configuration) := by
  rcases hDLR with ⟨A, K, _hA, hPA, _hK, _hKm, hAK, hResample⟩
  have hAE : K =ᵐ[(P : Measure Configuration)] windowDescentInteriorKernel β Λ r := by
    filter_upwards [hPA] with γ hγ
    obtain ⟨M, hM, hZ₀, hZTop, hKG⟩ := hAK γ hγ
    exact hKG.trans (hM.windowDescentInteriorKernel_eq hZ₀ hZTop hr).symm
  ext s hs
  let F : Configuration → ℝ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have hBound : Bornology.IsBounded (range F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro y ⟨γ, rfl⟩
    by_cases hγ : γ ∈ s <;> simp [F, hγ]
  have h := hResample F hF hBound
  have hEqInner : (fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ)
      =ᵐ[(P : Measure Configuration)]
      (fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂windowDescentInteriorKernel β Λ r γ) := by
    filter_upwards [hAE] with γ hγ
    rw [hγ]
  rw [integral_congr_ae hEqInner, ← integral_windowDescentFullKernel_comp hF hBound] at h
  have hReal : ((windowDescentFullKernel β Λ r ∘ₘ (P : Measure Configuration)) s).toReal =
      ((P : Measure Configuration) s).toReal := by
    simpa [F, integral_indicator hs, setIntegral_const, Measure.real] using h.symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hReal

/-- Canonical DLR descends from any enclosing bounded window to a nested
positive-volume Borel window. The smaller Gibbs update retains its own count,
and the proof only uses the exact enclosing-window clause of Definition 2.2. -/
theorem CanonicalDLRAt.windowDescent {β : ℝ} (hβ : 0 < β) {P : PointProcess} {S U : Window}
    (hSU : S.carrier ⊆ U.carrier) (hU : CanonicalDLRAt β P U) : CanonicalDLRAt β P S := by
  obtain ⟨rS, hrS⟩ := exists_simple_fibre_reference S
  obtain ⟨rU, hrU⟩ := exists_simple_fibre_reference U
  let κ := windowDescentFullKernel β S rS
  let ρ := windowDescentFullKernel β U rU
  let μ := (P : Measure Configuration)
  have hUinv : ρ ∘ₘ μ = μ := windowDescentFullKernel_invariant_of_dlrAt hU (fun j => (hrU j).1)
  rcases hU with ⟨A, KU, _hA, hPA, _hKU, _hKUm, hAKU, _hResample⟩
  have hTower : (fun γ => (κ ∘ₖ ρ) γ) =ᵐ[μ] (fun γ => ρ γ) := by
    filter_upwards [hPA] with γ hγ
    obtain ⟨M, hM, _, _, _⟩ := hAKU γ hγ
    exact windowDescent_nestedKernel_apply hβ hSU hM (fun j => (hrS j).1) (fun j => (hrU j).1)
  have hInv : κ ∘ₘ μ = μ := calc
    _ = κ ∘ₘ (ρ ∘ₘ μ) := by rw [hUinv]
    _ = (κ ∘ₖ ρ) ∘ₘ μ := Measure.comp_assoc
    _ = ρ ∘ₘ μ := Measure.comp_congr hTower
    _ = μ := hUinv
  have hMove : ∀ᵐ γ ∂μ, ∃ G, IsMoveLimit S γ G := by
    filter_upwards [hPA] with γ hγ
    obtain ⟨M, hM, _, _, _⟩ := hAKU γ hγ
    exact hM.exists_windowDescent hSU
  exact canonicalDLRAt_of_move_and_invariance hβ (fun j => (hrS j).1) hMove hInv

                                                                             
                                                        
theorem canonicalDLR_of_cofinal_windows {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    (h : ∀ S : Window, ∃ U : Window, S.carrier ⊆ U.carrier ∧ CanonicalDLRAt β P U) :
    CanonicalDLR β P := by
  refine ⟨hβ, fun S => ?_⟩
  obtain ⟨U, hSU, hU⟩ := h S
  exact hU.windowDescent hβ hSU

/-- Centered positive closed intervals exhausting the line are sufficient
for Lemma 2.9's arbitrary-window requirement. -/
theorem canonicalDLR_of_simplicityWindows {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    (h : ∀ m : ℕ, CanonicalDLRAt β P (simplicityWindow m)) : CanonicalDLR β P := by
  apply canonicalDLR_of_cofinal_windows hβ
  intro S
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp S.bounded
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨simplicityWindow m, ?_, h m⟩
  intro x hx
  have hb : |x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
  change -((m : ℝ) + 1) ≤ x ∧ x ≤ (m : ℝ) + 1
  constructor <;> linarith [abs_le.mp hb]

end
end SineBetaDLR
end
