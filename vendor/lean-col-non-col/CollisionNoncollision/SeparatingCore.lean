module

public import CollisionNoncollision.CountCutoffs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Compactness.Lindelof

/-! Countably many continuous members of the actual smooth core separate
every configuration, with no exceptional set or intensity assumption. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Function Topology
open scoped Classical ContDiff ENNReal NNReal

noncomputable section

private theorem exists_finite_carrier_restrict (θ : Configuration) {K : Set ℝ}
    (hK : MeasurableSet K) (hb : Bornology.IsBounded K) :
    ∃ X : Finset ℝ, ∀ᵐ x ∂θ.measure.restrict K, x ∈ X := by
  let η := θ.restrict K hK
  have hf := η.finite_support_of_inside hK (θ.restrict_inside hK) (θ.restrict_fibre hK hb).2
  refine ⟨hf.toFinset, ?_⟩
  have ha : ∀ᵐ x ∂η.measure, x ∈ η.measure.support := Measure.support_mem_ae
  exact ha.mono fun x hx => hf.mem_toFinset.mpr hx

/-- The full multiplicities at singletons determine a locally finite configuration. -/
theorem configuration_eq_of_singletons_eq {θ η : Configuration}
    (h : ∀ x : ℝ, θ.measure {x} = η.measure {x}) : θ = η := by
  apply SineBetaDLR.Configuration.ext_measure
  have hbox (n : ℕ) : θ.measure.restrict (Icc (-(n : ℝ)) n) =
      η.measure.restrict (Icc (-(n : ℝ)) n) := by
    obtain ⟨X, hX⟩ := exists_finite_carrier_restrict θ measurableSet_Icc (Metric.isBounded_Icc _ _)
    obtain ⟨Y, hY⟩ := exists_finite_carrier_restrict η measurableSet_Icc (Metric.isBounded_Icc _ _)
    have hXu : ∀ᵐ x ∂θ.measure.restrict (Icc (-(n : ℝ)) n), x ∈ X ∪ Y :=
      hX.mono fun x hx => Finset.mem_union.mpr (Or.inl hx)
    have hYu : ∀ᵐ x ∂η.measure.restrict (Icc (-(n : ℝ)) n), x ∈ X ∪ Y :=
      hY.mono fun x hx => Finset.mem_union.mpr (Or.inr hx)
    rw [Measure.ae_mem_finset_iff.mp hXu, Measure.ae_mem_finset_iff.mp hYu]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    by_cases hx : x ∈ Icc (-(n : ℝ)) n
    · simp only [Measure.restrict_apply (measurableSet_singleton x), singleton_inter_of_mem hx]
      exact h x
    · simp [Measure.restrict_apply (measurableSet_singleton x), singleton_inter_eq_empty.mpr hx]
  have hcover : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have he := Measure.restrict_iUnion_congr.mpr hbox
  rwa [hcover, Measure.restrict_univ, Measure.restrict_univ] at he

private theorem exists_squared_test_separating {θ η : Configuration} (hne : θ ≠ η) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∫ x, b x * b x ∂θ.measure) ≠ ∫ x, b x * b x ∂η.measure := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, θ.measure {x} ≠ η.measure {x} := by
    by_contra! h
    exact hne (configuration_eq_of_singletons_eq h)
  let K := Icc (x - 1) (x + 1)
  obtain ⟨X, hX⟩ := exists_finite_carrier_restrict θ (K := K) measurableSet_Icc (Metric.isBounded_Icc _ _)
  obtain ⟨Y, hY⟩ := exists_finite_carrier_restrict η (K := K) measurableSet_Icc (Metric.isBounded_Icc _ _)
  let S := X ∪ Y
  let U := Ioo (x - 1) (x + 1) \ (↑(S.erase x) : Set ℝ)
  have hU : IsOpen U := isOpen_Ioo.inter (S.erase x).finite_toSet.isClosed.isOpen_compl
  have hxU : x ∈ U := ⟨⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨b, hbU, hbc, hb, _hb01, hbx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hxU)
  have hvalue (ζ : Configuration)
      (hζ : ∀ᵐ y ∂ζ.measure.restrict K, y ∈ S) :
      (∫ y, b y * b y ∂ζ.measure) = (ζ.measure {x}).toReal := by
    have hζ' : ∀ᵐ y ∂ζ.measure, y ∈ K → y ∈ S :=
      (ae_restrict_iff' measurableSet_Icc).mp hζ
    have heq : (fun y => b y * b y) =ᵐ[ζ.measure] ({x} : Set ℝ).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hζ'] with y hy
      by_cases hyx : y = x
      · subst y
        simp [hbx]
      · have hby : b y = 0 := by
          apply notMem_support.mp
          intro hby
          have hyU := hbU (subset_tsupport b hby)
          have hyK : y ∈ K := Ioo_subset_Icc_self hyU.1
          exact hyU.2 (Finset.mem_erase.mpr ⟨hyx, hy hyK⟩)
        simp [hby, hyx]
    rw [integral_congr_ae heq, integral_indicator (measurableSet_singleton x), setIntegral_const]
    simp [Measure.real]
  refine ⟨b, hb, hbc, ?_⟩
  rw [hvalue θ (hX.mono fun y hy => Finset.mem_union.mpr (Or.inl hy)),
    hvalue η (hY.mono fun y hy => Finset.mem_union.mpr (Or.inr hy))]
  intro he
  apply hx
  calc
    θ.measure {x} = ENNReal.ofReal ((θ.measure {x}).toReal) :=
      (ENNReal.ofReal_toReal (θ.measure_ne_top_of_bounded
        (measurableSet_singleton x) Bornology.isBounded_singleton)).symm
    _ = ENNReal.ofReal ((η.measure {x}).toReal) := congrArg ENNReal.ofReal he
    _ = η.measure {x} := ENNReal.ofReal_toReal (η.measure_ne_top_of_bounded
      (measurableSet_singleton x) Bornology.isBounded_singleton)

private theorem isCore_squared_countPlateau (μ : Law) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) {L : ℝ} (hL : 0 < L) :
    IsCore μ (countCylinder (fun x => b x * b x) (countPlateau L)) := by
  have hdc : Continuous (deriv b) := hb.continuous_deriv (by simp)
  obtain ⟨D, hDb⟩ := hbc.deriv.isCompact.exists_bound_of_continuousOn hdc.continuousOn
  have hD (x : ℝ) : |deriv b x| ≤ max D 0 := by
    by_cases hx : x ∈ tsupport (deriv b)
    · exact (hDb x hx).trans (le_max_left _ _)
    · have he : deriv b x = 0 := notMem_support.mp (fun h => hx (subset_tsupport _ h))
      simp [he]
  obtain ⟨M, hM, hMb⟩ := exists_smoothTransition_deriv_bound
  apply isCore_countPlateau μ (hb.mul hb) hbc.mul_right (fun x => mul_self_nonneg _)
    (C := 4 * (max D 0) ^ 2) (by positivity) _ hM.le hMb hL
  intro x
  have he : deriv (fun x => b x * b x) x = 2 * b x * deriv b x := by
    change deriv (b * b) x = _
    rw [deriv_mul (hb.differentiable (by simp) x) (hb.differentiable (by simp) x)]
    ring
  have hd : deriv b x ^ 2 ≤ (max D 0) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  rw [he]
  nlinarith [mul_nonneg (sq_nonneg (b x)) (sub_nonneg.mpr hd)]

/-- Continuous members of the actual core separate any two configurations,
for every probability reference law. -/
theorem exists_continuous_core_separating (μ : Law) {θ η : Configuration} (hne : θ ≠ η) :
    ∃ g : Core μ, Continuous g.val ∧ g.val θ ≠ g.val η := by
  obtain ⟨b, hb, hbc, hneInt⟩ := exists_squared_test_separating hne
  let A := ∫ x, b x * b x ∂θ.measure
  let B := ∫ x, b x * b x ∂η.measure
  have hA : 0 ≤ A := integral_nonneg fun _ => mul_self_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => mul_self_nonneg _
  let L := (A + B) / 2
  have hL : 0 < L := by dsimp [L]; change A ≠ B at hneInt; rcases hneInt.lt_or_gt with h | h <;> linarith
  let g : Core μ := ⟨countCylinder (fun x => b x * b x) (countPlateau L), isCore_squared_countPlateau μ hb hbc hL⟩
  refine ⟨g, continuous_countCylinder (hb.mul hb).continuous hbc.mul_right (contDiff_countPlateau L).continuous, ?_⟩
  change countPlateau L A ≠ countPlateau L B
  change A ≠ B at hneInt
  rcases hneInt.lt_or_gt with h | h
  · have hz := countPlateau_zero hL (show A ≤ L by dsimp [L]; linarith)
    have hp : 0 < countPlateau L B := Real.smoothTransition.pos_of_pos (by
      have hh : 1 < B / L := (one_lt_div hL).mpr (by dsimp [L]; linarith)
      linarith)
    rw [hz]
    exact hp.ne
  · have hz := countPlateau_zero hL (show B ≤ L by dsimp [L]; linarith)
    have hp : 0 < countPlateau L A := Real.smoothTransition.pos_of_pos (by
      have hh : 1 < A / L := (one_lt_div hL).mpr (by dsimp [L]; linarith)
      linarith)
    rw [hz]
    exact hp.ne'

/-- A countable family of continuous actual-core functions separates all
configurations. The exceptional set can be empty. -/
theorem exists_countable_continuous_core_separating (μ : Law) :
    ∃ g : ℕ → Core μ, (∀ n, Continuous (g n).val) ∧
      ∀ θ η : Configuration, θ ≠ η → ∃ n, (g n).val θ ≠ (g n).val η := by
  let F := {g : Core μ // Continuous g.val}
  let : Nonempty F := ⟨⟨⟨0, isCore_zero μ⟩, continuous_const⟩⟩
  let U (g : F) : Set (Configuration × Configuration) := {p | g.val.val p.1 ≠ g.val.val p.2}
  have hU (g : F) : IsOpen (U g) :=
    isOpen_ne_fun (g.property.comp continuous_fst) (g.property.comp continuous_snd)
  let D : Set (Configuration × Configuration) := {p | p.1 ≠ p.2}
  have hcover : D ⊆ ⋃ g, U g := by
    intro p hp
    obtain ⟨g, hg, hsep⟩ := exists_continuous_core_separating μ hp
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, hsep⟩
  obtain ⟨T, hT, hTc⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U hU hcover
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_subset_range.mp hT
  refine ⟨fun n => (g n).val, fun n => (g n).property, ?_⟩
  intro θ η hne
  obtain ⟨f, hf⟩ := mem_iUnion.mp (hTc (show (θ, η) ∈ D from hne))
  obtain ⟨hfT, hsep⟩ := mem_iUnion.mp hf
  obtain ⟨n, hn⟩ := hg hfT
  refine ⟨n, ?_⟩
  change (g n).val.val θ ≠ (g n).val.val η
  rw [hn]
  exact hsep

/-- Such a separating family also generates the original configuration
sigma-field: its coordinate map is a measurable embedding. -/
theorem measurableEmbedding_core_coordinates {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val)
    (hsep : ∀ θ η : Configuration, θ ≠ η → ∃ n, (g n).val θ ≠ (g n).val η) :
    MeasurableEmbedding (fun θ : Configuration => fun n : ℕ => (g n).val θ) := by
  have hm : Measurable (fun θ : Configuration => fun n : ℕ => (g n).val θ) :=
    measurable_pi_iff.mpr fun n => (hg n).measurable
  apply hm.measurableEmbedding
  intro θ η he
  by_contra hne
  obtain ⟨n, hn⟩ := hsep θ η hne
  exact hn (congrFun he n)

theorem core_coordinates_comap_eq {μ : Law} (g : ℕ → Core μ)
    (hg : ∀ n, Continuous (g n).val)
    (hsep : ∀ θ η : Configuration, θ ≠ η → ∃ n, (g n).val θ ≠ (g n).val η) :
    MeasurableSpace.comap (fun θ : Configuration => fun n : ℕ => (g n).val θ)
      inferInstance = (inferInstance : MeasurableSpace Configuration) :=
  (measurableEmbedding_core_coordinates g hg hsep).comap_eq

end
end CollisionNoncollision

end
