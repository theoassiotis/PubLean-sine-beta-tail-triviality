module

public import SineBetaMom.FinitePermutation
public import SineBetaMom.FiniteCorrelation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- A finite ordered factorial statistic, with the paper's scale `x = Nθ`. -/
noncomputable def finiteFactorialSum {m N : ℕ} (θ : Angles N) (f : Angles m → ℝ) : ℝ :=
  ∑ e : Fin m ↪ Fin N, f (fun i => (N : ℝ) * θ (e i))

/-- The expected ordered factorial measure of the scaled finite ensemble. -/
noncomputable def finiteFactorialMeasure (β : ℝ) (N m : ℕ) : Measure (Angles m) :=
  ∑ e : Fin m ↪ Fin N, (circularLaw β N).map (fun θ : Angles N => fun i => (N : ℝ) * θ (e i))

noncomputable def finiteAngularFactorialMeasure (β : ℝ) (N m : ℕ) : Measure (Angles m) :=
  ∑ e : Fin m ↪ Fin N, (circularLaw β N).map (fun θ : Angles N => θ ∘ e)

private theorem measurable_selectLabels {N m : ℕ} (e : Fin m → Fin N) :
    Measurable (fun θ : Angles N => θ ∘ e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

theorem continuous_finiteFactorialSum {m N : ℕ} {f : Angles m → ℝ} (hf : Continuous f) :
    Continuous (fun θ : Angles N => finiteFactorialSum θ f) := by
  unfold finiteFactorialSum
  refine continuous_finsetSum _ fun e _ => hf.comp (continuous_pi fun i => ?_)
  exact (continuous_apply (e i) : Continuous (fun θ : Angles N => θ (e i))).const_mul (N : ℝ)

private theorem map_selectLabels_eq {β : ℝ} (hβ : 0 ≤ β) {m N : ℕ}
    (e e' : Fin m ↪ Fin N) :
    (circularLaw β N).map (fun θ : Angles N => θ ∘ e) =
      (circularLaw β N).map (fun θ : Angles N => θ ∘ e') := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e' e e'.injective e.injective
  have h := measurePreserving_permuteCircularLaw hβ σ
  have he : (fun θ : Angles N => θ ∘ e) = (fun θ : Angles N => θ ∘ e') ∘ (fun θ => θ ∘ σ) := by
    funext θ i
    change θ (e i) = θ (σ (e' i))
    rw [hσ]
  rw [he, ← Measure.map_map (measurable_selectLabels e') h.measurable, h.map_eq]

private theorem measurePreserving_addCases (m n : ℕ) :
    MeasurePreserving (fun x : Angles m × Angles n =>
      (Fin.addCases x.1 x.2 : Angles (m+n))) ((anglesVolume m).prod (anglesVolume n))
      (anglesVolume (m+n)) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => angleVolume) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => angleVolume))
  unfold anglesVolume
  convert h using 1
  funext x i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      finSumFinEquiv_symm_apply_castAdd, Fin.addCases_left]
    rfl
  · simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      finSumFinEquiv_symm_apply_natAdd, Fin.addCases_right]
    rfl

private theorem marginal_first_coordinates_add {β : ℝ} (hβ : 0 ≤ β) (m n : ℕ) :
    (circularLaw β (m+n)).map (fun θ : Angles (m+n) => fun i : Fin m => θ (i.castAdd n)) =
      (anglesVolume m).withDensity (fun x => ENNReal.ofReal
        ((∫ y : Angles n, circularWeight β (Fin.addCases x y) ∂anglesVolume n) /
          circularZ β (m+n))) := by
  let f (θ : Angles (m+n)) := ENNReal.ofReal (circularWeight β θ / circularZ β (m+n))
  let g (p : Angles m × Angles n) := (Fin.addCases p.1 p.2 : Angles (m+n))
  let l (θ : Angles (m+n)) (i : Fin m) := θ (i.castAdd n)
  have hl : Measurable l := measurable_selectLabels (fun i => i.castAdd n)
  have hF : Measurable f := ((continuous_circularWeight hβ _).measurable.div_const _).ennreal_ofReal
  have hG := measurePreserving_addCases m n
  ext A hA
  change ((anglesVolume (m+n)).withDensity f).map l A = _
  rw [Measure.map_apply hl hA, withDensity_apply _ (hl hA), withDensity_apply _ hA]
  have hpre : g ⁻¹' (l ⁻¹' A) = A ×ˢ (univ : Set (Angles n)) := by
    ext p
    change l (g p) ∈ A ↔ p.1 ∈ A ∧ p.2 ∈ univ
    have hh : l (g p) = p.1 := by funext i; simp [l, g]
    simp [hh]
  calc
    _ = ∫⁻ p in A ×ˢ (univ : Set (Angles n)), f (g p) ∂(anglesVolume m).prod (anglesVolume n) := by
      rw [← hG.setLIntegral_comp_preimage (hl hA) hF, hpre]
    _ = ∫⁻ x in A, ∫⁻ y : Angles n, f (g (x,y)) ∂anglesVolume n ∂anglesVolume m := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact lintegral_prod _ ((hF.comp hG.measurable).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro x
      let w (y : Angles n) := circularWeight β (Fin.addCases x y) / circularZ β (m+n)
      have hw : Integrable w (anglesVolume n) := by
        apply integrable_anglesVolume_of_continuous
        apply Continuous.div_const
        apply (continuous_circularWeight hβ _).comp
        refine continuous_pi (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)
        · simpa only [Fin.addCases_left] using (continuous_const : Continuous (fun _ : Angles n => x j))
        · simpa only [Fin.addCases_right] using (continuous_apply j : Continuous (fun y : Angles n => y j))
      have hw0 : 0 ≤ᵐ[anglesVolume n] w := ae_of_all _ fun y =>
        div_nonneg (circularWeight_nonneg ..) (circularZ_pos hβ _).le
      change (∫⁻ y, ENNReal.ofReal (w y) ∂anglesVolume n) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hw hw0, integral_div]

private theorem marginal_first_coordinates_of_add_eq {β : ℝ} (hβ : 0 ≤ β) {N m n : ℕ}
    (hN : m+n = N) (hm : m ≤ N) :
    (circularLaw β N).map (fun θ : Angles N => fun j : Fin m => θ (Fin.castLE hm j)) =
      (anglesVolume m).withDensity (fun x => ENNReal.ofReal
        ((∫ y : Angles n, circularWeight β (Fin.addCases x y) ∂anglesVolume n) / circularZ β N)) := by
  subst N
  exact marginal_first_coordinates_add hβ m n

private theorem cardinal_label_embeddings {N m : ℕ} (hm : m ≤ N) :
    (Fintype.card (Fin m ↪ Fin N) : ℝ) = correlationCombinatorialFactor N m := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, correlationCombinatorialFactor]
  have hn := Nat.factorial_mul_descFactorial hm
  apply (eq_div_iff (by positivity : ((N-m).factorial : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast hn

/-- The periodic finite density is the labelled factorial marginal in radians. -/
theorem finiteAngularFactorialMeasure_eq_withDensity {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) (hm : m ≤ N) :
    finiteAngularFactorialMeasure β N m =
      (anglesVolume m).withDensity (fun x => ENNReal.ofReal (finiteCorrelationPeriodic β N m x)) := by
  unfold finiteAngularFactorialMeasure
  let e : Fin m ↪ Fin N := Fin.castLEEmb hm
  simp_rw [map_selectLabels_eq hβ _ e, Finset.sum_const, Finset.card_univ]
  have hmap : (circularLaw β N).map (fun θ : Angles N => θ ∘ e) =
      (anglesVolume m).withDensity (fun x => ENNReal.ofReal
        ((∫ y : Angles (N-m), circularWeight β (Fin.addCases x y) ∂anglesVolume (N-m)) /
          circularZ β N)) := by
    exact marginal_first_coordinates_of_add_eq hβ (Nat.add_sub_of_le hm) hm
  rw [hmap, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    cardinal_label_embeddings hm, finiteCorrelationPeriodic]
  congr 1
  ring

theorem measurable_finiteCorrelationPeriodic {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) :
    Measurable (finiteCorrelationPeriodic β N m) := by
  let n := N-m
  let g (p : Angles m × Angles n) := (Fin.addCases p.1 p.2 : Angles (m+n))
  have h : Measurable (fun p : Angles m × Angles n => circularWeight β (g p)) :=
    (continuous_circularWeight hβ _).measurable.comp (measurePreserving_addCases m n).measurable
  exact (h.stronglyMeasurable.integral_prod_right' (ν := anglesVolume n)).measurable.const_mul _

private theorem map_angularFactorial_scale (β : ℝ) (N m : ℕ) :
    (finiteAngularFactorialMeasure β N m).map (fun x : Angles m => (N : ℝ) • x) =
      finiteFactorialMeasure β N m := by
  have hm : Measurable (fun x : Angles m => (N : ℝ) • x) := measurable_const_smul _
  unfold finiteAngularFactorialMeasure finiteFactorialMeasure
  rw [Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_map hm (measurable_selectLabels e)]
  rfl

private theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (e : X ≃ᵐ Y) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, setLIntegral_map hA (hf.comp e.symm.measurable) e.measurable]
  apply lintegral_congr
  intro x
  simp

/-- The chart density is the Radon–Nikodym density of the scaled finite
factorial measure. The Jacobian is (N^{-m}) and the density is zero outside the chart. -/
theorem finiteFactorialMeasure_eq_withDensity {β : ℝ} (hβ : 0 ≤ β) {N m : ℕ}
    (hN : 0 < N) (hm : m ≤ N) :
    finiteFactorialMeasure β N m =
      volume.withDensity (fun x => ENNReal.ofReal (finiteScaledCorrelation β N m x)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let e : Angles m ≃ᵐ Angles m := MeasurableEquiv.smul₀ (N : ℝ) hNr.ne'
  let f (x : Angles m) := ENNReal.ofReal (finiteCorrelationPeriodic β N m x)
  let c := ENNReal.ofReal ((N : ℝ)^(-(m : ℝ)))
  let A := Set.pi univ (fun _ : Fin m => angleInterval)
  let B := Set.pi univ (fun _ : Fin m => spatialInterval N)
  have hf : Measurable f := (measurable_finiteCorrelationPeriodic hβ N m).ennreal_ofReal
  have hB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico
  have hAB : e ⁻¹' B = A := by
    ext x
    simp only [mem_preimage, B, A, e, MeasurableEquiv.coe_smul₀, Set.mem_pi, mem_univ, forall_true_left,
      spatialInterval, angleInterval, mem_Ico, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i
      exact ⟨(mul_le_mul_iff_of_pos_left hNr).mp (by simpa only [mul_comm] using (h i).1),
        (mul_lt_mul_iff_of_pos_left hNr).mp (by simpa only [mul_comm] using (h i).2)⟩
    · intro h i
      exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (h i).1 hNr.le,
        by simpa only [mul_comm] using mul_lt_mul_of_pos_left (h i).2 hNr⟩
  have hJac : Measure.map e (volume : Measure (Angles m)) = c • volume := by
    change Measure.map ((N : ℝ) • ·) (volume : Measure (Angles m)) = c • volume
    rw [Measure.map_addHaar_smul volume hNr.ne', Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    dsimp [c]
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNr.le _)), Real.rpow_neg hNr.le, Real.rpow_natCast]
  have hInv (x : Angles m) : e.symm x = fun i => x i / (N : ℝ) := by
    funext i
    change (N : ℝ)⁻¹ * x i = _
    simp [div_eq_mul_inv, mul_comm]
  rw [← map_angularFactorial_scale, finiteAngularFactorialMeasure_eq_withDensity hβ N m hm]
  change ((anglesVolume m).withDensity f).map e = _
  rw [map_withDensity_equiv _ e hf, anglesVolume_eq_restrict]
  change ((volume.restrict A).map e).withDensity (f ∘ e.symm) = _
  rw [← hAB, ← Measure.restrict_map e.measurable hB, hJac, Measure.restrict_smul,
    withDensity_smul_measure, ← withDensity_indicator hB,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  change c * B.indicator (f ∘ e.symm) x = ENNReal.ofReal (B.indicator
    (fun y => (N : ℝ)^(-(m : ℝ))*finiteCorrelationPeriodic β N m (fun i => y i / (N : ℝ))) x)
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, Function.comp_apply, hInv]
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg hNr.le _)).symm
  · simp [hx]

/-- Integrating an ordered factorial statistic agrees with integration
against the expected factorial measure. -/
theorem integral_finiteFactorialSum {β : ℝ} {N m : ℕ} {f : Angles m → ℝ} (hf : Measurable f)
    (hfi : ∀ e : Fin m ↪ Fin N,
      Integrable (fun θ : Angles N => f (fun i => (N : ℝ) * θ (e i))) (circularLaw β N)) :
    (∫ θ, finiteFactorialSum θ f ∂circularLaw β N) = ∫ x, f x ∂finiteFactorialMeasure β N m := by
  let g (e : Fin m ↪ Fin N) (θ : Angles N) : Angles m := fun i => (N : ℝ)*θ (e i)
  have hg (e : Fin m ↪ Fin N) : Measurable (g e) :=
    Measurable.of_eval fun i => (measurable_pi_apply (e i)).const_mul _
  unfold finiteFactorialMeasure finiteFactorialSum
  rw [integral_finsetSum _ (fun e _ => hfi e), integral_finsetSum_measure (fun e _ =>
    (integrable_map_measure hf.aestronglyMeasurable (hg e).aemeasurable).mpr (hfi e))]
  apply Finset.sum_congr rfl
  intro e _
  exact (integral_map (hg e).aemeasurable hf.aestronglyMeasurable).symm

theorem finiteCorrelationPeriodic_perm (β : ℝ) (N m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Angles m) :
    finiteCorrelationPeriodic β N m (x ∘ σ) = finiteCorrelationPeriodic β N m x := by
  unfold finiteCorrelationPeriodic
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  rw [circularWeight_addCases, circularWeight_addCases, circularWeight_perm]
  congr 1
  exact Equiv.prod_comp σ (fun j => ‖characteristic θ (unitPoint (x j))‖ ^ β)

theorem finiteScaledCorrelation_perm (β : ℝ) (N m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Angles m) :
    finiteScaledCorrelation β N m (x ∘ σ) = finiteScaledCorrelation β N m x := by
  let A := Set.pi Set.univ fun _ : Fin m => spatialInterval N
  have hA : x ∘ σ ∈ A ↔ x ∈ A := by
    simp only [A, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  unfold finiteScaledCorrelation
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem (hA.mpr hx), Set.indicator_of_mem hx]
    exact congrArg ((N : ℝ)^(-(m : ℝ)) * ·)
      (finiteCorrelationPeriodic_perm β N m σ (fun j => x j / (N : ℝ)))
  · rw [Set.indicator_of_notMem (fun h => hx (hA.mp h)), Set.indicator_of_notMem hx]

end SineBetaMom

end
