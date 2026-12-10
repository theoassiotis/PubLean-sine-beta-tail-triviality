module

public import SineBetaDLR.SortedCircularVolume
public import SineBetaDLR.CyclicGapAffineVolume

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

@[simp] theorem gapFromHead_castSucc (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    gapFromHead d x i.castSucc = x i := Fin.snoc_castSucc _ _ i

@[simp] theorem gapFromHead_last (d : ℕ) (x : Fin d → ℝ) :
    gapFromHead d x (Fin.last d) = (d + 1 : ℕ) - ∑ i, x i := Fin.snoc_last _ _

@[simp] theorem sum_gapFromHead (d : ℕ) (x : Fin d → ℝ) :
    ∑ i, gapFromHead d x i = (d + 1 : ℕ) := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- The gap coordinates followed by the free position of the first particle. -/
def gapChamberPosition (d : ℕ) (p : (Fin d → ℝ) × ℝ) : Fin (d + 1) → ℝ :=
  gapLiftCoordinates (d + 1) (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.2 p.1)

theorem measurable_gapChamberPosition (d : ℕ) : Measurable (gapChamberPosition d) := by
  apply (gapLiftCoordinates (d + 1)).toContinuousLinearMap.measurable.comp
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (measurable_snd : Measurable (Prod.snd : (Fin d → ℝ) × ℝ → ℝ))
  · simpa only [Function.comp_def, Fin.cons_succ] using (measurable_pi_apply j).comp
      (measurable_fst : Measurable (Prod.fst : (Fin d → ℝ) × ℝ → (Fin d → ℝ)))

private theorem map_volume_gapChamberCons (d : ℕ) :
    ((volume : Measure (Fin d → ℝ)).prod volume).map
      (fun p : (Fin d → ℝ) × ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.2 p.1) = volume := by
  let e₁ := (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin d) => ℝ)).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm
  have he : (fun p : (Fin d → ℝ) × ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.2 p.1) = e₂ ∘ e₁ := by
    funext p i
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm (e₁ p) (finSuccEquiv d i)
    simp only [Equiv.symm_apply_apply, Function.comp_apply, e₂] at h ⊢
    rw [h]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finSuccEquiv_zero, Fin.cons_zero]
      rfl
    · rw [finSuccEquiv_succ, Fin.cons_succ]
      rfl
  rw [he, ← Measure.map_map e₂.measurable e₁.measurable]
  rw [show ((volume : Measure (Fin d → ℝ)).prod volume).map e₁ =
    Measure.pi (fun _ : Option (Fin d) => (volume : Measure ℝ)) from
      Measure.pi_map_piOptionEquivProd (fun _ => (volume : Measure ℝ))]
  exact (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ))
    (finSuccEquiv d).symm).map_eq

/-- The prefix-sum chart has Jacobian of absolute value one. -/
theorem map_volume_gapChamberPosition (d : ℕ) :
    ((volume : Measure (Fin d → ℝ)).prod volume).map (gapChamberPosition d) = volume := by
  have hm : Measurable (fun p : (Fin d → ℝ) × ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.2 p.1) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (measurable_snd : Measurable (Prod.snd : (Fin d → ℝ) × ℝ → ℝ))
    · simpa only [Function.comp_def, Fin.cons_succ] using (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : (Fin d → ℝ) × ℝ → (Fin d → ℝ)))
  have hL : Measurable (gapLiftCoordinates (d + 1)) :=
    (gapLiftCoordinates (d + 1)).toContinuousLinearMap.measurable
  change _ = (volume : Measure (Fin (d + 1) → ℝ))
  rw [show gapChamberPosition d = gapLiftCoordinates (d + 1) ∘
      (fun p : (Fin d → ℝ) × ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.2 p.1) from rfl,
    ← Measure.map_map hL hm,
    map_volume_gapChamberCons, gapLiftCoordinates_map_volume]

@[simp] theorem gapChamberPosition_zero (d : ℕ) (p : (Fin d → ℝ) × ℝ) :
    gapChamberPosition d p 0 = p.2 := by
  rw [gapChamberPosition, gapLiftCoordinates_apply]
  have hz : Finset.univ.filter (fun j : Fin (d + 1) => j ≤ 0) = {0} := by ext j; simp
  rw [hz, Finset.sum_singleton, Fin.cons_zero]

@[simp] theorem gapChamberPosition_last (d : ℕ) (p : (Fin d → ℝ) × ℝ) :
    gapChamberPosition d p (Fin.last d) = p.2 + ∑ i, p.1 i := by
  simp only [gapChamberPosition, gapLiftCoordinates_apply, Fin.le_last, Finset.filter_true]
  rw [Fin.sum_univ_succ]
  simp

theorem gapChamberPosition_succ (d : ℕ) (p : (Fin d → ℝ) × ℝ) (i : Fin d) :
    gapChamberPosition d p i.succ = gapChamberPosition d p i.castSucc + p.1 i := by
  unfold gapChamberPosition
  simp only [gapLiftCoordinates_apply]
  have hs : Finset.univ.filter (fun j : Fin (d + 1) => j ≤ i.succ) =
      insert i.succ (Finset.univ.filter (fun j : Fin (d + 1) => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_cases he : j = i.succ
      · exact Or.inl he
      · right
        have hl : j < i.succ := lt_of_le_of_ne hj he
        change j.val ≤ i.val
        change j.val < i.val + 1 at hl
        omega
    · rintro (rfl | hj)
      · rfl
      · exact hj.trans (by exact_mod_cast (Nat.le_succ i.val))
  rw [hs, Finset.sum_insert]
  · rw [Fin.cons_succ, add_comm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    change i.val + 1 ≤ i.val at h
    omega

/-- The fibre of admissible first positions is the interval of length given
by the closing gap of the sorted tuple. -/
theorem gapChamberPosition_mem_increasingPeriodTuples_iff (d : ℕ)
    (p : (Fin d → ℝ) × ℝ) :
    gapChamberPosition d p ∈ increasingPeriodTuples (d + 1) ↔
      gapFromHead d p.1 ∈ positiveGapSimplex (d + 1) ∧
        p.2 ∈ Ioo 0 (gapFromHead d p.1 (Fin.last d)) := by
  constructor
  · rintro ⟨hmono, hbox⟩
    have hpos (i : Fin d) : 0 < p.1 i := by
      have h := Fin.strictMono_iff_lt_succ.mp hmono i
      rw [gapChamberPosition_succ] at h
      linarith
    have ht := (hbox 0).1
    rw [gapChamberPosition_zero] at ht
    have hlast := (hbox (Fin.last d)).2
    rw [gapChamberPosition_last] at hlast
    have hc : p.2 < gapFromHead d p.1 (Fin.last d) := by
      rw [gapFromHead_last]
      linarith
    refine ⟨⟨?_, sum_gapFromHead d _⟩, ht, hc⟩
    intro j
    refine Fin.lastCases (ht.trans hc) (fun i => ?_) j
    simpa only [gapFromHead_castSucc] using hpos i
  · rintro ⟨⟨hpos, _⟩, ht, hc⟩
    have hmono : StrictMono (gapChamberPosition d p) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rw [gapChamberPosition_succ]
      linarith [show 0 < p.1 i by simpa only [gapFromHead_castSucc] using hpos i.castSucc]
    refine ⟨hmono, fun i => ⟨?_, ?_⟩⟩
    · rw [← gapChamberPosition_zero d p] at ht
      exact ht.trans_le (hmono.monotone (Fin.zero_le i))
    · apply (hmono.monotone (Fin.le_last i)).trans_lt
      rw [gapChamberPosition_last]
      rw [gapFromHead_last] at hc
      linarith

theorem tupleCyclicGaps_gapChamberPosition (d : ℕ) (p : (Fin d → ℝ) × ℝ) :
    tupleCyclicGaps (gapChamberPosition d p) = gapFromHead d p.1 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have he : Fin.last d + 1 = (0 : Fin (d + 1)) := by
      apply Fin.ext
      simp
    simp only [tupleCyclicGaps, he, gapChamberPosition_zero, gapChamberPosition_last,
      ite_true, gapFromHead_last]
    ring
  · have he : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (i := i.castSucc) (by simp)]
      rfl
    simp only [tupleCyclicGaps, he, Fin.succ_ne_zero, ite_false, add_zero,
      gapChamberPosition_succ, gapFromHead_castSucc]
    ring


/-- Integrating out the unmarked first coordinate contributes exactly the
length of the closing gap. -/
theorem lintegral_tupleCyclicGaps_increasingPeriodTuples (d : ℕ)
    {F : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u in increasingPeriodTuples (d + 1), F (tupleCyclicGaps u)) =
      ∫⁻ x in (gapFromHead d) ⁻¹' positiveGapSimplex (d + 1),
        F (gapFromHead d x) * ENNReal.ofReal (gapFromHead d x (Fin.last d)) := by
  let C := increasingPeriodTuples (d + 1)
  let D := (gapFromHead d) ⁻¹' positiveGapSimplex (d + 1)
  let f := C.indicator (F ∘ tupleCyclicGaps)
  have hC : MeasurableSet C := measurableSet_increasingPeriodTuples _
  have hD : MeasurableSet D := (measurable_gapFromHead d) (measurableSet_positiveGapSimplex _)
  have hf : Measurable f := (hF.comp measurable_tupleCyclicGaps).indicator hC
  rw [← lintegral_indicator hC, ← map_volume_gapChamberPosition d]
  change (∫⁻ u, f u ∂((volume : Measure (Fin d → ℝ)).prod volume).map
    (gapChamberPosition d)) = _
  rw [lintegral_map hf (measurable_gapChamberPosition d), ← lintegral_indicator hD]
  change (∫⁻ p, f (gapChamberPosition d p) ∂(volume : Measure (Fin d → ℝ)).prod volume) =
    ∫⁻ x, D.indicator (fun x => F (gapFromHead d x) *
      ENNReal.ofReal (gapFromHead d x (Fin.last d))) x
  rw [lintegral_prod (fun p => f (gapChamberPosition d p))
    (show Measurable (fun p => f (gapChamberPosition d p)) from
      hf.comp (measurable_gapChamberPosition d)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · have he : (fun t : ℝ => f (gapChamberPosition d (x, t))) =
        (Ioo 0 (gapFromHead d x (Fin.last d))).indicator (fun _ => F (gapFromHead d x)) := by
      funext t
      have h := gapChamberPosition_mem_increasingPeriodTuples_iff d (x, t)
      change _ ↔ x ∈ D ∧ _ at h
      by_cases ht : t ∈ Ioo 0 (gapFromHead d x (Fin.last d))
      · rw [indicator_of_mem ht]
        have hxc := h.mpr ⟨hx, ht⟩
        simp [f, C, hxc, tupleCyclicGaps_gapChamberPosition]
      · rw [indicator_of_notMem ht]
        have hxc : gapChamberPosition d (x, t) ∉ C := by
          exact fun hc => ht ((h.mp hc).2)
        simp [f, hxc]
    simp only [he, indicator_of_mem hx, lintegral_indicator measurableSet_Ioo,
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  · have he : (fun t : ℝ => f (gapChamberPosition d (x, t))) = 0 := by
      funext t
      have hxc : gapChamberPosition d (x, t) ∉ C :=
        fun hc => hx ((gapChamberPosition_mem_increasingPeriodTuples_iff d (x, t)).mp hc).1
      simp [f, hxc]
    rw [he, indicator_of_notMem hx]
    exact lintegral_zero_fun


/-- Testing the law of the independent uniform positions, sorted and rooted
by a uniform counted rank, is the average of the chambers of the sorted tuple. -/
theorem lintegral_uniformRootedGapLaw_increasingPeriodTuples (n : ℕ) [NeZero n]
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂uniformRootedGapLaw n) =
      ((n : ℝ≥0∞)⁻¹ * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) *
        (volume (Ico 0 (n : ℝ)))⁻¹ ^ n)) *
      ∑ j : Fin n, ∫⁻ u in increasingPeriodTuples n, F (cyclicGapRotate j (tupleCyclicGaps u)) := by
  let μ := binomial (uncenteredCircularWindow n (NeZero.pos n)) n
  let S (u : Fin n → ℝ) := ∑ j : Fin n, F (cyclicGapRotate j (tupleCyclicGaps u))
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ =>
    (hF.comp (measurable_cyclicGapRotate j)).comp measurable_tupleCyclicGaps
  have hI :
      (fun γ => ∫⁻ x, F x ∂rootedCyclicGapKernel n γ) =ᵐ[μ]
        fun γ => (n : ℝ≥0∞)⁻¹ * S (sortedCoordinates n γ) := by
    filter_upwards [ae_binomial_simplePeriodSector n] with γ hγ
    rw [rootedCyclicGapKernel_eq_sum, lintegral_smul_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac' _ hF, rootedCyclicGaps, ite_eq_left hγ, smul_eq_mul]
    rfl
  change (∫⁻ x, F x ∂(rootedCyclicGapKernel n ∘ₘ μ)) = _
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable, lintegral_congr_ae hI]
  change (∫⁻ γ, (n : ℝ≥0∞)⁻¹ * (S ∘ sortedCoordinates n) γ ∂μ) = _
  rw [lintegral_const_mul _ (hSm.comp (measurable_sortedCoordinates n))]
  change (n : ℝ≥0∞)⁻¹ * (∫⁻ γ, S (sortedCoordinates n γ) ∂μ) = _
  rw [← lintegral_map hSm (measurable_sortedCoordinates n)]
  change (n : ℝ≥0∞)⁻¹ * (∫⁻ u, S u ∂(binomial (uncenteredCircularWindow n _) n).map
    (sortedCoordinates n)) = _
  rw [map_sortedCoordinates_binomial_uncenteredCircular_volume, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc]
  congr 1
  exact lintegral_finsetSum _ (fun j _ => (hF.comp (measurable_cyclicGapRotate j)).comp
    measurable_tupleCyclicGaps)


/-- Averaging over the uniform marked rank cancels the first-coordinate
fibre length. Any cyclic-invariant reference proportional to the affine
chart volume therefore gives the same normalized gap law. -/
theorem uniformRootedGapLaw_eq_smul_of_chart_volume (d : ℕ)
    (ν : Measure (Fin (d + 1) → ℝ)) {a : ℝ≥0∞}
    (hMap : ((volume : Measure (Fin d → ℝ)).restrict
      ((gapFromHead d) ⁻¹' positiveGapSimplex (d + 1))).map (gapFromHead d) = a • ν)
    (hMem : ∀ᵐ x ∂ν, x ∈ positiveGapSimplex (d + 1))
    (hRot : ∀ j : Fin (d + 1), ν.map (cyclicGapRotate j) = ν) :
    ∃ c : ℝ≥0∞, uniformRootedGapLaw (d + 1) = c • ν := by
  let n := d + 1
  let b := (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * (volume (Ico 0 (n : ℝ)))⁻¹ ^ n
  refine ⟨(n : ℝ≥0∞)⁻¹ * b * (a * (n : ℝ≥0∞)), ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  let D := (gapFromHead d) ⁻¹' positiveGapSimplex n
  let J (j : Fin n) (x : Fin n → ℝ) := F x * ENNReal.ofReal (x (Fin.last d - j))
  have hJ (j : Fin n) : Measurable (J j) :=
    hF.mul (measurable_pi_apply (Fin.last d - j)).ennreal_ofReal
  have hbranch (j : Fin n) :
      (∫⁻ u in increasingPeriodTuples n, F (cyclicGapRotate j (tupleCyclicGaps u))) =
        a * ∫⁻ x, J j x ∂ν := by
    have hm : Measurable (fun y => F (cyclicGapRotate j y)) :=
      hF.comp (measurable_cyclicGapRotate j)
    rw [lintegral_tupleCyclicGaps_increasingPeriodTuples d hm]
    change (∫⁻ x in D, F (cyclicGapRotate j (gapFromHead d x)) *
      ENNReal.ofReal (gapFromHead d x (Fin.last d))) = _
    have he (x : Fin d → ℝ) :
        F (cyclicGapRotate j (gapFromHead d x)) *
          ENNReal.ofReal (gapFromHead d x (Fin.last d)) =
        J j (cyclicGapRotate j (gapFromHead d x)) := by
      simp [J, cyclicGapRotate]
    simp_rw [he]
    have hmJ : Measurable (fun x => J j (cyclicGapRotate j x)) :=
      (hJ j).comp (measurable_cyclicGapRotate j)
    rw [← lintegral_map hmJ (measurable_gapFromHead d)]
    change (∫⁻ x, J j (cyclicGapRotate j x) ∂((volume : Measure (Fin d → ℝ)).restrict D).map
      (gapFromHead d)) = _
    rw [hMap, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_map (hJ j) (measurable_cyclicGapRotate j), hRot]
  have hSum : (∑ j : Fin n, ∫⁻ x, J j x ∂ν) = (n : ℝ≥0∞) * ∫⁻ x, F x ∂ν := by
    rw [← lintegral_finsetSum _ (fun j _ => hJ j), ← lintegral_const_mul _ hF]
    apply lintegral_congr_ae
    filter_upwards [hMem] with x hx
    simp only [J, ← Finset.mul_sum]
    have he : (∑ j : Fin n, ENNReal.ofReal (x (Fin.last d - j))) = (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hx.1 _).le)]
      have h := Equiv.sum_comp (Equiv.subLeft (Fin.last d)) x
      change (∑ j : Fin n, x (Fin.last d - j)) = ∑ j : Fin n, x j at h
      rw [h, hx.2, ENNReal.ofReal_natCast]
    rw [he, mul_comm]
  rw [lintegral_uniformRootedGapLaw_increasingPeriodTuples n hF]
  simp_rw [hbranch, ← Finset.mul_sum, hSum, lintegral_smul_measure, smul_eq_mul]
  change (n : ℝ≥0∞)⁻¹ * b * (a * ((n : ℝ≥0∞) * ∫⁻ x, F x ∂ν)) =
    (n : ℝ≥0∞)⁻¹ * b * (a * (n : ℝ≥0∞)) * ∫⁻ x, F x ∂ν
  ac_rfl

end
end SineBetaDLR
end
