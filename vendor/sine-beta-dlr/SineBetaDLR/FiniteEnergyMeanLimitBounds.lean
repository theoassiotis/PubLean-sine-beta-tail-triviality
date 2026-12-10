module

public import SineBetaDLR.FiniteEnergyMeanBounds

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

def finiteEnergyMean (g : Configuration → CompatibleLocalFieldCode q) (n : ℕ) :
    Configuration × Plane → Plane :=
  averagedFieldMean q g (selectedCutoffGood q n) selectedFieldCutoff ((n : ℝ) + 1)

def selectedBudgetExpectation (P : PointProcess) (g : Configuration → CompatibleLocalFieldCode q) :
    ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂selectedFieldLaw q P g

theorem measurable_finiteEnergyMean {g : Configuration → CompatibleLocalFieldCode q}
    (hg : Measurable g) (n : ℕ) : Measurable (finiteEnergyMean q g n) :=
  measurable_averagedFieldMean q hg (measurableSet_selectedCutoffGood q n) selectedFieldCutoff (by positivity)

theorem squared_finiteEnergyMean_le (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (n k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hk : r ≤ (k : ℝ) + 1) :
    (∫⁻ z, ENNReal.ofReal (‖finiteEnergyMean q g n z‖ ^ 2) ∂fieldStripMeasure P r) ≤
      ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) * selectedBudgetExpectation q P g := by
  have hR : 0 < (n : ℝ) + 1 := by positivity
  have hm := measurable_finiteEnergyMean q hg n
  rw [fieldStripMeasure, lintegral_prod _ (hm.norm.pow_const 2 |>.ennreal_ofReal.aemeasurable)]
  have hs := lintegral_averagedFieldIntegrand_good_le q P hS hg n k hr (s := 0) le_rfl
    (by simpa only [add_zero] using hk)
  simp only [add_zero] at hs
  apply le_trans ?_ hs
  apply lintegral_mono
  intro γ
  exact lintegral_mono fun X =>
    averagedFieldMean_sq_le q hg (measurableSet_selectedCutoffGood q n) selectedFieldCutoff hR (γ, X)

theorem memLp_finiteEnergyMean (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hBudget : selectedBudgetExpectation q P g < ⊤) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (finiteEnergyMean q g n) 2 (fieldStripMeasure P r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt r
  apply memLp_two_of_sq_lintegral (measurable_finiteEnergyMean q hg n)
  apply (squared_finiteEnergyMean_le q P hS hg n k hr (by linarith)).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget

theorem norm_finiteEnergyMean_toLp_le (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hBudget : selectedBudgetExpectation q P g < ⊤) (n k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hk : r ≤ (k : ℝ) + 1) :
    ‖(memLp_finiteEnergyMean q P hS hg hBudget n hr).toLp (finiteEnergyMean q g n)‖ ≤
      Real.sqrt ((ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) *
        selectedBudgetExpectation q P g).toReal) := by
  let hF := memLp_finiteEnergyMean q P hS hg hBudget n hr
  let C := ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) * selectedBudgetExpectation q P g
  have hn := squared_finiteEnergyMean_le q P hS hg n k hr hk
  rw [← ofReal_norm_sq_toLp_eq_lintegral hF] at hn
  have hC : C ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget).ne
  have h := ENNReal.toReal_mono hC hn
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).mpr h

theorem squared_finiteEnergyMean_shift_defect_le (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hBudget : selectedBudgetExpectation q P g < ⊤) (n k : ℕ) {r s : ℝ}
    (hr : 0 ≤ r) (hk : r+|s| ≤ (k : ℝ) + 1) :
    (∫⁻ z, ENNReal.ofReal (‖finiteEnergyMean q g n (fieldPairShift s z) -
      finiteEnergyMean q g n z‖ ^ 2) ∂fieldStripMeasure P r) ≤
      ENNReal.ofReal ((4 * Real.pi * r * ((k : ℝ) + 2) * |s|) / ((n : ℝ) + 1)) *
      selectedBudgetExpectation q P g := by
  let R := (n : ℝ) + 1
  let L := selectedCutoffRadius (n+k)
  have hR : 0 < R := by dsimp [R]; positivity
  have hL : 0 < L := selectedCutoffRadius_pos _
  have hScale : L ≤ ((k : ℝ) + 2) * R := by
    dsimp [R, L, selectedCutoffRadius]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (k : ℝ) by positivity)]
  have hWin : R+|s|+r ≤ L := by
    dsimp [R, L, selectedCutoffRadius]
    push_cast
    linarith
  have hG := lintegral_goodSelectedStrip_le q P hg (Nat.le_add_right n k) hWin
  have hf := (hG.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget)).ne
  have hJ := lintegral_averagedFieldMean_translate_sub_sq_le q P hS hg
    (measurableSet_selectedCutoffGood q n) selectedFieldCutoff r hR s hf
  have hm := measurable_finiteEnergyMean q hg n
  have hs := (measurePreserving_fieldPairShift P hS s).measurable
  have hD : Measurable (fun z => ENNReal.ofReal
      (‖finiteEnergyMean q g n (fieldPairShift s z) - finiteEnergyMean q g n z‖ ^ 2)) :=
    (((hm.comp hs).sub hm).norm.pow_const 2).ennreal_ofReal
  rw [fieldStripMeasure, lintegral_prod _ hD.aemeasurable]
  apply hJ.trans
  apply (mul_le_mul_right hG _).trans
  rw [← mul_assoc]
  apply mul_le_mul_left
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (2 * R)⁻¹), h2,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * R)⁻¹) ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * R)⁻¹) ^ 2 * (2 * |s|)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * R)⁻¹) ^ 2 * (2 * |s|) * (2*r))]
  apply ENNReal.ofReal_le_ofReal
  have he : ((2 * R)⁻¹) ^ 2 * (2 * |s|) * (2*r) * ((2 * L) * (2 * Real.pi)) =
      4 * Real.pi * r * |s| * L / R^2 := by field_simp [hR.ne']; ring
  rw [he]
  have hpos : 0 ≤ 4 * Real.pi * r * |s| := by positivity
  calc
    _ ≤ 4 * Real.pi * r * |s| * (((k : ℝ) + 2) * R) / R^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hpos) (sq_nonneg R)
    _ = _ := by field_simp [hR.ne']; ring

/-- The actual time-window boundary error tends to zero in each strip L²
space. The larger coordinate supplies the shifted field class. -/
theorem tendsto_finiteEnergyMean_shift_defect (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (hBudget : selectedBudgetExpectation q P g < ⊤) (s : ℝ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hShift : r + |s| ≤ R) :
    Tendsto (fun n : ℕ =>
      ‖fieldStripLpShift P hS s hShift
        ((memLp_finiteEnergyMean q P hS hg hBudget n hR).toLp (finiteEnergyMean q g n)) -
        (memLp_finiteEnergyMean q P hS hg hBudget n hr).toLp (finiteEnergyMean q g n)‖)
      atTop (𝓝 0) := by
  let Pr := fieldStripMeasure P r
  let T := fieldPairShift s
  let A := fieldStripLpShift P hS s hShift
  let u (n : ℕ) := (memLp_finiteEnergyMean q P hS hg hBudget n hR).toLp (finiteEnergyMean q g n)
  let v (n : ℕ) := (memLp_finiteEnergyMean q P hS hg hBudget n hr).toLp (finiteEnergyMean q g n)
  let d := fun n => ‖A (u n) - v n‖
  change Tendsto d atTop (𝓝 0)
  obtain ⟨k, hk⟩ := exists_nat_gt (r+|s|)
  let C := 4 * Real.pi * r * ((k : ℝ)+2) * |s|
  let B := (selectedBudgetExpectation q P g).toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hd (n : ℕ) : d n ^ 2 ≤ (C / ((n : ℝ)+1)) * B := by
    have hMap : Pr.map T ≤ fieldStripMeasure P R :=
      map_fieldStripMeasure_fieldPairShift_le P hS s hShift
    have huMap : ∀ᵐ z ∂Pr.map T, u n z = finiteEnergyMean q g n z :=
      (memLp_finiteEnergyMean q P hS hg hBudget n hR).coeFn_toLp.filter_mono (ae_mono hMap)
    have huc : (u n : _ → Plane) ∘ T =ᵐ[Pr] finiteEnergyMean q g n ∘ T :=
      ae_of_ae_map (measurePreserving_fieldPairShift P hS s).measurable.aemeasurable huMap
    have hu := (fieldStripLpShift_ae P hS s hShift (u n)).trans huc
    have hv := (memLp_finiteEnergyMean q P hS hg hBudget n hr).coeFn_toLp
    have he : (A (u n) - v n : FieldStripLp P r) =ᵐ[Pr]
        fun z => finiteEnergyMean q g n (T z) - finiteEnergyMean q g n z :=
      (Lp.coeFn_sub (A (u n)) (v n)).trans (hu.sub hv)
    have hE : ENNReal.ofReal (d n ^ 2) =
        ∫⁻ z, ENNReal.ofReal (‖finiteEnergyMean q g n (T z) - finiteEnergyMean q g n z‖ ^ 2) ∂Pr := by
      change ENNReal.ofReal (‖A (u n) - v n‖ ^ 2) = _
      rw [ofReal_norm_sq_lp_eq_lintegral]
      apply lintegral_congr_ae
      filter_upwards [he] with z hz
      exact congrArg (fun X : Plane => ENNReal.ofReal (‖X‖ ^ 2)) hz
    have hI := squared_finiteEnergyMean_shift_defect_le q P hS hg hBudget n k hr
      (s := s) (by linarith)
    rw [← hE] at hI
    have hf : ENNReal.ofReal (C / ((n : ℝ) + 1)) * selectedBudgetExpectation q P g ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget).ne
    have h := ENNReal.toReal_mono hf hI
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg (d n)),
      ENNReal.toReal_ofReal (div_nonneg hC (by positivity : 0 ≤ (n : ℝ) + 1)), C, B] using h
  have hlim : Tendsto (fun n : ℕ => (C / ((n : ℝ) + 1)) * B) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
      |>.const_div_atTop C
    simpa only [zero_mul] using h.mul_const B
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((C / ((n : ℝ) + 1)) * B)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsqrt
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (hd n)

end
end SineBetaDLR
end
