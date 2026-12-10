module

public import SineBetaDLR.DilationMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The uncentered squared count on a half-open interval. -/
def halfOpenCountSquareMoment (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, (γ.measure (Ico 0 L)) ^ 2 ∂(P : Measure Configuration)

private theorem halfOpenCountSquareMoment_shift {P : PointProcess} (hS : IsStationary P)
    (t L : ℝ) :
    (∫⁻ γ, (γ.measure (Ico t (t + L))) ^ 2 ∂(P : Measure Configuration)) =
      halfOpenCountSquareMoment P L := by
  have hset : (fun x : ℝ => x-t) ⁻¹' Ico 0 L = Ico t (t+L) := by
    ext x
    change (0 ≤ x-t ∧ x-t < L) ↔ (t ≤ x ∧ x < t+L)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have heq (γ : Configuration) : (γ.measure (Ico t (t+L)))^2 =
      ((γ.translate t).measure (Ico 0 L))^2 := by
    change _ = ((γ.measure.map (fun x : ℝ => x-t)) (Ico 0 L))^2
    have hf : Measurable (fun x : ℝ => x-t) := measurable_id.sub_const t
    rw [Measure.map_apply hf measurableSet_Ico,hset]
  simp_rw [heq]
  rw [← lintegral_map ((Configuration.measurable_apply measurableSet_Ico).pow_const 2)
    (Configuration.measurable_translate t),hS t]
  rfl

private theorem packed_count_square_le (γ : Configuration) {L : ℝ} (hL : 0 ≤ L)
    (k : ℕ) (hk : (k : ℝ)*L ≤ 1) :
    (∑ j ∈ Finset.range k, (γ.measure (Ico ((j : ℝ)*L) (((j : ℝ)+1)*L)))^2) ≤
      (γ.measure (Icc 0 1))^2 := by
  let s : ℕ → Set ℝ := fun j => Ico ((j : ℝ)*L) (((j : ℝ)+1)*L)
  have hd : PairwiseDisjoint (Finset.range k : Set ℕ) s := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hh : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
      have hm := mul_le_mul_of_nonneg_right hh hL
      change (i : ℝ)*L ≤ x ∧ x < ((i : ℝ)+1)*L at hi
      change (j : ℝ)*L ≤ x ∧ x < ((j : ℝ)+1)*L at hj
      linarith
    · have hh : (j : ℝ)+1 ≤ i := by exact_mod_cast hji
      have hm := mul_le_mul_of_nonneg_right hh hL
      change (i : ℝ)*L ≤ x ∧ x < ((i : ℝ)+1)*L at hi
      change (j : ℝ)*L ≤ x ∧ x < ((j : ℝ)+1)*L at hj
      linarith
  have hs : (⋃ j ∈ Finset.range k, s j) ⊆ Icc 0 1 := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    have hh : (j : ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hm := mul_le_mul_of_nonneg_right hh hL
    change (j : ℝ)*L ≤ x ∧ x < ((j : ℝ)+1)*L at hx
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hL).trans hx.1, hx.2.le.trans (hm.trans hk)⟩
  calc
    _ ≤ (∑ j ∈ Finset.range k, γ.measure (s j))^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => bot_le)
    _ = (γ.measure (⋃ j ∈ Finset.range k, s j))^2 := by
      rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
    _ ≤ _ := pow_le_pow_left₀ bot_le (measure_mono hs) 2

/-- Packing disjoint translated copies controls a short interval's raw moment. -/
theorem halfOpenCountSquareMoment_packing {P : PointProcess} (hS : IsStationary P)
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (hk : (k : ℝ)*L ≤ 1) :
    (k : ℝ≥0∞)*halfOpenCountSquareMoment P L ≤
      ∫⁻ γ, (γ.measure (Icc 0 1))^2 ∂(P : Measure Configuration) := by
  have he (j : ℕ) :
      (∫⁻ γ, (γ.measure (Ico ((j : ℝ)*L) (((j : ℝ)+1)*L)))^2 ∂(P : Measure Configuration)) =
        halfOpenCountSquareMoment P L := by
    have hh : ((j : ℝ)+1)*L = (j : ℝ)*L+L := by ring
    rw [hh]
    exact halfOpenCountSquareMoment_shift hS _ _
  calc
    _ = ∑ j ∈ Finset.range k, halfOpenCountSquareMoment P L := by simp [nsmul_eq_mul]
    _ = ∫⁻ γ, ∑ j ∈ Finset.range k,
        (γ.measure (Ico ((j : ℝ)*L) (((j : ℝ)+1)*L)))^2 ∂(P : Measure Configuration) := by
      rw [lintegral_finsetSum _ (fun _ _ => (Configuration.measurable_apply measurableSet_Ico).pow_const 2)]
      simp_rw [he]
    _ ≤ _ := lintegral_mono (fun γ => packed_count_square_le γ hL k hk)

/-- Fixed deterministic endpoints carry no particles under unit intensity. -/
theorem UnitIntensity.ae_measure_Ico_eq_Icc {P : PointProcess} (hI : UnitIntensity P)
    (a b : ℝ) : ∀ᵐ γ ∂(P : Measure Configuration), γ.measure (Ico a b) = γ.measure (Icc a b) :=
  (ae_measure_singleton_eq_zero hI b).mono (fun _ hγ => measure_congr (Ico_ae_eq_Icc' hγ))

/-- The packing estimate gives a linear raw-count second moment for lengths at most one. -/
theorem halfOpenCountSquareMoment_le_linear {P : PointProcess} (hS : IsStationary P)
    (hM : (∫⁻ γ, (γ.measure (Icc 0 1))^2 ∂(P : Measure Configuration)) < ⊤)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    halfOpenCountSquareMoment P L ≤ ENNReal.ofReal
      (2 * (∫⁻ γ, (γ.measure (Icc 0 1))^2 ∂(P : Measure Configuration)).toReal * L) := by
  let k : ℕ := ⌊1/L⌋₊
  have hInv : 1 ≤ 1/L := (le_div_iff₀ hL).mpr (by simpa using hL1)
  have hk : 1 ≤ k := by exact (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 1/L)).mpr (by simpa using hInv)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hkL : (k : ℝ)*L ≤ 1 := by
    have hh := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1/L)
    dsimp [k]
    exact (le_div_iff₀ hL).mp hh
  have hsmall : 1 ≤ 2*(k : ℝ)*L := by
    have hh : 1/L < (k : ℝ)+1 := Nat.lt_floor_add_one (1/L)
    have hh' := (div_lt_iff₀ hL).mp hh
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)-1) hL.le]
  let M := ∫⁻ γ, (γ.measure (Icc 0 1))^2 ∂(P : Measure Configuration)
  have hb := halfOpenCountSquareMoment_packing hS hL.le k hkL
  have hNfinite : halfOpenCountSquareMoment P L < ⊤ := by
    have hle : halfOpenCountSquareMoment P L ≤ (k : ℝ≥0∞)*halfOpenCountSquareMoment P L := by
      calc
        _ = 1*halfOpenCountSquareMoment P L := (one_mul _).symm
        _ ≤ (k : ℝ≥0∞)*halfOpenCountSquareMoment P L := mul_le_mul' (by exact_mod_cast hk) le_rfl
    exact hle.trans_lt (hb.trans_lt hM)
  have hr : (k : ℝ)*(halfOpenCountSquareMoment P L).toReal ≤ M.toReal := by
    have hh := ENNReal.toReal_mono hM.ne hb
    simpa [ENNReal.toReal_mul, M] using hh
  have hbound : (halfOpenCountSquareMoment P L).toReal ≤ 2*M.toReal*L := by
    have hpos := ENNReal.toReal_nonneg (a := halfOpenCountSquareMoment P L)
    nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2*L),
      mul_le_mul_of_nonneg_right hsmall hpos]
  rw [← ENNReal.ofReal_toReal hNfinite.ne]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem countDiscrepancySecondMoment_le_raw {P : PointProcess} (hI : UnitIntensity P)
    (L : ℝ) :
    countDiscrepancySecondMoment P 0 L ≤ 2*halfOpenCountSquareMoment P L + ENNReal.ofReal (2*L^2) := by
  have hm : Measurable (fun γ : Configuration => (γ.measure (Ico 0 L))^2) :=
    (Configuration.measurable_apply measurableSet_Ico).pow_const 2
  calc
    _ ≤ ∫⁻ γ, 2*(γ.measure (Ico 0 L))^2 + ENNReal.ofReal (2*L^2) ∂(P : Measure Configuration) := by
      apply lintegral_mono_ae
      filter_upwards [hI.ae_measure_Ico_eq_Icc 0 L] with γ hγ
      have he : (γ.measure (Ico 0 L))^2 = ENNReal.ofReal ((γ.count (Icc 0 L) : ℝ)^2) := by
        rw [hγ,γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
        simp [ENNReal.ofReal_pow]
      change ENNReal.ofReal (((γ.count (Icc 0 L) : ℝ)-(L-0))^2) ≤ _
      rw [sub_zero,he]
      calc
        _ ≤ ENNReal.ofReal (2*(γ.count (Icc 0 L) : ℝ)^2+2*L^2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((γ.count (Icc 0 L) : ℝ)+L)])
        _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    _ = _ := by
      rw [lintegral_add_left (hm.const_mul 2),lintegral_const_mul _ hm]
      simp [halfOpenCountSquareMoment]

/-- A stationary unit-intensity law with finite unit-interval squared count
has the exact linear discrepancy estimate on every length between zero and one. -/
theorem shortInterval_countDiscrepancySecondMoment_le_explicit {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hM : (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2) ∂(P : Measure Configuration)) < ⊤) :
    ∀ L : ℝ, 0 ≤ L → L ≤ 1 → countDiscrepancySecondMoment P 0 L ≤ ENNReal.ofReal
      ((4*(∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2) ∂(P : Measure Configuration)).toReal+2)*L) := by
  let M := ∫⁻ γ, (γ.measure (Icc 0 1))^2 ∂(P : Measure Configuration)
  have hM_eq : M = ∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2) ∂(P : Measure Configuration) := by
    apply lintegral_congr
    intro γ
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    simp [ENNReal.ofReal_pow]
  have hMf : M < ⊤ := hM_eq ▸ hM
  rw [← hM_eq]
  intro L hL hL1
  have hraw := countDiscrepancySecondMoment_le_raw hI L
  by_cases hL0 : L = 0
  · subst L
    simpa [halfOpenCountSquareMoment] using hraw
  have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hb := halfOpenCountSquareMoment_le_linear hS hMf hLp hL1
  apply hraw.trans
  calc
    _ ≤ 2*ENNReal.ofReal (2*M.toReal*L) + ENNReal.ofReal (2*L^2) := by gcongr
    _ = ENNReal.ofReal (4*M.toReal*L+2*L^2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hL (sub_nonneg.mpr hL1)])


/-- The short-interval estimate with an existential constant. -/
theorem shortInterval_countDiscrepancySecondMoment_le {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hM : (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2) ∂(P : Measure Configuration)) < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → L ≤ 1 →
      countDiscrepancySecondMoment P 0 L ≤ ENNReal.ofReal (C*L) :=
  ⟨_, by positivity, shortInterval_countDiscrepancySecondMoment_le_explicit hS hI hM⟩

/-- The same bound on all translated closed intervals of length at most one. -/
theorem shortInterval_countDiscrepancySecondMoment_le_translates {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hM : (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 1) : ℝ)^2) ∂(P : Measure Configuration)) < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ≤ b → b-a ≤ 1 →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C*(b-a)) := by
  obtain ⟨C,hC,hbound⟩ := shortInterval_countDiscrepancySecondMoment_le hS hI hM
  refine ⟨C,hC,fun a b hab hlen => ?_⟩
  have he := countDiscrepancySecondMoment_translate hS a (b-a)
  rw [add_sub_cancel] at he
  rw [he]
  exact hbound _ (sub_nonneg.mpr hab) hlen

end
end SineBetaDLR
end
