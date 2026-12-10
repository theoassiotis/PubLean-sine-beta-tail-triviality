module

public import SineBetaDLR.PeriodicElectricEnergyIdentitySource
public import SineBetaDLR.PeriodicElectricCompatibility
public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.TestPairingApproximation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Folding the whole-plane electric pairing onto a single period -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Classical BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- Only two translates of this compact horizontal weight can contribute in
one period. Their values add to one and their derivatives cancel. -/
def periodicElectricHorizontalWeight (p x : ℝ) : ℝ :=
  Real.smoothTransition (x / p + 1) - Real.smoothTransition (x / p)

theorem contDiff_periodicElectricHorizontalWeight (p : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (periodicElectricHorizontalWeight p) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const p).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const p))

theorem periodicElectricHorizontalWeight_eq_zero {p x : ℝ} (hp : 0 < p)
    (hx : x ∉ Ico (-p) p) : periodicElectricHorizontalWeight p x = 0 := by
  unfold periodicElectricHorizontalWeight
  by_cases hl : -p ≤ x
  · have hr : p ≤ x := le_of_not_gt (fun h => hx ⟨hl, h⟩)
    have hr' : 1 ≤ x / p := (one_le_div hp).mpr hr
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le hr', sub_self]
  · have hl' : x / p ≤ -1 := (div_le_iff₀ hp).mpr (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem periodicElectricHorizontalWeight_add_shift {p x : ℝ} (hp : 0 < p)
    (hx : x ∈ Icc 0 p) :
    periodicElectricHorizontalWeight p x + periodicElectricHorizontalWeight p (x - p) = 1 := by
  have h0 : 0 ≤ x / p := div_nonneg hx.1 hp.le
  have h1 : x / p ≤ 1 := (div_le_one hp).mpr hx.2
  have hsub : (x - p) / p = x / p - 1 := by rw [sub_div, div_self hp.ne']
  have hLeft : Real.smoothTransition (x / p - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold periodicElectricHorizontalWeight
  rw [hsub, sub_add_cancel,
    Real.smoothTransition.one_of_one_le (show 1 ≤ x / p + 1 by linarith), hLeft]
  ring

private theorem periodicElectricHorizontalWeight_differentiable (p : ℝ) :
    Differentiable ℝ (periodicElectricHorizontalWeight p) :=
  (contDiff_periodicElectricHorizontalWeight p).differentiable (by norm_num)

private theorem periodicElectricHorizontalWeight_continuous_deriv (p : ℝ) :
    Continuous (deriv (periodicElectricHorizontalWeight p)) :=
  ((contDiff_periodicElectricHorizontalWeight p).of_le
    (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by simp)).continuous_deriv le_rfl

theorem deriv_periodicElectricHorizontalWeight_add_shift {p x : ℝ} (hp : 0 < p)
    (hx : x ∈ Icc 0 p) :
    deriv (periodicElectricHorizontalWeight p) x + deriv (periodicElectricHorizontalWeight p) (x - p) = 0 := by
  let w := periodicElectricHorizontalWeight p
  have hC : Continuous (fun t => deriv w t + deriv w (t - p)) :=
    (periodicElectricHorizontalWeight_continuous_deriv p).add
      ((periodicElectricHorizontalWeight_continuous_deriv p).comp (continuous_id.sub continuous_const))
  have hZero : Ioo 0 p ⊆ {t | deriv w t + deriv w (t-p) = 0} := by
    intro t ht
    have hEq : (fun y => w y + w (y-p)) =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact periodicElectricHorizontalWeight_add_shift hp (Ioo_subset_Icc_self hy)
    have hD := (periodicElectricHorizontalWeight_differentiable p t).hasDerivAt.add
      (((periodicElectricHorizontalWeight_differentiable p (t-p)).hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const p))
    have hD' := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq
    change deriv (periodicElectricHorizontalWeight p) t +
      deriv (periodicElectricHorizontalWeight p) (t - p) = 0
    simpa only [mul_one] using hD.deriv.symm.trans hD'.deriv
  have hCl : closure (Ioo 0 p) ⊆ {t | deriv w t + deriv w (t-p) = 0} :=
    closure_minimal hZero (isClosed_eq hC continuous_const)
  rw [closure_Ioo hp.ne] at hCl
  exact hCl hx

theorem deriv_periodicElectricHorizontalWeight_eq_zero {p x : ℝ} (hp : 0 < p)
    (hx : x ∉ Ico (-p) p) : deriv (periodicElectricHorizontalWeight p) x = 0 := by
  let w := periodicElectricHorizontalWeight p
  by_cases hl : x < -p
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with t ht
    exact periodicElectricHorizontalWeight_eq_zero hp (fun h => ht.not_ge h.1)
  · have hr : p ≤ x := le_of_not_gt (fun h => hx ⟨le_of_not_gt hl, h⟩)
    have hZero : Ioi p ⊆ {t | deriv w t = 0} := by
      intro t ht
      apply HasDerivAt.deriv
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact periodicElectricHorizontalWeight_eq_zero hp (fun h => (le_of_lt hs).not_gt h.2)
    have hCl : closure (Ioi p) ⊆ {t | deriv w t = 0} :=
      closure_minimal hZero (isClosed_eq (periodicElectricHorizontalWeight_continuous_deriv p) continuous_const)
    rw [closure_Ioi] at hCl
    exact hCl hr

private def periodicElectricHorizontalStrip (a b : ℝ) : Set Plane := {X | X 0 ∈ Ico a b}

private theorem measurableSet_periodicElectricHorizontalStrip (a b : ℝ) :
    MeasurableSet (periodicElectricHorizontalStrip a b) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable measurableSet_Ico

private theorem periodicElectric_x_sub_onAxis (X : Plane) (p : ℝ) :
    (X - onAxis p) 0 = X 0 - p := by simp [onAxis]

/-- A compact-horizontal integral can be folded into one cell once its two
translates have been summed. The vertical variable is unrestricted. -/
theorem periodicElectricIntegral_fold_cells {p : ℝ} (hp : 0 < p) {g f : Plane → ℝ}
    (hg : Integrable g)
    (hZero : ∀ X : Plane, X 0 ∉ Ico (-p) p → g X = 0)
    (hSum : ∀ X : Plane, X 0 ∈ Ico 0 p → g X + g (X - onAxis p) = f X) :
    (∫ X, g X) = ∫ X in {X : Plane | X 0 ∈ Ico 0 p}, f X := by
  let A := periodicElectricHorizontalStrip 0 p
  let B := periodicElectricHorizontalStrip (-p) 0
  let T := periodicElectricHorizontalStrip (-p) p
  let shift := fun X : Plane => X - onAxis p
  have hA : MeasurableSet A := measurableSet_periodicElectricHorizontalStrip 0 p
  have hB : MeasurableSet B := measurableSet_periodicElectricHorizontalStrip (-p) 0
  have hSplit : T = A ∪ B := by
    ext X
    change (-p ≤ X 0 ∧ X 0 < p) ↔ (0 ≤ X 0 ∧ X 0 < p) ∨ (-p ≤ X 0 ∧ X 0 < 0)
    constructor
    · intro h
      by_cases h0 : 0 ≤ X 0
      · exact Or.inl ⟨h0, h.2⟩
      · exact Or.inr ⟨h.1, lt_of_not_ge h0⟩
    · rintro (h | h)
      · exact ⟨by linarith [h.1], h.2⟩
      · exact ⟨h.1, h.2.trans hp⟩
  have hDis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro X hx hy
    exact (show (X 0 : ℝ) < 0 from hy.2).not_ge hx.1
  have hMp : MeasurePreserving shift volume volume :=
    measurePreserving_sub_right (volume : Measure Plane) (onAxis p)
  have hEmb : MeasurableEmbedding shift := by
    simpa only [shift, sub_eq_add_neg, Homeomorph.coe_addRight] using
      (Homeomorph.addRight (-onAxis p)).measurableEmbedding
  have hPre : shift ⁻¹' B = A := by
    ext X
    change (-p ≤ (X - onAxis p) 0 ∧ (X - onAxis p) 0 < 0) ↔ (0 ≤ X 0 ∧ X 0 < p)
    rw [periodicElectric_x_sub_onAxis]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hShift := hMp.setIntegral_preimage_emb hEmb g B
  rw [hPre] at hShift
  have hInt : IntegrableOn (fun X => g (shift X)) A := by
    have hM := hMp.restrict_preimage_emb hEmb B
    rw [hPre] at hM
    exact (hM.integrable_comp_emb hEmb).mpr hg.integrableOn
  change (∫ X, g X) = ∫ X in A, f X
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) hZero,
    hSplit, setIntegral_union hDis hB hg.integrableOn hg.integrableOn, ← hShift,
    ← integral_add hg.integrableOn hInt]
  exact setIntegral_congr_fun hA hSum

/-- The canonical scaled truncated field is horizontally periodic. -/
def periodicElectricTruncatedField {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (ε : ℝ) : Plane → Plane :=
  truncatedField (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u) (periodicPlanarField u) ε

theorem periodicElectricTruncatedField_periodic {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (ε : ℝ) :
    Function.Periodic (periodicElectricTruncatedField hN u ε) (onAxis (N : ℝ)) := by
  let γ := periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u
  have hγ : γ.translate (N : ℝ) = γ := by
    rw [show γ = periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u from rfl, periodicOfTuple_translate]
    apply Configuration.ext_measure
    change (∑ i, (latticeConfiguration (N : ℝ) _ (u i - (N : ℝ))).measure) =
      ∑ i, (latticeConfiguration (N : ℝ) _ (u i)).measure
    apply Finset.sum_congr rfl
    intro i _
    have he : u i - (N : ℝ) = u i + ((-1 : ℤ) : ℝ) * (N : ℝ) := by norm_num; ring
    rw [he, latticeConfiguration_add_period]
  have hE : translateField (N : ℝ) (periodicPlanarField u) = periodicPlanarField u :=
    funext (periodicPlanarField_periodic hN u)
  intro X
  have h := truncatedField_translate γ (periodicPlanarField u) ε (N : ℝ) X
  rw [hγ, hE] at h
  exact h.symm

end
end SineBetaDLR
end
