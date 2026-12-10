module

public import SineBetaDLR.CircularGibbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The finite Hua–Pickrell to circular beta change of variables

At the zero Hua–Pickrell parameter, the one-body factors and the reciprocal
Cayley Jacobian cancel the denominators in the circular Vandermonde density.
The resulting equality holds for the labelled laws. Descending sorting gives
an exact bridge from the native Weyl chamber to the unlabelled circular law.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The reciprocal Cayley angle in the principal angular cut. The value at zero
is the totalized value, and the substitution uses only nonzero real inputs. -/
def huaPickrellCayleyAngle (x : ℝ) : ℝ := 2 * Real.arctan x⁻¹

theorem measurable_huaPickrellCayleyAngle : Measurable huaPickrellCayleyAngle := by
  unfold huaPickrellCayleyAngle
  fun_prop

theorem huaPickrellCayleyAngle_image :
    huaPickrellCayleyAngle '' ({0}ᶜ : Set ℝ) = Ioo (-Real.pi) Real.pi \ {0} := by
  ext θ
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ≠ 0 := by simpa using hx
    obtain ⟨hl, hu⟩ := Real.arctan_mem_Ioo x⁻¹
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold huaPickrellCayleyAngle
      linarith
    · unfold huaPickrellCayleyAngle
      linarith
    · simp only [mem_singleton_iff, huaPickrellCayleyAngle, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or, Real.arctan_eq_zero_iff, inv_eq_zero]
      exact hx'
  · rintro ⟨⟨hl, hu⟩, hθ⟩
    have ht : Real.arctan (Real.tan (θ / 2)) = θ / 2 :=
      Real.arctan_tan (by linarith) (by linarith)
    have hz : Real.tan (θ / 2) ≠ 0 := by
      intro h
      rw [h, Real.arctan_zero] at ht
      exact hθ (by simpa using (show θ = 0 by linarith))
    refine ⟨(Real.tan (θ / 2))⁻¹, by simpa using inv_ne_zero hz, ?_⟩
    simp only [huaPickrellCayleyAngle, inv_inv, ht]
    ring

theorem huaPickrellCayleyAngle_injective : Function.Injective huaPickrellCayleyAngle := by
  intro x y h
  unfold huaPickrellCayleyAngle at h
  have h' : Real.arctan x⁻¹ = Real.arctan y⁻¹ := by linarith
  exact inv_injective (Real.arctan_strictMono.injective h')

theorem hasDerivAt_huaPickrellCayleyAngle {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt huaPickrellCayleyAngle (-(2 / (1 + x ^ 2))) x := by
  have h := ((Real.hasDerivAt_arctan x⁻¹).comp x ((hasDerivAt_id x).inv hx)).const_mul 2
  convert h using 1
  · rfl
  · change -(2 / (1 + x ^ 2)) = 2 * (1 / (1 + x⁻¹ ^ 2) * (-(1 : ℝ) / x ^ 2))
    have hx₁ : 1 + x ^ 2 ≠ 0 := by positivity
    have hx₂ : 1 + x⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

def huaPickrellCauchyDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.pi / (1 + x ^ 2))

theorem measurable_huaPickrellCauchyDensity : Measurable huaPickrellCauchyDensity := by
  unfold huaPickrellCauchyDensity
  fun_prop

def huaPickrellCauchy : Measure ℝ := volume.withDensity huaPickrellCauchyDensity

private theorem reciprocalCayley_restrict_source :
    (volume : Measure ℝ).restrict ({0}ᶜ : Set ℝ) = volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact Measure.ae_ne volume 0

private theorem reciprocalCayley_restrict_image :
    (volume : Measure ℝ).restrict (huaPickrellCayleyAngle '' ({0}ᶜ : Set ℝ)) =
      volume.restrict (Ico (-Real.pi) Real.pi) := by
  rw [huaPickrellCayleyAngle_image]
  apply Measure.restrict_congr_set
  have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    exact Measure.ae_ne volume 0
  have hl : ∀ᵐ x : ℝ ∂volume, x ≠ -Real.pi := by
    exact Measure.ae_ne volume (-Real.pi)
  filter_upwards [h₀, hl] with x hx hxl
  change ((-Real.pi < x ∧ x < Real.pi) ∧ x ≠ 0) = (-Real.pi ≤ x ∧ x < Real.pi)
  rw [eq_iff_iff]
  exact ⟨fun h => ⟨h.1.1.le, h.1.2⟩, fun h => ⟨⟨lt_of_le_of_ne h.1 (Ne.symm hxl), h.2⟩, hx⟩⟩

private theorem map_huaPickrellCayleyAngle_jacobian :
    ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (2 / (1 + x ^ 2)))).map
        huaPickrellCayleyAngle = volume.restrict (Ico (-Real.pi) Real.pi) := by
  ext s hs
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := huaPickrellCayleyAngle) (f' := fun x => -(2 / (1 + x ^ 2)))
    (measurableSet_singleton (0 : ℝ)).compl
    (fun x hx => (hasDerivAt_huaPickrellCayleyAngle (by simpa using hx)).hasDerivWithinAt)
    huaPickrellCayleyAngle_injective.injOn (s.indicator (1 : ℝ → ℝ≥0∞))
  rw [reciprocalCayley_restrict_image, lintegral_indicator_one hs,
    reciprocalCayley_restrict_source] at h
  rw [Measure.map_apply measurable_huaPickrellCayleyAngle hs,
    withDensity_apply _ (measurable_huaPickrellCayleyAngle hs), h]
  rw [← lintegral_indicator (measurable_huaPickrellCayleyAngle hs)]
  congr 1
  funext x
  rw [abs_neg, abs_of_pos (by positivity : 0 < 2 / (1 + x ^ 2))]
  by_cases hx : huaPickrellCayleyAngle x ∈ s <;> simp [hx]

                                                                                      
theorem map_huaPickrellCayleyAngle :
    huaPickrellCauchy.map huaPickrellCayleyAngle = uniformOn (Ico (-Real.pi) Real.pi) := by
  have hd : huaPickrellCauchyDensity = (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (fun x => ENNReal.ofReal (2 / (1 + x ^ 2))) := by
    funext x
    unfold huaPickrellCauchyDensity
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
    congr 1
    field_simp
  rw [huaPickrellCauchy, hd, withDensity_smul,
    Measure.map_smul _ measurable_huaPickrellCayleyAngle.aemeasurable,
    map_huaPickrellCayleyAngle_jacobian, uniformOn, Real.volume_Ico,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  fun_prop

instance huaPickrellCauchy_probability : IsProbabilityMeasure huaPickrellCauchy := by
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) :=
    uniformOn_probability circularAngleWindow
  have : IsProbabilityMeasure (huaPickrellCauchy.map huaPickrellCayleyAngle) := by
    rw [map_huaPickrellCayleyAngle]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_huaPickrellCayleyAngle.aemeasurable

def huaPickrellCayleyTuple {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => huaPickrellCayleyAngle (x i)

theorem measurable_huaPickrellCayleyTuple (N : ℕ) :
    Measurable (@huaPickrellCayleyTuple N) :=
  measurable_pi_iff.mpr (fun i => measurable_huaPickrellCayleyAngle.comp (measurable_pi_apply i))

theorem measurePreserving_huaPickrellCayleyTuple (N : ℕ) :
    MeasurePreserving (@huaPickrellCayleyTuple N) (independentCoordinates N huaPickrellCauchy)
      (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))) := by
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) :=
    uniformOn_probability circularAngleWindow
  exact measurePreserving_pi (fun _ => huaPickrellCauchy)
    (fun _ => uniformOn (Ico (-Real.pi) Real.pi))
    (fun _ => ⟨measurable_huaPickrellCayleyAngle, map_huaPickrellCayleyAngle⟩)


set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_fin_product {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, (∏ i, f i (x i)) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_map_equiv _ _]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
          have htail : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i)) :=
            Finset.measurable_fun_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
          rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable, ih (fun i => hf i.succ)]
        _ = _ := by rw [Fin.prod_univ_succ]

theorem independentCoordinates_huaPickrellCauchy (N : ℕ) :
    independentCoordinates N huaPickrellCauchy =
      (volume : Measure (Fin N → ℝ)).withDensity (fun x => ∏ i, huaPickrellCauchyDensity (x i)) := by
  unfold independentCoordinates
  apply Measure.pi_eq
  intro s hs
  change ((Measure.pi fun _ : Fin N => (volume : Measure ℝ)).withDensity
    (fun x => ∏ i, huaPickrellCauchyDensity (x i))) (Set.pi univ s) = _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_fin_product (fun _ => measurable_huaPickrellCauchyDensity)]
  simp only [huaPickrellCauchy, withDensity_apply _ (hs _)]

private theorem sqrt_one_add_inv_sq {x : ℝ} (hx : x ≠ 0) :
    Real.sqrt (1 + x⁻¹ ^ 2) = Real.sqrt (1 + x ^ 2) / |x| := by
  have h : 1 + x⁻¹ ^ 2 = (1 + x ^ 2) / x ^ 2 := by
    field_simp
    ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]

/-- The reciprocal angle turns a circular chord into a real difference divided
by the two Cayley factors. This holds on the full-measure off-zero domain. -/
theorem huaPickrellCayley_chord {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖Complex.exp (Complex.I * (huaPickrellCayleyAngle x : ℂ)) -
      Complex.exp (Complex.I * (huaPickrellCayleyAngle y : ℂ))‖ =
      2 * |x - y| / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by
  rw [circular_chord_eq_sine]
  have harg : (huaPickrellCayleyAngle x - huaPickrellCayleyAngle y) / 2 =
      Real.arctan x⁻¹ - Real.arctan y⁻¹ := by unfold huaPickrellCayleyAngle; ring
  have hxs : Real.sqrt (1 + x⁻¹ ^ 2) ≠ 0 := by positivity
  have hys : Real.sqrt (1 + y⁻¹ ^ 2) ≠ 0 := by positivity
  rw [harg, Real.sin_sub, Real.sin_arctan, Real.sin_arctan,
    Real.cos_arctan, Real.cos_arctan]
  have hsin : x⁻¹ / Real.sqrt (1 + x⁻¹ ^ 2) * (1 / Real.sqrt (1 + y⁻¹ ^ 2)) -
      1 / Real.sqrt (1 + x⁻¹ ^ 2) * (y⁻¹ / Real.sqrt (1 + y⁻¹ ^ 2)) =
      (x⁻¹ - y⁻¹) / (Real.sqrt (1 + x⁻¹ ^ 2) * Real.sqrt (1 + y⁻¹ ^ 2)) := by
    field_simp
  have hinv : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [hsin, hinv, abs_mul, abs_div, abs_div, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    sqrt_one_add_inv_sq hx, sqrt_one_add_inv_sq hy,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm y x]
  have hxa : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hya : |y| ≠ 0 := abs_ne_zero.mpr hy
  have hxs' : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have hys' : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
  field_simp


/-- The native `s = 0` Hua–Pickrell one-body factor on real coordinates. -/
def huaPickrellZeroOneBody (β : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-(β * ((N : ℝ) - 1) / 2 + 1))

/-- The native `s = 0` Hua–Pickrell density before normalization, on labelled
Lebesgue coordinates. The interaction counts each unordered pair once. -/
def huaPickrellZeroWeight {N : ℕ} (β : ℝ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i, huaPickrellZeroOneBody β N (x i)) *
    ∏ i : Fin N, ∏ j : Fin N, if i < j then |x i - x j| ^ β else 1)

theorem measurable_huaPickrellZeroWeight {N : ℕ} (β : ℝ) :
    Measurable (@huaPickrellZeroWeight N β) := by
  unfold huaPickrellZeroWeight
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro i _
    unfold huaPickrellZeroOneBody
    fun_prop
  · apply Finset.measurable_fun_prod
    intro i _
    apply Finset.measurable_fun_prod
    intro j _
    split_ifs <;> fun_prop

private def huaPickrellCayleyConstant (β : ℝ) (N : ℕ) : ℝ :=
  (1 / Real.pi) ^ N * ∏ i : Fin N, ∏ j : Fin N, if i < j then (2 : ℝ) ^ β else 1

private theorem huaPickrellCayleyConstant_pos (β : ℝ) (N : ℕ) :
    0 < huaPickrellCayleyConstant β N := by
  unfold huaPickrellCayleyConstant
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs <;> positivity

private theorem prod_ordered_pair_factors {M : Type*} [CommMonoid M] {N : ℕ}
    (a : Fin N → M) :
    (∏ i : Fin N, ∏ j : Fin N, if i < j then a i * a j else 1) =
      ∏ i : Fin N, a i ^ (N - 1) := by
  calc
    _ = (∏ i : Fin N, ∏ j : Fin N, if i < j then a i else 1) *
        (∏ i : Fin N, ∏ j : Fin N, if i < j then a j else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      split_ifs <;> simp_all
    _ = ∏ i : Fin N, ∏ j : Fin N, if j = i then 1 else a i := by
      rw [Finset.prod_comm (f := fun i j : Fin N => if i < j then a j else 1),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt, h.ne']
      · simp [h]
      · simp [h, h.not_gt, h.ne]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hfilter : (Finset.univ.filter fun j : Fin N => j ≠ i) = Finset.univ.erase i := by
        ext j
        simp
      rw [show (fun j : Fin N => if j = i then (1 : M) else a i) =
        (fun j : Fin N => if j ≠ i then a i else 1) by funext j; split_ifs <;> simp_all,
        ← Finset.prod_filter, hfilter, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private theorem huaPickrell_oneBody_cayley (β : ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (1 / Real.pi / (1 + x ^ 2)) * ((Real.sqrt (1 + x ^ 2) ^ β)⁻¹) ^ (N - 1) =
      (1 / Real.pi) * huaPickrellZeroOneBody β N x := by
  have hb : 0 < 1 + x ^ 2 := by positivity
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (Nat.succ_le_of_lt hN) (R := ℝ)
  rw [← Real.rpow_natCast ((Real.sqrt (1 + x ^ 2) ^ β)⁻¹) (N - 1),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le (1 / 2) β,
    ← Real.rpow_neg hb.le, ← Real.rpow_mul hb.le, hcast]
  unfold huaPickrellZeroOneBody
  rw [show -((1 / 2 : ℝ) * β) * ((N : ℝ) - 1) = -(β * ((N : ℝ) - 1) / 2) by ring,
    neg_add, Real.rpow_add hb]
  simp only [Real.rpow_neg hb.le, Real.rpow_one]
  ring

private theorem huaPickrell_cayley_real_density {N : ℕ} (β : ℝ) (x : Fin N → ℝ)
    (hx : ∀ i, x i ≠ 0) :
    (∏ i : Fin N, ∏ j : Fin N, if i < j then
      ‖Complex.exp (Complex.I * (huaPickrellCayleyAngle (x i) : ℂ)) -
        Complex.exp (Complex.I * (huaPickrellCayleyAngle (x j) : ℂ))‖ ^ β else 1) *
    (∏ i, 1 / Real.pi / (1 + (x i) ^ 2)) =
      huaPickrellCayleyConstant β N * ((∏ i, huaPickrellZeroOneBody β N (x i)) *
        ∏ i : Fin N, ∏ j : Fin N, if i < j then |x i - x j| ^ β else 1) := by
  let a (i : Fin N) : ℝ := (Real.sqrt (1 + (x i) ^ 2) ^ β)⁻¹
  let q : Fin N → Fin N → ℝ := fun i j => if i < j then (2 : ℝ) ^ β else 1
  let w : Fin N → Fin N → ℝ := fun i j => if i < j then |x i - x j| ^ β else 1
  let jac : Fin N → ℝ := fun i => 1 / Real.pi / (1 + (x i) ^ 2)
  have hpair (i j : Fin N) :
      (if i < j then
        ‖Complex.exp (Complex.I * (huaPickrellCayleyAngle (x i) : ℂ)) -
          Complex.exp (Complex.I * (huaPickrellCayleyAngle (x j) : ℂ))‖ ^ β else 1) =
        (q i j * w i j) * (if i < j then a i * a j else 1) := by
    dsimp [q, w]
    split_ifs
    · rw [huaPickrellCayley_chord (hx i) (hx j),
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      simp only [a, div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  simp_rw [hpair, Finset.prod_mul_distrib]
  rw [prod_ordered_pair_factors a]
  change ((∏ i, ∏ j, q i j) * (∏ i, ∏ j, w i j)) * (∏ i, a i ^ (N - 1)) * (∏ i, jac i) = _
  calc
    _ = ((∏ i, ∏ j, q i j) * (∏ i, ∏ j, w i j)) * (∏ i, jac i * a i ^ (N - 1)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      have hbody (i : Fin N) : jac i * a i ^ (N - 1) =
          (1 / Real.pi) * huaPickrellZeroOneBody β N (x i) :=
        huaPickrell_oneBody_cayley β (Fin.pos i) (x i)
      simp_rw [hbody, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, huaPickrellCayleyConstant, q, w]
      ring

private theorem ae_huaPickrellCoordinates_ne_zero_volume (N : ℕ) :
    ∀ᵐ x : Fin N → ℝ ∂volume, ∀ i, x i ≠ 0 := by
  change ∀ᵐ x ∂Measure.pi (fun _ : Fin N => (volume : Measure ℝ)), ∀ i, x i ≠ 0
  exact ae_all_iff.mpr (fun i => Measure.ae_eval_ne _ i 0)

private theorem huaPickrell_cayley_density {N : ℕ} (β : ℝ) :
    (fun x : Fin N → ℝ => (∏ i, huaPickrellCauchyDensity (x i)) *
      labelledCircularWeight β (huaPickrellCayleyTuple x)) =ᵐ[(volume : Measure (Fin N → ℝ))]
      ENNReal.ofReal (huaPickrellCayleyConstant β N) • huaPickrellZeroWeight β := by
  filter_upwards [ae_huaPickrellCoordinates_ne_zero_volume N] with x hx
  have hC (i : Fin N) : 0 ≤ 1 / Real.pi / (1 + (x i) ^ 2) := by positivity
  unfold huaPickrellCauchyDensity huaPickrellZeroWeight labelledCircularWeight huaPickrellCayleyTuple
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hC i),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hC i)),
    ← ENNReal.ofReal_mul (huaPickrellCayleyConstant_pos β N).le]
  exact congrArg ENNReal.ofReal ((mul_comm _ _).trans (huaPickrell_cayley_real_density β x hx))


/-- The labelled native `s = 0` Hua–Pickrell measure before normalization. -/
def huaPickrellZeroRaw (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  volume.withDensity (huaPickrellZeroWeight β)

/-- The normalized labelled native `s = 0` Hua–Pickrell law. -/
def huaPickrellZeroLabelledLaw (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (huaPickrellZeroRaw β N univ)⁻¹ • huaPickrellZeroRaw β N

private theorem map_cayley_circular_weight {N : ℕ} (β : ℝ) :
    ((independentCoordinates N huaPickrellCauchy).withDensity
      (labelledCircularWeight β ∘ @huaPickrellCayleyTuple N)).map huaPickrellCayleyTuple =
      (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))).withDensity
        (labelledCircularWeight β) := by
  let hf := measurePreserving_huaPickrellCayleyTuple N
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  exact hf.setLIntegral_comp_preimage hs (measurable_labelledCircularWeight β)

private theorem map_scaled_huaPickrellZeroRaw (β : ℝ) (N : ℕ) :
    (ENNReal.ofReal (huaPickrellCayleyConstant β N) • huaPickrellZeroRaw β N).map
        huaPickrellCayleyTuple =
      (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))).withDensity
        (labelledCircularWeight β) := by
  have hJ : Measurable (fun x : Fin N → ℝ => ∏ i, huaPickrellCauchyDensity (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ =>
      measurable_huaPickrellCauchyDensity.comp (measurable_pi_apply i))
  have hW := (measurable_labelledCircularWeight β).comp (measurable_huaPickrellCayleyTuple N)
  rw [← map_cayley_circular_weight β, independentCoordinates_huaPickrellCauchy,
    ← withDensity_mul volume hJ hW]
  change (ENNReal.ofReal (huaPickrellCayleyConstant β N) • huaPickrellZeroRaw β N).map
      huaPickrellCayleyTuple =
    (volume.withDensity (fun x => (∏ i, huaPickrellCauchyDensity (x i)) *
      labelledCircularWeight β (huaPickrellCayleyTuple x))).map huaPickrellCayleyTuple
  rw [withDensity_congr_ae (huaPickrell_cayley_density β),
    withDensity_smul _ (measurable_huaPickrellZeroWeight β), huaPickrellZeroRaw]

private theorem normalize_smul_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
  rw [Measure.smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (.inl hc₀) (.inl hc_top),
    mul_comm c⁻¹, ENNReal.inv_mul_cancel_right hc₀ hc_top]

/-- The reciprocal Cayley substitution maps the normalized labelled native
Hua–Pickrell law to the project's exact labelled circular beta law. -/
theorem map_huaPickrellZeroLabelledLaw_cayley (β : ℝ) (N : ℕ) :
    (huaPickrellZeroLabelledLaw β N).map huaPickrellCayleyTuple = labelledCircularLaw β N := by
  let c := ENNReal.ofReal (huaPickrellCayleyConstant β N)
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (huaPickrellCayleyConstant_pos β N)).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let μ := c • huaPickrellZeroRaw β N
  have hmap := map_scaled_huaPickrellZeroRaw β N
  have hmass : μ univ =
      ∫⁻ θ, labelledCircularWeight β θ ∂(independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))) := by
    have h := congrArg (fun η : Measure (Fin N → ℝ) => η univ) hmap
    rw [Measure.map_apply (measurable_huaPickrellCayleyTuple N) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  unfold huaPickrellZeroLabelledLaw labelledCircularLaw
  rw [← normalize_smul_measure _ hc₀ hc_top,
    Measure.map_smul _ (measurable_huaPickrellCayleyTuple N).aemeasurable, hmap, hmass]

/-- The labelled native row mapped to the unit-intensity circular coordinates
and then to the unlabelled configuration. -/
def huaPickrellCayleyConfiguration {N : ℕ} (x : Fin N → ℝ) : Configuration :=
  Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * huaPickrellCayleyAngle (x i))

theorem measurable_huaPickrellCayleyConfiguration (N : ℕ) :
    Measurable (@huaPickrellCayleyConfiguration N) := by
  exact (measurable_circularConfigurationTuple N).comp (measurable_huaPickrellCayleyTuple N)

/-- The actual finite circular configuration law is the scaled reciprocal
Cayley pushforward of the native `s = 0` labelled law. -/
theorem map_huaPickrellZeroLabelledLaw_configuration (β : ℝ) (N : ℕ) :
    (huaPickrellZeroLabelledLaw β N).map huaPickrellCayleyConfiguration =
      circularConfigurationLaw β N := by
  let f : (Fin N → ℝ) → Configuration := fun θ =>
    Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * θ i)
  have hf : Measurable f := measurable_circularConfigurationTuple N
  change (huaPickrellZeroLabelledLaw β N).map (f ∘ huaPickrellCayleyTuple) =
    (labelledCircularLaw β N).map f
  rw [← Measure.map_map hf (measurable_huaPickrellCayleyTuple N),
    map_huaPickrellZeroLabelledLaw_cayley]


private def increasingPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private theorem mem_increasingPairs {N : ℕ} (p : Fin N × Fin N) :
    p ∈ increasingPairs N ↔ p.1 < p.2 := by
  simp [increasingPairs]

private theorem prod_increasingPairs {M : Type*} [CommMonoid M] {N : ℕ}
    (f : Fin N → Fin N → M) :
    (∏ p ∈ increasingPairs N, f p.1 p.2) =
      ∏ i : Fin N, ∏ j : Fin N, if i < j then f i j else 1 := by
  rw [increasingPairs, Finset.prod_filter]
  rw [← Finset.univ_product_univ, Finset.prod_product]

/-- The pair product in the labelled density agrees with the filtered index
pair convention of the native ensemble. -/
theorem huaPickrellZeroWeight_eq_indexPairs {N : ℕ} (β : ℝ) (x : Fin N → ℝ) :
    huaPickrellZeroWeight β x = ENNReal.ofReal ((∏ i, huaPickrellZeroOneBody β N (x i)) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), |x p.1 - x p.2| ^ β) := by
  change _ = ENNReal.ofReal ((∏ i, huaPickrellZeroOneBody β N (x i)) *
      ∏ p ∈ increasingPairs N, |x p.1 - x p.2| ^ β)
  rw [prod_increasingPairs (fun i j => |x i - x j| ^ β), huaPickrellZeroWeight]

private def permIncreasingPair {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    Fin N × Fin N :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

private theorem permIncreasingPair_mem {N : ℕ} (σ : Equiv.Perm (Fin N))
    {p : Fin N × Fin N} (hp : p ∈ increasingPairs N) :
    permIncreasingPair σ p ∈ increasingPairs N := by
  rw [mem_increasingPairs] at hp ⊢
  unfold permIncreasingPair
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) (fun he => hp.ne (σ.injective he.symm))

private theorem permIncreasingPair_inverse {N : ℕ} (σ : Equiv.Perm (Fin N))
    {p : Fin N × Fin N} (hp : p ∈ increasingPairs N) :
    permIncreasingPair σ.symm (permIncreasingPair σ p) = p := by
  rw [mem_increasingPairs] at hp
  obtain ⟨i, j⟩ := p
  by_cases h : σ i < σ j
  · simp [permIncreasingPair, h, hp]
  · simp [permIncreasingPair, h, not_lt_of_ge hp.le]

private theorem prod_symmetric_increasingPairs {M : Type*} [CommMonoid M] {N : ℕ}
    (f : Fin N → Fin N → M) (hf : ∀ i j, f i j = f j i) (σ : Equiv.Perm (Fin N)) :
    (∏ p ∈ increasingPairs N, f (σ p.1) (σ p.2)) = ∏ p ∈ increasingPairs N, f p.1 p.2 := by
  apply Finset.prod_nbij' (permIncreasingPair σ) (permIncreasingPair σ.symm)
    (fun _ => permIncreasingPair_mem σ) (fun _ => permIncreasingPair_mem σ.symm)
    (fun _ => permIncreasingPair_inverse σ) (fun p hp => by
      simpa using permIncreasingPair_inverse σ.symm hp)
  intro p _
  unfold permIncreasingPair
  split_ifs
  · rfl
  · exact hf _ _

private def permHuaPickrellTuple {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    Fin N → ℝ := x ∘ σ

private theorem measurable_permHuaPickrellTuple {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (permHuaPickrellTuple σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

theorem huaPickrellZeroWeight_permutation {N : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) : huaPickrellZeroWeight β (x ∘ σ) = huaPickrellZeroWeight β x := by
  rw [huaPickrellZeroWeight_eq_indexPairs, huaPickrellZeroWeight_eq_indexPairs]
  change ENNReal.ofReal ((∏ i, huaPickrellZeroOneBody β N (x (σ i))) *
      ∏ p ∈ increasingPairs N, |x (σ p.1) - x (σ p.2)| ^ β) =
    ENNReal.ofReal ((∏ i, huaPickrellZeroOneBody β N (x i)) *
      ∏ p ∈ increasingPairs N, |x p.1 - x p.2| ^ β)
  rw [Equiv.prod_comp σ (fun i => huaPickrellZeroOneBody β N (x i)),
    prod_symmetric_increasingPairs (fun i j => |x i - x j| ^ β)
      (fun i j => by rw [abs_sub_comm]) σ]

private theorem measurePreserving_permHuaPickrellTuple_volume {N : ℕ}
    (σ : Equiv.Perm (Fin N)) : MeasurePreserving (permHuaPickrellTuple σ)
      (volume : Measure (Fin N → ℝ)) volume := by
  have h : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm :
      (Fin N → ℝ) → (Fin N → ℝ)) = permHuaPickrellTuple σ := by
    funext u i
    simpa only [Equiv.symm_apply_apply, permHuaPickrellTuple, Function.comp_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) σ.symm u (σ i)
  rw [← h]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm

private theorem map_permHuaPickrellTuple_raw {N : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin N)) :
    (huaPickrellZeroRaw β N).map (permHuaPickrellTuple σ) = huaPickrellZeroRaw β N := by
  let hσ := measurePreserving_permHuaPickrellTuple_volume σ
  ext s hs
  rw [huaPickrellZeroRaw, Measure.map_apply hσ.measurable hs,
    withDensity_apply _ (hσ.measurable hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in (permHuaPickrellTuple σ) ⁻¹' s,
        (huaPickrellZeroWeight β ∘ permHuaPickrellTuple σ) x := by
      exact lintegral_congr (fun x => (huaPickrellZeroWeight_permutation β σ x).symm)
    _ = _ := hσ.setLIntegral_comp_preimage hs (measurable_huaPickrellZeroWeight β)


/-- Weyl chamber for the native Hua–Pickrell row coordinates. -/
def huaPickrellDescendingChamber (N : ℕ) : Set (Fin N → ℝ) := {x | Antitone x}

private def huaPickrellStrictChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictAnti x}

theorem measurableSet_huaPickrellDescendingChamber (N : ℕ) :
    MeasurableSet (huaPickrellDescendingChamber N) := by
  simp only [huaPickrellDescendingChamber, Antitone, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : i ≤ j =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

private theorem measurableSet_huaPickrellStrictChamber (N : ℕ) :
    MeasurableSet (huaPickrellStrictChamber N) := by
  simp only [huaPickrellStrictChamber, StrictAnti, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ : i < j =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- Sorting into the descending chamber, realized by an actual permutation
of the native coordinate list. -/
def huaPickrellDescendingSort {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  x ∘ Tuple.sort (fun i => -x i)

theorem antitone_huaPickrellDescendingSort {N : ℕ} (x : Fin N → ℝ) :
    Antitone (huaPickrellDescendingSort x) := by
  intro i j hij
  simpa only [huaPickrellDescendingSort, Function.comp_apply, neg_le_neg_iff] using
    Tuple.monotone_sort (fun i => -x i) hij

private theorem huaPickrellDescendingSort_eq_perm {N : ℕ} {x : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hσ : Antitone (permHuaPickrellTuple σ x)) :
    huaPickrellDescendingSort x = permHuaPickrellTuple σ x :=
  Tuple.unique_antitone (antitone_huaPickrellDescendingSort x) hσ

theorem measurable_huaPickrellDescendingSort (N : ℕ) :
    Measurable (@huaPickrellDescendingSort N) := by
  intro s hs
  have h : huaPickrellDescendingSort ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin N),
        permHuaPickrellTuple σ ⁻¹' huaPickrellDescendingChamber N ∩
        permHuaPickrellTuple σ ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · exact fun hx => ⟨Tuple.sort (fun i => -x i), antitone_huaPickrellDescendingSort x, hx⟩
    · rintro ⟨σ, hσ, hx⟩
      simpa only [huaPickrellDescendingSort_eq_perm hσ] using hx
  rw [h]
  exact MeasurableSet.iUnion fun σ =>
    ((measurable_permHuaPickrellTuple σ) (measurableSet_huaPickrellDescendingChamber N)).inter
    ((measurable_permHuaPickrellTuple σ) hs)

private theorem ae_huaPickrell_product_volume_injective (N : ℕ) :
    ∀ᵐ x : Fin N → ℝ ∂volume, Function.Injective x := by
  let f : (Fin N → ℝ) → ℝ≥0∞ := fun x => ∏ i, huaPickrellCauchyDensity (x i)
  have hf : Measurable f := Finset.measurable_fun_prod _ (fun i _ =>
    measurable_huaPickrellCauchyDensity.comp (measurable_pi_apply i))
  have hf_pos : ∀ x, f x ≠ 0 := by
    intro x
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (ENNReal.ofReal_pos.mpr (by positivity :
      0 < 1 / Real.pi / (1 + (x i) ^ 2))).ne'
  have hac : (volume : Measure (Fin N → ℝ)) ≪ independentCoordinates N huaPickrellCauchy := by
    rw [independentCoordinates_huaPickrellCauchy]
    exact withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ hf_pos)
  have : NullSingletonClass huaPickrellCauchy := by
    unfold huaPickrellCauchy
    infer_instance
  exact hac.ae_le (ae_independentCoordinates_injective N huaPickrellCauchy)

private theorem pairwiseDisjoint_huaPickrellStrictChambers (N : ℕ) :
    Pairwise (fun σ τ : Equiv.Perm (Fin N) => Disjoint
      (permHuaPickrellTuple σ ⁻¹' huaPickrellStrictChamber N)
      (permHuaPickrellTuple τ ⁻¹' huaPickrellStrictChamber N)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro x hxσ hxτ
  have hu : StrictAnti (permHuaPickrellTuple σ x) := hxσ
  have hv : StrictAnti (permHuaPickrellTuple τ x) := hxτ
  have he := Tuple.unique_antitone hu.antitone hv.antitone
  have hx : Function.Injective x := by
    intro i j hij
    apply σ.symm.injective
    apply hu.injective
    simpa only [permHuaPickrellTuple, Function.comp_apply, Equiv.apply_symm_apply] using hij
  apply hστ
  apply Equiv.ext
  intro i
  exact hx (congrFun he i)

private theorem ae_mem_huaPickrellStrictChambers (β : ℝ) (N : ℕ) :
    ∀ᵐ x ∂huaPickrellZeroRaw β N,
      x ∈ ⋃ σ : Equiv.Perm (Fin N), permHuaPickrellTuple σ ⁻¹' huaPickrellStrictChamber N := by
  have h := (withDensity_absolutelyContinuous volume (huaPickrellZeroWeight β)).ae_le
    (ae_huaPickrell_product_volume_injective N)
  filter_upwards [h] with x hx
  refine mem_iUnion.mpr ⟨Tuple.sort (fun i => -x i), ?_⟩
  exact (antitone_huaPickrellDescendingSort x).strictAnti_of_injective
    (hx.comp (Tuple.sort (fun i => -x i)).injective)

/-- The native raw chamber measure, expressed directly on ambient coordinates. -/
def huaPickrellZeroChamberRaw (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume.restrict (huaPickrellDescendingChamber N)).withDensity (huaPickrellZeroWeight β)

/-- The normalized native `s = 0` row law in decreasing coordinate order. -/
def huaPickrellZeroChamberLaw (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (huaPickrellZeroChamberRaw β N univ)⁻¹ • huaPickrellZeroChamberRaw β N

private theorem huaPickrell_raw_restrict_strict_eq_chamber (β : ℝ) (N : ℕ) :
    (huaPickrellZeroRaw β N).restrict (huaPickrellStrictChamber N) =
      huaPickrellZeroChamberRaw β N := by
  have h := (withDensity_absolutelyContinuous volume (huaPickrellZeroWeight β)).ae_le
    (ae_huaPickrell_product_volume_injective N)
  have he : huaPickrellStrictChamber N =ᵐ[huaPickrellZeroRaw β N]
      huaPickrellDescendingChamber N := by
    filter_upwards [h] with x hx
    exact eq_iff_iff.mpr ⟨fun (h : StrictAnti x) => h.antitone,
      fun (h : Antitone x) => h.strictAnti_of_injective hx⟩
  rw [Measure.restrict_congr_set he, huaPickrellZeroRaw,
    restrict_withDensity (measurableSet_huaPickrellDescendingChamber N), huaPickrellZeroChamberRaw]

private theorem map_huaPickrellZeroRaw_descendingSort (β : ℝ) (N : ℕ) :
    (huaPickrellZeroRaw β N).map huaPickrellDescendingSort =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞) • huaPickrellZeroChamberRaw β N := by
  let μ := huaPickrellZeroRaw β N
  let R := huaPickrellStrictChamber N
  let Rσ := fun σ : Equiv.Perm (Fin N) => permHuaPickrellTuple σ ⁻¹' R
  have hR : MeasurableSet R := measurableSet_huaPickrellStrictChamber N
  have hμ : μ = ∑ σ : Equiv.Perm (Fin N), μ.restrict (Rσ σ) := by
    calc
      μ = μ.restrict (⋃ σ, Rσ σ) :=
        (Measure.restrict_eq_self_of_ae_mem (ae_mem_huaPickrellStrictChambers β N)).symm
      _ = _ := by
        rw [Measure.restrict_iUnion (pairwiseDisjoint_huaPickrellStrictChambers N)
          (fun σ => (measurable_permHuaPickrellTuple σ) hR), Measure.sum_fintype]
  have hbranch (σ : Equiv.Perm (Fin N)) : (μ.restrict (Rσ σ)).map huaPickrellDescendingSort =
      huaPickrellZeroChamberRaw β N := by
    have he : huaPickrellDescendingSort =ᵐ[μ.restrict (Rσ σ)] permHuaPickrellTuple σ := by
      filter_upwards [ae_restrict_mem ((measurable_permHuaPickrellTuple σ) hR)] with x hx
      exact huaPickrellDescendingSort_eq_perm (show StrictAnti (permHuaPickrellTuple σ x) from hx).antitone
    rw [Measure.map_congr he, ← Measure.restrict_map (measurable_permHuaPickrellTuple σ) hR,
      map_permHuaPickrellTuple_raw β σ]
    exact huaPickrell_raw_restrict_strict_eq_chamber β N
  change μ.map huaPickrellDescendingSort = _
  conv_lhs => rw [hμ]
  rw [Measure.map_finset_sum (measurable_huaPickrellDescendingSort N).aemeasurable]
  simp_rw [hbranch, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]

/-- The normalized labelled law becomes the normalized native chamber law
under descending sorting. Hyperplanes with repeated coordinates are null. -/
theorem map_huaPickrellZeroLabelledLaw_descendingSort (β : ℝ) (N : ℕ) :
    (huaPickrellZeroLabelledLaw β N).map huaPickrellDescendingSort =
      huaPickrellZeroChamberLaw β N := by
  have hmap := map_huaPickrellZeroRaw_descendingSort β N
  have hsort := measurable_huaPickrellDescendingSort N
  have hmass := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) hmap
  rw [Measure.map_apply hsort MeasurableSet.univ, preimage_univ] at hmass
  rw [huaPickrellZeroLabelledLaw, huaPickrellZeroChamberLaw,
    Measure.map_smul _ hsort.aemeasurable, hmap, hmass]
  exact normalize_smul_measure _ (by simp) (by simp)

/-- Descending sorting only permutes labels, so the final point configuration
agrees before and after sorting. -/
theorem huaPickrellCayleyConfiguration_descendingSort {N : ℕ} (x : Fin N → ℝ) :
    huaPickrellCayleyConfiguration (huaPickrellDescendingSort x) =
      huaPickrellCayleyConfiguration x := by
  apply Configuration.ext_measure
  exact Equiv.sum_comp (Tuple.sort (fun i => -x i)) (fun i =>
    Measure.dirac ((N : ℝ) / (2 * Real.pi) * huaPickrellCayleyAngle (x i)))

/-- The finite circular configuration law is the scaled reciprocal Cayley
pushforward of the actual normalized descending Hua–Pickrell row density. -/
theorem map_huaPickrellZeroChamberLaw_configuration (β : ℝ) (N : ℕ) :
    (huaPickrellZeroChamberLaw β N).map huaPickrellCayleyConfiguration =
      circularConfigurationLaw β N := by
  rw [← map_huaPickrellZeroLabelledLaw_descendingSort,
    Measure.map_map (measurable_huaPickrellCayleyConfiguration N)
      (measurable_huaPickrellDescendingSort N)]
  have h : @huaPickrellCayleyConfiguration N ∘ huaPickrellDescendingSort =
      huaPickrellCayleyConfiguration := funext huaPickrellCayleyConfiguration_descendingSort
  rw [h, map_huaPickrellZeroLabelledLaw_configuration]


/-- The exact labelled native density normalizes to a probability for positive
β, including the empty row. -/
theorem huaPickrellZeroLabelledLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (huaPickrellZeroLabelledLaw β N) := by
  have : IsProbabilityMeasure ((huaPickrellZeroLabelledLaw β N).map huaPickrellCayleyTuple) := by
    rw [map_huaPickrellZeroLabelledLaw_cayley]
    exact labelledCircularLaw_probability hβ N
  exact Measure.isProbabilityMeasure_of_map (measurable_huaPickrellCayleyTuple N).aemeasurable

/-- The corresponding descending row law is also a probability. -/
theorem huaPickrellZeroChamberLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (huaPickrellZeroChamberLaw β N) := by
  have : IsProbabilityMeasure (huaPickrellZeroLabelledLaw β N) :=
    huaPickrellZeroLabelledLaw_probability hβ N
  rw [← map_huaPickrellZeroLabelledLaw_descendingSort]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_huaPickrellDescendingSort N).aemeasurable).2
    inferInstance


/-- The canonical half-open branch assigns the left endpoint to the native
coordinate zero. Positive and negative nonzero inputs keep their reciprocal
arctangent values. -/
def huaPickrellPrincipalCayleyAngle (x : ℝ) : ℝ :=
  if x = 0 then -Real.pi else huaPickrellCayleyAngle x

theorem huaPickrellPrincipalCayleyAngle_range :
    range huaPickrellPrincipalCayleyAngle = Ico (-Real.pi) Real.pi \ {0} := by
  ext θ
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp [huaPickrellPrincipalCayleyAngle, hx, Real.pi_pos, Real.pi_ne_zero]
    · rw [huaPickrellPrincipalCayleyAngle, ite_eq_right hx]
      have h : huaPickrellCayleyAngle x ∈ Ioo (-Real.pi) Real.pi \ {0} := by
        rw [← huaPickrellCayleyAngle_image]
        exact ⟨x, by simpa using hx, rfl⟩
      exact ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩
  · intro hθ
    by_cases hl : θ = -Real.pi
    · exact ⟨0, by simp [huaPickrellPrincipalCayleyAngle, hl]⟩
    · have h : θ ∈ huaPickrellCayleyAngle '' ({0}ᶜ : Set ℝ) := by
        rw [huaPickrellCayleyAngle_image]
        exact ⟨⟨lt_of_le_of_ne hθ.1.1 (Ne.symm hl), hθ.1.2⟩, hθ.2⟩
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, by simpa [huaPickrellPrincipalCayleyAngle, show x ≠ 0 by simpa using hx]⟩

theorem measurable_huaPickrellPrincipalCayleyAngle : Measurable huaPickrellPrincipalCayleyAngle :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_huaPickrellCayleyAngle

theorem ae_huaPickrellZeroChamberLaw_ne_zero (β : ℝ) (N : ℕ) :
    ∀ᵐ x ∂huaPickrellZeroChamberLaw β N, ∀ i, x i ≠ 0 := by
  unfold huaPickrellZeroChamberLaw huaPickrellZeroChamberRaw
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le
    (ae_restrict_of_ae (ae_huaPickrellCoordinates_ne_zero_volume N))

/-- Unit-intensity coordinates using the actual endpoint of the principal cut. -/
def huaPickrellPrincipalCayleyConfiguration {N : ℕ} (x : Fin N → ℝ) : Configuration :=
  Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * huaPickrellPrincipalCayleyAngle (x i))

theorem measurable_huaPickrellPrincipalCayleyConfiguration (N : ℕ) :
    Measurable (@huaPickrellPrincipalCayleyConfiguration N) := by
  apply (measurable_circularConfigurationTuple N).comp
  exact measurable_pi_iff.mpr (fun i =>
    measurable_huaPickrellPrincipalCayleyAngle.comp (measurable_pi_apply i))

/-- The endpoint choice at the native singleton leaves the circular law
unchanged. -/
theorem map_huaPickrellZeroChamberLaw_principalConfiguration (β : ℝ) (N : ℕ) :
    (huaPickrellZeroChamberLaw β N).map huaPickrellPrincipalCayleyConfiguration =
      circularConfigurationLaw β N := by
  have h : @huaPickrellPrincipalCayleyConfiguration N =ᵐ[huaPickrellZeroChamberLaw β N]
      huaPickrellCayleyConfiguration := by
    filter_upwards [ae_huaPickrellZeroChamberLaw_ne_zero β N] with x hx
    simp [huaPickrellPrincipalCayleyConfiguration, huaPickrellCayleyConfiguration,
      huaPickrellPrincipalCayleyAngle, hx]
  rw [Measure.map_congr h, map_huaPickrellZeroChamberLaw_configuration]

end
end SineBetaDLR
end
