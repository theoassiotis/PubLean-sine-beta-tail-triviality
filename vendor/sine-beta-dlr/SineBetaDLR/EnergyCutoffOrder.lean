module

public import SineBetaDLR.ElectricEnergy
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The order-theoretic input from a cutoff comparison. It is a premise, not
an assertion of the analytic planar truncation estimate. -/
def VanishingCutoffComparison (f : ℝ → EReal) (err : ℝ → ℝ) : Prop :=
  ∀ α η : ℝ, 0 < α → α < η → η < 1 → f α < ⊤ →
    f η ≤ f α + (err η : EReal)

/-- A comparison restricted to finite upper cutoff energies extends to the
infinite case because the error is real valued. -/
theorem VanishingCutoffComparison.le {f : ℝ → EReal} {err : ℝ → ℝ}
    (h : VanishingCutoffComparison f err) {α η : ℝ}
    (hα : 0 < α) (hαη : α < η) (hη : η < 1) :
    f η ≤ f α + (err η : EReal) := by
  by_cases hf : f α = ⊤
  · simp only [hf, EReal.top_add_coe, le_top]
  · exact h α η hα hαη hη (lt_top_iff_ne_top.mpr hf)

/-- Every fixed cutoff, minus its real comparison error, is below the lower
cutoff limit. This includes both infinite possibilities for the liminf. -/
theorem VanishingCutoffComparison.sub_error_le_liminf
    {f : ℝ → EReal} {err : ℝ → ℝ} (h : VanishingCutoffComparison f err)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    f η - (err η : EReal) ≤ liminf f (𝓝[>] (0 : ℝ)) := by
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hη)] with α hα hαη
  exact EReal.sub_le_of_le_add (h.le hα hαη hη1)

/-- An extended-real function with a vanishing one-sided comparison error has
a cutoff limit. No a priori finiteness or boundedness of the values is assumed. -/
theorem VanishingCutoffComparison.tendsto_liminf
    {f : ℝ → EReal} {err : ℝ → ℝ} (h : VanishingCutoffComparison f err)
    (herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (liminf f (𝓝[>] (0 : ℝ)))) := by
  let L := liminf f (𝓝[>] (0 : ℝ))
  have he : Tendsto (fun η => (err η : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
    simpa using EReal.tendsto_coe.mpr herr
  have ht : Tendsto (fun η => L + (err η : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have ha := (EReal.continuousAt_add (p := (L, (0 : EReal)))
      (Or.inr (by simp)) (Or.inr (by simp))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds he)
    change Tendsto (fun η => L + (err η : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (L + 0)) at ha
    simpa only [add_zero] using ha
  have hmajor : ∀ᶠ η in 𝓝[>] (0 : ℝ), f η ≤ L + (err η : EReal) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with η hη hη1
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp (h.sub_error_le_liminf hη hη1)
  apply tendsto_of_le_liminf_of_limsup_le le_rfl
  exact (limsup_le_limsup hmajor).trans_eq ht.limsup_eq

theorem VanishingCutoffComparison.exists_limit
    {f : ℝ → EReal} {err : ℝ → ℝ} (h : VanishingCutoffComparison f err)
    (herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ e : EReal, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 e) :=
  ⟨_, h.tendsto_liminf herr⟩

/-- Nonnegativity of the integral in the exact normalization
`(2R)⁻¹(2π)⁻¹` gives the elementary fixed-cutoff lower bound. -/
theorem log_le_stripEnergy (γ : Configuration) (E : Plane → Plane) (ε R : ℝ) :
    (Real.log ε : EReal) ≤ stripEnergy γ E ε R := by
  unfold stripEnergy
  simpa only [zero_add, add_zero, add_comm] using add_le_add_right
    (EReal.coe_ennreal_nonneg
      (ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹) *
        ∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ E ε X‖ ^ 2)))
    (Real.log ε : EReal)

theorem log_le_cutoffEnergy (γ : Configuration) (E : Plane → Plane) (ε : ℝ) :
    (Real.log ε : EReal) ≤ cutoffEnergy γ E ε := by
  have hl : (Real.log ε : EReal) ≤ liminf (stripEnergy γ E ε) atTop :=
    le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall (fun R => log_le_stripEnergy γ E ε R))
  exact hl.trans liminf_le_limsup

/-- The precise planar PS Proposition 2.4 comparison used in the order
argument, with its analytic content deliberately left as an explicit premise. -/
def PlanarCutoffComparison (γ : Configuration) (E : Plane → Plane) (C : ℝ) : Prop :=
  VanishingCutoffComparison (cutoffEnergy γ E) (fun η => C * Real.sqrt η)

theorem tendsto_sqrt_error_zero (C : ℝ) :
    Tendsto (fun η : ℝ => C * Real.sqrt η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using hs.const_mul C

/-- Definitions 2.5--2.6 have a well-defined extended-real cutoff limit for
every field satisfying the explicitly supplied planar comparison. -/
theorem exists_isFieldEnergy_of_planarCutoffComparison {γ : Configuration}
    {E : Plane → Plane} {C : ℝ} (h : PlanarCutoffComparison γ E C) :
    ∃ e : EReal, IsFieldEnergy γ E e :=
  h.exists_limit (tendsto_sqrt_error_zero C)

/-- A chosen positive cutoff produces a finite lower bound on every resulting
field value, including when the value is `+∞`. -/
theorem IsFieldEnergy.ge_fixed_cutoff {γ : Configuration} {E : Plane → Plane}
    {C : ℝ} (h : PlanarCutoffComparison γ E C) {e : EReal}
    (he : IsFieldEnergy γ E e) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ((Real.log η - C * Real.sqrt η : ℝ) : EReal) ≤ e := by
  have hl := h.sub_error_le_liminf hη hη1
  rw [show liminf (cutoffEnergy γ E) (𝓝[>] (0 : ℝ)) = e from he.liminf_eq] at hl
  rw [EReal.coe_sub]
  exact (EReal.sub_le_sub (log_le_cutoffEnergy γ E η) le_rfl).trans hl

/-- The fixed cutoff `1/2` is universal across fields whenever `C` is. -/
def electricCutoffLowerBound (C : ℝ) : ℝ :=
  Real.log (1 / 2 : ℝ) - C * Real.sqrt (1 / 2 : ℝ)

theorem IsFieldEnergy.ge_electricCutoffLowerBound {γ : Configuration}
    {E : Plane → Plane} {C : ℝ} (h : PlanarCutoffComparison γ E C)
    {e : EReal} (he : IsFieldEnergy γ E e) :
    (electricCutoffLowerBound C : EReal) ≤ e :=
  he.ge_fixed_cutoff h (by norm_num) (by norm_num)

theorem pointEnergy_ge_of_planarCutoffComparison (q : ℝ) (γ : Configuration) (C : ℝ)
    (h : ∀ E : Plane → Plane, LocallyLq q E → DivergenceCompatible γ E →
      PlanarCutoffComparison γ E C) :
    (electricCutoffLowerBound C : EReal) ≤ pointEnergy q γ := by
  apply le_sInf
  rintro e ⟨E, hq, hd, he⟩
  exact he.ge_electricCutoffLowerBound (h E hq hd)

/-- Strict upper bounds on the infimum are realized by an admissible field
value. The statement is valid also for the empty admissible set. -/
theorem pointEnergy_lt_iff (q : ℝ) (γ : Configuration) (a : EReal) :
    pointEnergy q γ < a ↔ ∃ E : Plane → Plane, ∃ e : EReal,
      LocallyLq q E ∧ DivergenceCompatible γ E ∧ IsFieldEnergy γ E e ∧ e < a := by
  rw [pointEnergy, sInf_lt_iff]
  constructor
  · rintro ⟨e, ⟨E, hq, hd, he⟩, hea⟩
    exact ⟨E, e, hq, hd, he, hea⟩
  · rintro ⟨E, e, hq, hd, he, hea⟩
    exact ⟨e, ⟨E, hq, hd, he⟩, hea⟩

theorem IsFieldEnergy.ne_bot_of_planarCutoffComparison {γ : Configuration}
    {E : Plane → Plane} {C : ℝ} (h : PlanarCutoffComparison γ E C)
    {e : EReal} (he : IsFieldEnergy γ E e) : e ≠ ⊥ := by
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (he.ge_electricCutoffLowerBound h))

theorem pointEnergy_ne_bot_of_planarCutoffComparison (q : ℝ) (γ : Configuration) (C : ℝ)
    (h : ∀ E : Plane → Plane, LocallyLq q E → DivergenceCompatible γ E →
      PlanarCutoffComparison γ E C) : pointEnergy q γ ≠ ⊥ := by
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le
    (pointEnergy_ge_of_planarCutoffComparison q γ C h))

/-- A finite point-energy upper bound supplies a genuinely real field-energy
witness; the finite lower bound rules out a spurious `-∞` witness. -/
theorem exists_real_isFieldEnergy_of_pointEnergy_lt_top
    (q : ℝ) (γ : Configuration) (C : ℝ)
    (h : ∀ E : Plane → Plane, LocallyLq q E → DivergenceCompatible γ E →
      PlanarCutoffComparison γ E C) (hf : pointEnergy q γ < ⊤) :
    ∃ E : Plane → Plane, ∃ e : ℝ,
      LocallyLq q E ∧ DivergenceCompatible γ E ∧ IsFieldEnergy γ E (e : EReal) := by
  obtain ⟨E, e, hq, hd, he, het⟩ := (pointEnergy_lt_iff q γ ⊤).mp hf
  have heb := he.ne_bot_of_planarCutoffComparison (h E hq hd)
  lift e to ℝ using ⟨het.ne, heb⟩
  exact ⟨E, e, hq, hd, he⟩

theorem pointEnergy_lt_coe_iff (q : ℝ) (γ : Configuration) (C a : ℝ)
    (h : ∀ E : Plane → Plane, LocallyLq q E → DivergenceCompatible γ E →
      PlanarCutoffComparison γ E C) :
    pointEnergy q γ < (a : EReal) ↔ ∃ E : Plane → Plane, ∃ e : ℝ,
      LocallyLq q E ∧ DivergenceCompatible γ E ∧ IsFieldEnergy γ E (e : EReal) ∧ e < a := by
  constructor
  · intro hf
    obtain ⟨E, e, hq, hd, he, hea⟩ := (pointEnergy_lt_iff q γ (a : EReal)).mp hf
    have het : e ≠ ⊤ := ne_of_lt (hea.trans (EReal.coe_lt_top _))
    have heb := he.ne_bot_of_planarCutoffComparison (h E hq hd)
    lift e to ℝ using ⟨het, heb⟩
    exact ⟨E, e, hq, hd, he, EReal.coe_lt_coe_iff.mp hea⟩
  · rintro ⟨E, e, hq, hd, he, hea⟩
    exact (pointEnergy_lt_iff q γ (a : EReal)).mpr
      ⟨E, (e : EReal), hq, hd, he, EReal.coe_lt_coe_iff.mpr hea⟩

/-- A single planar comparison constant for the admissible fields gives the
universal finite lower bound used after Definition 2.6. -/
theorem universal_lower_bound_of_planarCutoffComparison (q C : ℝ)
    (h : ∀ (γ : Configuration) (E : Plane → Plane), LocallyLq q E →
      DivergenceCompatible γ E → PlanarCutoffComparison γ E C) :
    ∃ Cel : ℝ, 0 ≤ Cel ∧
      (∀ (γ : Configuration) (E : Plane → Plane) (e : EReal),
        LocallyLq q E → DivergenceCompatible γ E → IsFieldEnergy γ E e → (-Cel : EReal) ≤ e) ∧
      ∀ γ : Configuration, (-Cel : EReal) ≤ pointEnergy q γ := by
  let Cel := max 0 (-electricCutoffLowerBound C)
  have hb : (-Cel : ℝ) ≤ electricCutoffLowerBound C := by
    have hm := le_max_right (0 : ℝ) (-electricCutoffLowerBound C)
    dsimp [Cel]
    linarith
  have hbE : (-Cel : EReal) ≤ (electricCutoffLowerBound C : EReal) := by
    exact_mod_cast hb
  refine ⟨Cel, le_max_left _ _, ?_, ?_⟩
  · intro γ E e hq hd he
    exact hbE.trans (he.ge_electricCutoffLowerBound (h γ E hq hd))
  · intro γ
    exact hbE.trans (pointEnergy_ge_of_planarCutoffComparison q γ C (h γ))

end
end SineBetaDLR
end
