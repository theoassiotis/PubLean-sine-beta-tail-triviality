module

public import SineBetaDLR.ExteriorNormalization

/-! # Partition normalization on a bounded Borel count fibre -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- A Borel representative of the canonical move whenever the exact limit
exists. The extended-real limsup permits a total Borel definition. -/
def windowDescentBorelMove (Λ : Window) (γ η : Configuration) : ℝ :=
  (limsup (fun p : ℕ => (truncatedMove Λ p η γ : EReal)) atTop).toReal

theorem measurable_windowDescentBorelMove (Λ : Window) (γ : Configuration) :
    Measurable (windowDescentBorelMove Λ γ) := by
  unfold windowDescentBorelMove
  apply Measurable.ereal_toReal
  apply Measurable.limsup
  intro p
  exact continuous_coe_real_ereal.measurable.comp ((measurable_truncatedMove Λ p).comp
    (measurable_id.prodMk measurable_const))

theorem IsMoveLimit.windowDescentBorelMove_eq {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M) {η : Configuration}
    (hη : η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier)) :
    windowDescentBorelMove Λ γ η = M η := by
  have h : Tendsto (fun p : ℕ => truncatedMove Λ p η γ) atTop (𝓝 (M η)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hM ε hε] with p hp
    simpa only [Real.dist_eq] using hp.2.2 η hη
  have hE : Tendsto (fun p : ℕ => (truncatedMove Λ p η γ : EReal)) atTop
      (𝓝 (M η : EReal)) := continuous_coe_real_ereal.continuousAt.tendsto.comp h
  rw [windowDescentBorelMove, hE.limsup_eq, EReal.toReal_coe]

theorem IsMoveLimit.windowDescentBorelMove_isMoveLimit {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M) :
    IsMoveLimit Λ γ (windowDescentBorelMove Λ γ) := by
  intro ε hε
  filter_upwards [hM ε hε] with p hp
  exact ⟨hp.1, hp.2.1, fun η hη => (hM.windowDescentBorelMove_eq hη).symm ▸ hp.2.2 η hη⟩

theorem measurable_windowDescentGibbsWeight (β : ℝ) (Λ : Window)
    {M : Configuration → ℝ} (hM : Measurable M) : Measurable (gibbsWeight β Λ M) := by
  unfold gibbsWeight
  let hH := measurable_interiorHamiltonian Λ
  exact Measurable.ite (measurableSet_eq_fun hH measurable_const) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hH.ereal_toReal.add hM).const_mul (-β))))

private theorem truncatedMove_bounded_below (Λ : Window) (p : ℕ) (γ : Configuration) (j : ℕ) :
    ∃ c : ℝ, ∀ η ∈ Configuration.fibre Λ.carrier j, c ≤ truncatedMove Λ p η γ := by
  let T := cutoff p \ Λ.carrier
  have hT : MeasurableSet T := measurableSet_Icc.diff Λ.measurable
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Icc _ _).subset sdiff_subset
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (Λ.bounded.union hbT)
  let D := 1 + 2 * |R|
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg R))
  have hlog : ∀ x ∈ Λ.carrier, ∀ y ∈ T, -Real.log D ≤ logKernel (x - y) := by
    intro x hx y hy
    have hx' : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x (Or.inl hx)
    have hy' : |y| ≤ R := by simpa [Real.norm_eq_abs] using hR y (Or.inr hy)
    have hxy : |x - y| ≤ D := by
      have hAbs := abs_sub x y
      dsimp [D]
      linarith [le_abs_self R]
    by_cases hz : |x - y| = 0
    · simpa [logKernel, hz] using Real.log_nonneg hD
    · exact neg_le_neg (Real.log_le_log ((abs_nonneg _).lt_of_ne (Ne.symm hz)) hxy)
  let l := γ.measure.real T * -Real.log D
  let E (x : ℝ) := ∫ y in T, logKernel (x - y) ∂γ.measure
  have hE : ∀ x ∈ Λ.carrier, l ≤ E x := by
    intro x hx
    have h := setIntegral_mono_on (γ.integrable_restrict_bounded hT hbT (fun _ => -Real.log D))
      (γ.integrable_restrict_bounded hT hbT (fun y => logKernel (x - y))) hT (hlog x hx)
    simpa only [E, l, setIntegral_const, smul_eq_mul] using h
  refine ⟨(j : ℝ) * l - (∫ x in Λ.carrier, E x ∂γ.measure), ?_⟩
  intro η hη
  have h := setIntegral_mono_on
    (η.integrable_restrict_bounded Λ.measurable Λ.bounded (fun _ => l))
    (η.integrable_restrict_bounded Λ.measurable Λ.bounded E) Λ.measurable hE
  have hMass : η.measure.real Λ.carrier = (j : ℝ) := by simp [Measure.real, hη.2]
  rw [setIntegral_const, smul_eq_mul, hMass] at h
  exact sub_le_sub_right h _

/-- Uniform convergence bounds the canonical move below on the whole
fixed-count fibre, including near the boundary of a nonclosed Borel window. -/
theorem IsMoveLimit.windowDescent_bounded_below {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M) :
    ∃ c : ℝ, ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier), c ≤ M η := by
  obtain ⟨p, hp⟩ := (hM 1 zero_lt_one).exists
  obtain ⟨c, hc⟩ := truncatedMove_bounded_below Λ p γ (γ.count Λ.carrier)
  refine ⟨c - 1, fun η hη => ?_⟩
  have h₁ := hc η hη
  have h₂ := (abs_lt.mp (hp.2.2 η hη)).2
  linarith

/-- Uniform move convergence yields a positive finite Gibbs partition on
any bounded Borel window of positive volume. Compactness is unnecessary. -/
theorem IsMoveLimit.windowDescent_partition_pos_lt_top {β : ℝ} (hβ : 0 < β)
    {Λ : Window} {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M) :
    0 < partition β Λ γ M ∧ partition β Λ γ M < ⊤ := by
  let μ := binomial Λ (γ.count Λ.carrier)
  have hAE : gibbsWeight β Λ M =ᵐ[μ] gibbsWeight β Λ (windowDescentBorelMove Λ γ) := by
    filter_upwards [ae_binomial_mem_fibre Λ (γ.count Λ.carrier)] with η hη
    rw [gibbsWeight, gibbsWeight, hM.windowDescentBorelMove_eq hη]
  obtain ⟨cM, hcM⟩ := hM.windowDescent_bounded_below
  obtain ⟨cH, hcH⟩ := interiorHamiltonian_bounded_below Λ (γ.count Λ.carrier)
  have hBound : ∀ᵐ η ∂μ, gibbsWeight β Λ M η ≤ ENNReal.ofReal (Real.exp (-β * (cH+cM))) := by
    filter_upwards [ae_binomial_mem_fibre Λ (γ.count Λ.carrier),
      ae_binomial_simple Λ (γ.count Λ.carrier)] with η hη hs
    have hLower := add_le_add (hcH η hη hs) (hcM η hη)
    unfold gibbsWeight
    split
    · exact bot_le
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr hβ.le)))
  constructor
  · unfold partition
    rw [lintegral_congr_ae hAE]
    by_contra! h
    have hzero := (lintegral_eq_zero_iff
      (measurable_windowDescentGibbsWeight β Λ (measurable_windowDescentBorelMove Λ γ))).mp
      (le_antisymm h bot_le)
    obtain ⟨η, hs, hz⟩ := ((ae_binomial_simple Λ (γ.count Λ.carrier)).and hzero).exists
    exact (gibbsWeight_pos_of_simple hs).ne' hz
  · unfold partition
    exact (lintegral_mono_ae hBound).trans_lt (by simp [μ])

end
end SineBetaDLR
end
