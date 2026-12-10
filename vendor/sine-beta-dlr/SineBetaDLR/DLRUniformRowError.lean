module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {T : Type*}

def rowErrorAt (u : ℕ → T) (f g : T → ℝ) : ℝ≥0∞ :=
  ⨆ j : ℕ, ENNReal.ofReal |f (u j) - g (u j)|

/-- Clipping at one keeps the uniform row error integrable independently of
the magnitude of the potentials. The dense set gives a Borel error. -/
def clippedUniformRowError (u : ℕ → T) (f g : T → ℝ) : ℝ≥0∞ :=
  min 1 (rowErrorAt u f g)

theorem clippedUniformRowError_le_one (u : ℕ → T) (f g : T → ℝ) :
    clippedUniformRowError u f g ≤ 1 := min_le_left _ _

theorem clippedUniformRowError_le_of_abs_le (u : ℕ → T) {f g : T → ℝ} {B : ℝ}
    (h : ∀ t, |f t - g t| ≤ B) :
    clippedUniformRowError u f g ≤ ENNReal.ofReal B :=
  (min_le_right _ _).trans (iSup_le fun j => ENNReal.ofReal_le_ofReal (h (u j)))

theorem measurable_clippedUniformRowError {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → T) {f g : Ω → T → ℝ}
    (hf : ∀ j, Measurable (fun ω => f ω (u j)))
    (hg : ∀ j, Measurable (fun ω => g ω (u j))) :
    Measurable (fun ω => clippedUniformRowError u (f ω) (g ω)) := by
  unfold clippedUniformRowError rowErrorAt
  apply measurable_const.min
  exact Measurable.iSup (fun j => by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hf j).sub (hg j)).norm.ennreal_ofReal)

theorem clippedUniformRowError_triangle (u : ℕ → T) (f g h : T → ℝ) :
    clippedUniformRowError u f h ≤ clippedUniformRowError u f g + clippedUniformRowError u g h := by
  have hR : rowErrorAt u f h ≤ rowErrorAt u f g + rowErrorAt u g h := by
    apply iSup_le
    intro j
    calc
      _ ≤ ENNReal.ofReal (|f (u j) - g (u j)| + |g (u j) - h (u j)|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add (le_iSup (fun k => ENNReal.ofReal |f (u k) - g (u k)|) j)
          (le_iSup (fun k => ENNReal.ofReal |g (u k) - h (u k)|) j)
  unfold clippedUniformRowError
  by_cases h₁ : 1 ≤ rowErrorAt u f g
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (le_self_add)
  by_cases h₂ : 1 ≤ rowErrorAt u g h
  · rw [min_eq_left h₂]
    exact (min_le_left _ _).trans (le_add_self)
  rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
  exact (min_le_right _ _).trans hR

theorem tendsto_clippedUniformRowError_of_uniform {ι : Type*} {l : Filter ι}
    (u : ℕ → T) {F : ι → T → ℝ} {G : T → ℝ} (h : TendstoUniformly F G l) :
    Tendsto (fun i => clippedUniformRowError u (F i) G) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, hr₀, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (show 0 < ε from hε)
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr₀
  filter_upwards [Metric.tendstoUniformly_iff.mp h (r : ℝ) hr] with i hi
  have hB : clippedUniformRowError u (F i) G ≤ ENNReal.ofReal (r : ℝ) := by
    apply clippedUniformRowError_le_of_abs_le
    intro t
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (hi t).le
  exact (hB.trans_lt (by simpa only [ENNReal.ofReal_coe_nnreal] using hrε)).le

theorem tendstoUniformly_of_tendsto_clippedUniformRowError_toReal [TopologicalSpace T]
    {ι : Type*} {l : Filter ι} {u : ℕ → T} (hu : DenseRange u)
    {F : ι → T → ℝ} {G : T → ℝ} (hF : ∀ᶠ i in l, Continuous (F i)) (hG : Continuous G)
    (h : Tendsto (fun i => (clippedUniformRowError u (F i) G).toReal) l (𝓝 0)) :
    TendstoUniformly F G l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let δ := min ε 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hε zero_lt_one)
  have hδε : δ < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have hδ₁ : δ < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right _ _)
  filter_upwards [h.eventually (eventually_lt_nhds hδ), hF] with i hi hiF
  have hc : clippedUniformRowError u (F i) G < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt
      (clippedUniformRowError_le_one u (F i) G) ENNReal.one_lt_top).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hi
  have hRaw : rowErrorAt u (F i) G < ENNReal.ofReal δ := by
    have hLtOne : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ₁
    unfold clippedUniformRowError at hc
    by_contra! hr
    have : ENNReal.ofReal δ ≤ min 1 (rowErrorAt u (F i) G) := le_min hLtOne.le hr
    exact (not_le_of_gt hc) this
  have hClosed : IsClosed {t : T | |F i t - G t| ≤ δ} :=
    isClosed_le ((hiF.sub hG).abs) continuous_const
  have hRange : range u ⊆ {t : T | |F i t - G t| ≤ δ} := by
    rintro t ⟨j, rfl⟩
    have hb : ENNReal.ofReal |F i (u j) - G (u j)| ≤ ENNReal.ofReal δ :=
      (le_iSup _ j).trans hRaw.le
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hb
  have hAll : closure (range u) ⊆ {t : T | |F i t - G t| ≤ δ} :=
    closure_minimal hRange hClosed
  intro t
  rw [dist_comm, Real.dist_eq]
  exact (hAll (hu t)).trans_lt hδε

theorem tendsto_lintegral_clippedUniformRowError_of_ae_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (u : ℕ → T) {F : ℕ → Ω → T → ℝ} {G : Ω → T → ℝ}
    (hmF : ∀ n j, Measurable (fun ω => F n ω (u j)))
    (hmG : ∀ j, Measurable (fun ω => G ω (u j)))
    (h : ∀ᵐ ω ∂μ, TendstoUniformly (fun n => F n ω) (G ω) atTop) :
    Tendsto (fun n => ∫⁻ ω, clippedUniformRowError u (F n ω) (G ω) ∂μ) atTop (𝓝 0) := by
  simpa only [lintegral_zero] using
    (tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0) (fun _ => 1)
      (fun n => measurable_clippedUniformRowError u (hmF n) hmG)
      (fun n => ae_of_all _ fun ω => clippedUniformRowError_le_one _ _ _)
      (by simp)
      (h.mono fun ω hw => tendsto_clippedUniformRowError_of_uniform u hw))

/-- A lower-dimensional measurable error bound is enough to pass from an
expected uniform error to a subsequence with almost-sure uniform convergence. -/
theorem tendstoInMeasure_clippedUniformRowError_toReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : ℕ → T) {F : ℕ → Ω → T → ℝ} {G : Ω → T → ℝ}
    (hmF : ∀ n j, Measurable (fun ω => F n ω (u j)))
    (hmG : ∀ j, Measurable (fun ω => G ω (u j)))
    (h : Tendsto (fun n => ∫⁻ ω, clippedUniformRowError u (F n ω) (G ω) ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => (clippedUniformRowError u (F n ω) (G ω)).toReal) atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he (n : ℕ) :
      eLpNorm ((fun ω => (clippedUniformRowError u (F n ω) (G ω)).toReal) - 0) 1 μ =
        ∫⁻ ω, clippedUniformRowError u (F n ω) (G ω) ∂μ := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm
      (measurable_clippedUniformRowError u (hmF n) hmG).ennreal_toReal.aestronglyMeasurable]
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact (lt_of_le_of_lt (clippedUniformRowError_le_one _ _ _) ENNReal.one_lt_top).ne
  simpa only [he] using h

/-- A uniform tail estimate and convergence at each fixed cutoff give
convergence of the full row in expected bounded uniform error. -/
theorem tendsto_lintegral_clippedUniformRowError_of_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (u : ℕ → T)
    (F : ℕ → Ω → T → ℝ) (F₀ : ℕ → ℕ → Ω → T → ℝ)
    (G₀ : ℕ → Ω → T → ℝ) (G : Ω → T → ℝ)
    (hmF₀ : ∀ n p j, Measurable (fun ω => F₀ n p ω (u j)))
    (hmG₀ : ∀ p j, Measurable (fun ω => G₀ p ω (u j)))
    (hmG : ∀ j, Measurable (fun ω => G ω (u j)))
    (hFar : ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫⁻ ω, clippedUniformRowError u (F n ω) (F₀ n p ω) ∂μ) ≤ ENNReal.ofReal δ)
    (hLocal : ∀ p, Tendsto
      (fun n => ∫⁻ ω, clippedUniformRowError u (F₀ n p ω) (G₀ p ω) ∂μ) atTop (𝓝 0))
    (hLimit : Tendsto
      (fun p => ∫⁻ ω, clippedUniformRowError u (G₀ p ω) (G ω) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, clippedUniformRowError u (F n ω) (G ω) ∂μ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, hr₀, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (show 0 < ε from hε)
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr₀
  let δ := (r : ℝ)/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let e := ENNReal.ofReal δ
  have he₀ : 0 < e := ENNReal.ofReal_pos.mpr hδ
  have hSum : e + (e + e) = (r : ℝ≥0∞) := by
    dsimp [e]
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add hδ.le (add_nonneg hδ.le hδ.le)]
    rw [show δ + (δ + δ) = (r : ℝ) by dsimp [δ]; ring, ENNReal.ofReal_coe_nnreal]
  have hBoth : ∀ᶠ p : ℕ in atTop,
      (∀ᶠ n : ℕ in atTop,
        (∫⁻ ω, clippedUniformRowError u (F n ω) (F₀ n p ω) ∂μ) ≤ e) ∧
      (∫⁻ ω, clippedUniformRowError u (G₀ p ω) (G ω) ∂μ) ≤ e :=
    (hFar δ hδ).and (ENNReal.tendsto_nhds_zero.mp hLimit e he₀)
  obtain ⟨p, hFarP, hLimitP⟩ := hBoth.exists
  filter_upwards [hFarP, ENNReal.tendsto_nhds_zero.mp (hLocal p) e he₀]
    with n hn hLocalN
  let a := fun ω => clippedUniformRowError u (F n ω) (F₀ n p ω)
  let b := fun ω => clippedUniformRowError u (F₀ n p ω) (G₀ p ω)
  let c := fun ω => clippedUniformRowError u (G₀ p ω) (G ω)
  have hb : Measurable b := measurable_clippedUniformRowError u (hmF₀ n p) (hmG₀ p)
  have hc : Measurable c := measurable_clippedUniformRowError u (hmG₀ p) hmG
  calc
    _ ≤ ∫⁻ ω, a ω + (b ω + c ω) ∂μ := by
      apply lintegral_mono
      intro ω
      exact (clippedUniformRowError_triangle u (F n ω) (F₀ n p ω) (G ω)).trans
        (add_le_add le_rfl (clippedUniformRowError_triangle u (F₀ n p ω) (G₀ p ω) (G ω)))
    _ = (∫⁻ ω, a ω ∂μ) + ((∫⁻ ω, b ω ∂μ) + ∫⁻ ω, c ω ∂μ) := by
      have ha := lintegral_add_right (μ := μ) a (hb.add hc)
      simp only [Pi.add_apply] at ha
      rw [ha, lintegral_add_left hb]
    _ ≤ e + (e+e) := add_le_add hn (add_le_add hLocalN hLimitP)
    _ ≤ ε := hSum.trans_le hrε.le


end

end SineBetaDLR

end
