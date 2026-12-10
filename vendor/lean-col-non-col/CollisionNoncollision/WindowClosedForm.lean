module

public import CollisionNoncollision.SectorClosability
public import CollisionNoncollision.ClosedEnergyAlgebra

/-! Fixed-window closure in Lemma 3.1. All energies and sector measures are
those of the configuration form, with the source factor `1/2` and `1/n!`. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- Cauchy condition for the actual energy in a fixed window on the common core. -/
def WindowEnergyCauchy (μ : Law) (r : ℝ) (u : ℕ → Core μ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    coreWindowEnergy μ r ((u m).val - (u n).val) < ε

/-- Closability of one fixed-window pre-form on the common core. -/
def WindowClosable (μ : Law) (r : ℝ) : Prop :=
  ∀ u : ℕ → Core μ, ApproximatesL2 μ u 0 → WindowEnergyCauchy μ r u →
    Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 0)

/-- Sequential closed-window energy witness with an actual finite energy limit. -/
def HasClosedWindowEnergy (μ : Law) (r : ℝ) (f : Configuration → ℝ) (e : ℝ≥0∞) : Prop :=
  MemLp f 2 (μ : Measure Configuration) ∧ e < ⊤ ∧
    ∃ u : ℕ → Core μ, ApproximatesL2 μ u f ∧ WindowEnergyCauchy μ r u ∧
      Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 e)

theorem coreWindowEnergy_le_preEnergy_of_pos {μ : Law} {r : ℝ} (hr : 0 < r)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    coreWindowEnergy μ r f ≤ preEnergy μ f :=
  lintegral_mono (windowSquare_le_squareField hf hr)

theorem coreWindowEnergy_lt_top {μ : Law} {r : ℝ} (hr : 0 < r)
    {f : Configuration → ℝ} (hf : IsCore μ f) : coreWindowEnergy μ r f < ⊤ :=
  (coreWindowEnergy_le_preEnergy_of_pos hr hf.1).trans_lt hf.2.2

@[simp] theorem coreWindowEnergy_neg (μ : Law) (r : ℝ) (f : Configuration → ℝ) :
    coreWindowEnergy μ r (-f) = coreWindowEnergy μ r f := by
  simp only [coreWindowEnergy, windowSquare_neg]

theorem coreWindowEnergy_add_young (μ : Law) {r : ℝ} (hr : 0 < r)
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {t : ℝ} (ht : 0 < t) :
    coreWindowEnergy μ r (f + g) ≤
      ENNReal.ofReal (1 + t) * coreWindowEnergy μ r f +
      ENNReal.ofReal (1 + 1 / t) * coreWindowEnergy μ r g := by
  unfold coreWindowEnergy
  apply (lintegral_mono (windowSquare_add_young hf hg hr ht)).trans_eq
  rw [lintegral_add_left
    (show Measurable (fun θ => ENNReal.ofReal (1 + t) * windowSquare r f θ) from
      measurable_const.mul (measurable_windowSquare hf hr)),
    lintegral_const_mul _ (measurable_windowSquare hf hr),
    lintegral_const_mul _ (measurable_windowSquare hg hr)]

theorem EnergyCauchy.window {μ : Law} {r : ℝ} (hr : 0 < r)
    {u : ℕ → Core μ} (hu : EnergyCauchy μ u) : WindowEnergyCauchy μ r u := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun j k hj hk =>
    (coreWindowEnergy_le_preEnergy_of_pos hr ((u j).property.1.sub (u k).property.1)).trans_lt
      (hN j k hj hk)⟩

private theorem window_energy_young_real {μ : Law} {r : ℝ} (hr : 0 < r) {f g : Configuration → ℝ}
    (hf : IsCore μ f) (hg : IsCore μ g) {t : ℝ} (ht : 0 < t) :
    (coreWindowEnergy μ r (f + g)).toReal ≤
      (1 + t) * (coreWindowEnergy μ r f).toReal + (1 + 1 / t) * (coreWindowEnergy μ r g).toReal := by
  have hb := coreWindowEnergy_add_young μ hr hf.1 hg.1 ht
  have hfin : ENNReal.ofReal (1 + t) * coreWindowEnergy μ r f +
      ENNReal.ofReal (1 + 1 / t) * coreWindowEnergy μ r g ≠ ⊤ := by
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (coreWindowEnergy_lt_top hr hf),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (coreWindowEnergy_lt_top hr hg)⟩).ne
  have hh := ENNReal.toReal_mono hfin hb
  simpa only [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreWindowEnergy_lt_top hr hf).ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreWindowEnergy_lt_top hr hg).ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + t),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + 1 / t)] using hh

private theorem window_energy_difference_real {μ : Law} {r : ℝ} (hr : 0 < r) {f g : Configuration → ℝ}
    (hf : IsCore μ f) (hg : IsCore μ g) {t : ℝ} (ht : 0 < t) :
    |(coreWindowEnergy μ r f).toReal - (coreWindowEnergy μ r g).toReal| ≤
      t * ((coreWindowEnergy μ r f).toReal + (coreWindowEnergy μ r g).toReal) +
        (1 + 1 / t) * (coreWindowEnergy μ r (f - g)).toReal := by
  have hfg := window_energy_young_real hr hg (hf.sub hg) ht
  have hgf := window_energy_young_real hr hf (hg.sub hf) ht
  have heq : g + (f - g) = f := by funext θ; simp
  have heq' : f + (g - f) = g := by funext θ; simp
  have hneg : g - f = -(f - g) := by funext θ; simp
  rw [heq] at hfg
  rw [heq', hneg, coreWindowEnergy_neg] at hgf
  have hfn := ENNReal.toReal_nonneg (a := coreWindowEnergy μ r f)
  have hgn := ENNReal.toReal_nonneg (a := coreWindowEnergy μ r g)
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Fixed-window energy-Cauchy core sequences have an actual finite window-energy limit. -/
theorem WindowEnergyCauchy.exists_finite_energy_limit {μ : Law} {r : ℝ} (hr : 0 < r) {u : ℕ → Core μ}
    (hu : WindowEnergyCauchy μ r u) :
    ∃ e : ℝ≥0∞, e < ⊤ ∧ Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 e) := by
  let a := fun j => (coreWindowEnergy μ r (u j).val).toReal
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  let M := 2 * a N₀ + 2
  have hM : 0 < M := by dsimp [M, a]; positivity
  have hbound (j : ℕ) (hj : N₀ ≤ j) : a j ≤ M := by
    have hb := window_energy_young_real hr (u N₀).property ((u j).property.sub (u N₀).property)
      (t := 1) zero_lt_one
    have heq : (u N₀).val + ((u j).val - (u N₀).val) = (u j).val := by funext θ; simp
    rw [heq] at hb
    have hd : (coreWindowEnergy μ r ((u j).val - (u N₀).val)).toReal < 1 := by
      have hh := (ENNReal.toReal_lt_toReal (coreWindowEnergy_lt_top hr ((u j).property.sub (u N₀).property)).ne
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mpr (hN₀ j N₀ hj le_rfl)
      simpa using hh
    dsimp [M, a]
    norm_num at hb
    linarith
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let t := ε / (8 * M)
    let δ := ε / (4 * (1 + 1 / t))
    have ht : 0 < t := by dsimp [t]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N, hN⟩ := hu (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    refine ⟨max N₀ N, fun j hj k hk => ?_⟩
    have hj₀ := (le_max_left N₀ N).trans hj
    have hk₀ := (le_max_left N₀ N).trans hk
    have hjN := (le_max_right N₀ N).trans hj
    have hkN := (le_max_right N₀ N).trans hk
    have hd : (coreWindowEnergy μ r ((u j).val - (u k).val)).toReal < δ := by
      have hh := (ENNReal.toReal_lt_toReal (coreWindowEnergy_lt_top hr ((u j).property.sub (u k).property)).ne
        ENNReal.ofReal_ne_top).mpr (hN j k hjN hkN)
      simpa only [ENNReal.toReal_ofReal hδ.le] using hh
    have hb := window_energy_difference_real hr (u j).property (u k).property ht
    have hcoeff : (1 + 1 / t) * δ = ε / 4 := by dsimp [δ]; field_simp
    have htM : t * (2 * M) = ε / 4 := by dsimp [t]; field_simp; ring
    have hsum : a j + a k ≤ 2 * M := by linarith [hbound j hj₀, hbound k hk₀]
    have hmul := mul_le_mul_of_nonneg_left hsum ht.le
    have hsmall := mul_lt_mul_of_pos_left hd (show 0 < 1 + 1 / t by positivity)
    change |a j - a k| < ε
    dsimp [a] at hsum hmul
    rw [hcoeff] at hsmall
    rw [htM] at hmul
    dsimp [a]
    nlinarith
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ENNReal.ofReal e, ENNReal.ofReal_lt_top, ?_⟩
  have hh := ENNReal.tendsto_ofReal he
  apply hh.congr'
  exact Eventually.of_forall fun j => ENNReal.ofReal_toReal (coreWindowEnergy_lt_top hr (u j).property).ne


theorem labelledSectorEnergy_le_coreWindowEnergy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    labelledSectorEnergy μ r p n f ≤ coreWindowEnergy μ r f := by
  rw [coreWindowEnergy_eq_tsum_labelledSectorEnergy hr hreg hf]
  exact ENNReal.le_tsum (f := fun m : ℕ => labelledSectorEnergy μ r p m f) n

theorem lintegral_sectorPartial_sq_le_coreWindowEnergy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    (∫⁻ x, ‖sectorPartial r f i x‖ₑ ^ (2 : ℕ) ∂(sectorMeasure μ r (p r n))) ≤
      2 * coreWindowEnergy μ r f := by
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞) * sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n)) := by
      apply lintegral_mono
      intro x
      have hsum : (sectorPartial r f i x) ^ 2 ≤ ∑ j : Fin n, (sectorPartial r f j x) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (sectorPartial r f j x)) (Finset.mem_univ i)
      change ‖sectorPartial r f i x‖ₑ ^ 2 ≤
        2 * ENNReal.ofReal (1 / 2 * ∑ j : Fin n, (sectorPartial r f j x) ^ 2)
      rw [Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      rw [show (2 : ℝ) * (1 / 2 * ∑ j : Fin n, (sectorPartial r f j x) ^ 2) =
        ∑ j : Fin n, (sectorPartial r f j x) ^ 2 by ring]
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ENNReal.ofReal_le_ofReal hsum
    _ = 2 * (∫⁻ x, sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n))) :=
      lintegral_const_mul _ (measurable_sectorEnergyDensity hf hr n)
    _ ≤ _ := mul_le_mul_right (labelledSectorEnergy_le_coreWindowEnergy hr hreg n hf) _

/-- Fixed-window Cauchy control gives Cauchy sequences of the actual sector
derivatives in their complete `L²` quotients. -/
theorem cauchySeq_sectorPartial_toLp_of_windowCauchy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    (u : ℕ → Core μ) (hu : WindowEnergyCauchy μ r u) :
    CauchySeq (fun j => (memLp_sectorPartial hr hreg i (u j).property).toLp
      (sectorPartial r (u j).val i)) := by
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  have hδ : 0 < ε ^ (2 : ℕ) / 2 := ENNReal.div_pos_iff.mpr
    ⟨ENNReal.pow_ne_zero hε.ne' 2, by norm_num⟩
  obtain ⟨N, hN⟩ := hu (ε ^ (2 : ℕ) / 2) hδ
  refine ⟨N, fun j hj k hk => ?_⟩
  have hb := lintegral_sectorPartial_sq_le_coreWindowEnergy hr hreg i ((u j).property.1.sub (u k).property.1)
  have heq : sectorPartial r ((u j).val - (u k).val) i =
      sectorPartial r (u j).val i - sectorPartial r (u k).val i := by
    funext x
    exact sectorPartial_sub (u j).property.1 (u k).property.1 hr i x
  rw [heq] at hb
  have ht : 2 * coreWindowEnergy μ r ((u j).val - (u k).val) < ε ^ (2 : ℕ) := by
    have hh := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) (hN j k hj hk)
    calc
      _ = coreWindowEnergy μ r ((u j).val - (u k).val) * 2 := mul_comm _ _
      _ < (ε ^ (2 : ℕ) / 2) * 2 := hh
      _ = ε ^ (2 : ℕ) := by rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hsq : (edist
      ((memLp_sectorPartial hr hreg i (u j).property).toLp (sectorPartial r (u j).val i))
      ((memLp_sectorPartial hr hreg i (u k).property).toLp (sectorPartial r (u k).val i))) ^ (2 : ℕ) <
        ε ^ (2 : ℕ) := by
    rw [Lp.edist_toLp_toLp, eLpNorm_two_sq
      ((memLp_sectorPartial hr hreg i (u j).property).aestronglyMeasurable.sub
        (memLp_sectorPartial hr hreg i (u k).property).aestronglyMeasurable)]
    exact hb.trans_lt ht
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  simpa only [ENNReal.rpow_two] using hsq

/-- Each actual sector coordinate derivative has a measurable `L²` limit,
with convergence in the squared-difference integral used by the slicing proof. -/
theorem exists_sectorPartial_L2_limit_of_windowCauchy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    (u : ℕ → Core μ) (hu : WindowEnergyCauchy μ r u) :
    ∃ d : Configuration × Tuple n → ℝ, Measurable d ∧
      MemLp d 2 (sectorMeasure μ r (p r n)) ∧
      Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d x‖ₑ ^ (2 : ℕ)
        ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  let ν := sectorMeasure μ r (p r n)
  let v := fun j => (memLp_sectorPartial hr hreg i (u j).property).toLp
    (sectorPartial r (u j).val i)
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (cauchySeq_sectorPartial_toLp_of_windowCauchy hr hreg i u hu)
  refine ⟨(d : Configuration × Tuple n → ℝ), (Lp.stronglyMeasurable d).measurable, Lp.memLp d, ?_⟩
  have hedist := tendsto_iff_edist_tendsto_0.mp hd
  have hpow : Tendsto (fun j => (edist (v j) d) ^ (2 : ℕ)) atTop (𝓝 0) := by
    have hh := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hedist
    simpa [v, Function.comp_def] using hh
  apply hpow.congr'
  apply Eventually.of_forall
  intro j
  change (edist (v j) d) ^ (2 : ℕ) =
    ∫⁻ x, ‖(sectorPartial r (u j).val i - (d : Configuration × Tuple n → ℝ)) x‖ₑ ^ (2 : ℕ) ∂ν
  rw [← eLpNorm_two_sq
    ((memLp_sectorPartial hr hreg i (u j).property).aestronglyMeasurable.sub (Lp.aestronglyMeasurable d))]
  congr 1
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae
    ((memLp_sectorPartial hr hreg i (u j).property).coeFn_toLp.sub EventuallyEq.rfl)

/-- Choose the sector derivative limits simultaneously for all labels. -/
theorem exists_sectorGradient_L2_limit_of_windowCauchy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) (hu : WindowEnergyCauchy μ r u) :
    ∃ d : Fin n → Configuration × Tuple n → ℝ, ∀ i,
      Measurable (d i) ∧ MemLp (d i) 2 (sectorMeasure μ r (p r n)) ∧
      Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x - d i x‖ₑ ^ (2 : ℕ)
        ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
  choose d hd using (fun i : Fin n => exists_sectorPartial_L2_limit_of_windowCauchy hr hreg i u hu)
  exact ⟨d, hd⟩

/-- Each labelled-sector energy vanishes along the full approximating
sequence. Subsequence extraction was used only to identify the common
joint derivative limits as zero. -/
theorem labelledSectorEnergy_tendsto_zero_of_windowCauchy {μ : Law} {r : ℝ} {p : SectorDensities} (hr : 0 < r)
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    (u : ℕ → Core μ) (hL2 : ApproximatesL2 μ u 0) (hCauchy : WindowEnergyCauchy μ r u) :
    Tendsto (fun j => labelledSectorEnergy μ r p n (u j).val) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := exists_sectorGradient_L2_limit_of_windowCauchy hr hreg n u hCauchy
  have hF := sectorGlue_L2_tendsto_zero hreg n u (f := (0 : Configuration → ℝ)) measurable_const hL2
  have hF0 : Tendsto (fun j => ∫⁻ x, ‖(u j).val (sectorGlue x)‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by simpa only [Pi.zero_apply, sub_zero] using hF
  have hcoord (i : Fin n) : Tendsto (fun j => ∫⁻ x, ‖sectorPartial r (u j).val i x‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
    have hdZero := sectorPartial_limit_eq_zero_of_weightedPartial weightedPartialGraphNull hr hreg i u
      (hd i).1 (hd i).2.1 hF0 (hd i).2.2
    apply ((hd i).2.2).congr'
    apply Eventually.of_forall
    intro j
    apply lintegral_congr_ae
    filter_upwards [hdZero] with x hx
    simp only [Pi.zero_apply] at hx
    simp only [hx, sub_zero]
  have hsum : Tendsto (fun j => ∑ i : Fin n,
      ∫⁻ x, ‖sectorPartial r (u j).val i x‖ₑ ^ (2 : ℕ) ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall fun j => labelledSectorEnergy_le_sum_partial_sq hr n (u j).property.1

private theorem window_labelledSectorEnergy_le_sub_add {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (n : ℕ) {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    labelledSectorEnergy μ r p n f ≤
      2 * labelledSectorEnergy μ r p n (f - g) + 2 * labelledSectorEnergy μ r p n g := by
  have hp (x : Configuration × Tuple n) : sectorEnergyDensity r f x ≤
      2 * sectorEnergyDensity r (f - g) x + 2 * sectorEnergyDensity r g x := by
    have hsum : ∑ i : Fin n, (sectorPartial r f i x) ^ 2 ≤
        ∑ i : Fin n, (2 * (sectorPartial r (f - g) i x) ^ 2 + 2 * (sectorPartial r g i x) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [sectorPartial_sub hf hg hr i x]
      nlinarith [sq_nonneg (sectorPartial r f i x - 2 * sectorPartial r g i x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [sectorEnergyDensity, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold labelledSectorEnergy
  apply (lintegral_mono hp).trans_eq
  rw [lintegral_add_left (show Measurable (fun x : Configuration × Tuple n =>
      (2 : ℝ≥0∞) * sectorEnergyDensity r (f - g) x) from
      measurable_const.mul (measurable_sectorEnergyDensity (hf.sub hg) hr n)),
    lintegral_const_mul _ (measurable_sectorEnergyDensity (hf.sub hg) hr n),
    lintegral_const_mul _ (measurable_sectorEnergyDensity hg hr n)]

/-- Uniform fixed-window energy-Cauchy control permits the finite-sector
bounds to pass to the whole window without interchanging two limits. -/
theorem coreWindowEnergy_tendsto_zero_of_windowCauchy {μ : Law} {r : ℝ}
    {p : SectorDensities} (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {u : ℕ → Core μ} (hC : WindowEnergyCauchy μ r u)
    (hsector : ∀ n, Tendsto (fun j => labelledSectorEnergy μ r p n (u j).val) atTop (𝓝 0)) :
    Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 0) := by
  let trunc (N : ℕ) (f : Configuration → ℝ) := ∑ n ∈ Finset.range N, labelledSectorEnergy μ r p n f
  have htrunc (N : ℕ) : Tendsto (fun j => trunc N (u j).val) atTop (𝓝 0) :=
    tendsto_sectorTruncation_zero hsector N
  have hle (N : ℕ) {f : Configuration → ℝ} (hf : IsLocalSmooth f) : trunc N f ≤ coreWindowEnergy μ r f := by
    rw [coreWindowEnergy_eq_iSup_sectorTruncation hr hreg hf]
    exact le_iSup (fun j => trunc j f) N
  have hyoung (N : ℕ) {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
      trunc N f ≤ 2 * trunc N (f - g) + 2 * trunc N g := by
    unfold trunc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => window_labelledSectorEnergy_le_sub_add hr n hf hg
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨M, hM⟩ := hC (ε / 4) (ENNReal.div_pos_iff.2 ⟨hε.ne', by norm_num⟩)
  filter_upwards [eventually_ge_atTop M] with j hj
  rw [coreWindowEnergy_eq_iSup_sectorTruncation hr hreg (u j).property.1]
  apply iSup_le
  intro N
  have hm := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (htrunc N) (Or.inr (by norm_num))
  have hlim : Tendsto (fun k => 2 * (ε / 4) + 2 * trunc N (u k).val) atTop (𝓝 (2 * (ε / 4))) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ≥0∞) * (ε / 4))).add hm
  have hsmall : trunc N (u j).val ≤ 2 * (ε / 4) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop M] with k hk
    have hdiff := (hle N ((u j).property.1.sub (u k).property.1)).trans (hM j k hj hk).le
    exact (hyoung N (u j).property.1 (u k).property.1).trans
      (add_le_add (mul_le_mul_right hdiff 2) le_rfl)
  exact hsmall.trans ((mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _).trans_eq
    (ENNReal.mul_div_cancel (by norm_num) (by norm_num)))


/-- Each positive-window form on the common smooth core is closable under
exactly the paper's regularity of the actual conditional sector densities. -/
theorem windowClosable_of_sectorRegularity {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p) {r : ℝ} (hr : 0 < r) : WindowClosable μ r := by
  intro u hL hC
  apply coreWindowEnergy_tendsto_zero_of_windowCauchy hr (hreg r hr) hC
  intro n
  exact labelledSectorEnergy_tendsto_zero_of_windowCauchy hr (hreg r hr) n u hL hC

/-- A global closed-energy witness supplies a fixed-window witness with
no larger energy, along the same common-core approximating sequence. -/
theorem HasClosedEnergy.window {μ : Law} {f : Configuration → ℝ} {e : ℝ≥0∞}
    (he : HasClosedEnergy μ f e) {r : ℝ} (hr : 0 < r) :
    ∃ e_r : ℝ≥0∞, e_r ≤ e ∧ HasClosedWindowEnergy μ r f e_r := by
  obtain ⟨hf, hefin, u, huf, hu, hE⟩ := he
  have hw := hu.window hr
  obtain ⟨e_r, hfin, hlim⟩ := hw.exists_finite_energy_limit hr
  refine ⟨e_r, ?_, hf, hfin, u, huf, hw, hlim⟩
  apply le_of_tendsto_of_tendsto hlim hE
  exact Eventually.of_forall fun j => coreWindowEnergy_le_preEnergy_of_pos hr (u j).property.1

/-- The two-term square bound in one actual window. -/
theorem coreWindowEnergy_sub_le (μ : Law) {r : ℝ} (hr : 0 < r)
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    coreWindowEnergy μ r (f - g) ≤ 2 * coreWindowEnergy μ r f + 2 * coreWindowEnergy μ r g := by
  have hh := coreWindowEnergy_add_young μ hr hf hg.neg (t := 1) zero_lt_one
  norm_num at hh
  simpa only [sub_eq_add_neg, coreWindowEnergy_neg] using hh

/-- Energy-Cauchy sequences are closed under taking their pointwise difference. -/
theorem WindowEnergyCauchy.sub {μ : Law} {r : ℝ} (hr : 0 < r) {u v : ℕ → Core μ}
    (hu : WindowEnergyCauchy μ r u) (hv : WindowEnergyCauchy μ r v) : WindowEnergyCauchy μ r (coreDifference μ u v) := by
  intro ε hε
  have hδ : 0 < ε / 4 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨Nu, hNu⟩ := hu (ε / 4) hδ
  obtain ⟨Nv, hNv⟩ := hv (ε / 4) hδ
  refine ⟨max Nu Nv, fun m n hm hn => ?_⟩
  have hum := hNu m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)
  have hvm := hNv m n ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hn)
  have h1 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hum
  have h2 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hvm
  have heq : ((coreDifference μ u v m).val - (coreDifference μ u v n).val) =
      ((u m).val - (u n).val) - ((v m).val - (v n).val) := by funext θ; dsimp [coreDifference]; ring
  change coreWindowEnergy μ r ((coreDifference μ u v m).val - (coreDifference μ u v n).val) < ε
  rw [heq]
  refine (coreWindowEnergy_sub_le μ hr ((u m).property.1.sub (u n).property.1)
    ((v m).property.1.sub (v n).property.1)).trans_lt ?_
  have hh := ENNReal.add_lt_add h1 h2
  have halg : (ε / 4) * 2 + (ε / 4) * 2 = ε := by
    rw [← mul_add]
    norm_num only [show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [halg] at hh
  have hhu : (fun θ => (u m).val θ - (u n).val θ) = ((u m).val - (u n).val) := rfl
  have hhv : (fun θ => (v m).val θ - (v n).val θ) = ((v m).val - (v n).val) := rfl
  simpa only [mul_comm] using hh

/-- A difference of two energy approximants for the same function is
energy-null under the explicitly supplied closability hypothesis. -/
theorem coreWindowEnergy_coreDifference_tendsto_zero {μ : Law} {r : ℝ} (hr : 0 < r) (hclos : WindowClosable μ r)
    {u v : ℕ → Core μ} {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hu : ApproximatesL2 μ u f) (hv : ApproximatesL2 μ v f)
    (huc : WindowEnergyCauchy μ r u) (hvc : WindowEnergyCauchy μ r v) :
    Tendsto (fun j => coreWindowEnergy μ r ((u j).val - (v j).val)) atTop (𝓝 0) := by
  exact hclos (coreDifference μ u v) (hu.coreDifference_zero hf hv) (huc.sub hr hvc)

private theorem window_energy_limit_le {μ : Law} {r : ℝ} (hr : 0 < r) {u v : ℕ → Core μ} {e₁ e₂ : ℝ≥0∞}
    (hu : Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 e₁))
    (hv : Tendsto (fun j => coreWindowEnergy μ r (v j).val) atTop (𝓝 e₂))
    (hd : Tendsto (fun j => coreWindowEnergy μ r ((u j).val - (v j).val)) atTop (𝓝 0)) : e₁ ≤ e₂ := by
  have hbound (t : ℝ) (ht : 0 < t) : e₁ ≤ ENNReal.ofReal (1 + t) * e₂ := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + t)) hv
      (Or.inr ENNReal.ofReal_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / t)) hd
      (Or.inr ENNReal.ofReal_ne_top)
    have hlim : Tendsto (fun j => ENNReal.ofReal (1 + t) * coreWindowEnergy μ r (v j).val +
        ENNReal.ofReal (1 + 1 / t) * coreWindowEnergy μ r ((u j).val - (v j).val))
        atTop (𝓝 (ENNReal.ofReal (1 + t) * e₂)) := by
      simpa only [mul_zero, add_zero] using h1.add h2
    apply le_of_tendsto_of_tendsto hu hlim
    apply Eventually.of_forall
    intro j
    have hh := coreWindowEnergy_add_young μ hr (v j).property.1 ((u j).property.1.sub (v j).property.1) ht
    have heq : (v j).val + ((u j).val - (v j).val) = (u j).val := by funext θ; simp
    rwa [heq] at hh
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa using ENNReal.tendsto_ofReal (hc.add hi)
  have hm := ENNReal.Tendsto.mul_const (b := e₂) ht (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ 0))
  simp only [one_mul] at hm
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound t ht

/-- The finite energy assigned by an approximating core sequence is unique
when the actual pre-form is closable. -/
theorem HasClosedWindowEnergy.unique {μ : Law} {r : ℝ} (hr : 0 < r) (hclos : WindowClosable μ r)
    {f : Configuration → ℝ} {e₁ e₂ : ℝ≥0∞}
    (h₁ : HasClosedWindowEnergy μ r f e₁) (h₂ : HasClosedWindowEnergy μ r f e₂) : e₁ = e₂ := by
  obtain ⟨u, hu, huc, hue⟩ := h₁.2.2
  obtain ⟨v, hv, hvc, hve⟩ := h₂.2.2
  have hd := coreWindowEnergy_coreDifference_tendsto_zero hr hclos h₁.1 hu hv huc hvc
  have hds : Tendsto (fun j => coreWindowEnergy μ r ((v j).val - (u j).val)) atTop (𝓝 0) := by
    have heq : (fun j => coreWindowEnergy μ r ((v j).val - (u j).val)) =
        (fun j => coreWindowEnergy μ r ((u j).val - (v j).val)) := by
      funext j
      rw [show (v j).val - (u j).val = -((u j).val - (v j).val) by funext θ; simp, coreWindowEnergy_neg]
    rw [heq]
    exact hd
  exact le_antisymm (window_energy_limit_le hr hue hve hd) (window_energy_limit_le hr hve hue hds)


end
end CollisionNoncollision
